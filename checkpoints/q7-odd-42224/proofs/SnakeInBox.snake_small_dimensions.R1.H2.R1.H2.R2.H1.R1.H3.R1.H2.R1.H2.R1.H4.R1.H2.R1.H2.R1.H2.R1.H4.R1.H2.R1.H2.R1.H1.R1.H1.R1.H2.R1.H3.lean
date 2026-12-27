import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2478430 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 8523849793) (lf 286725) (lf 286725)) (node (lf 125905692565667) (lf 15436447846) (lf 125905692565667) (lf 125905692565667)) (lf 1859779) (lf 140202699579551)) (node (node (lf 1302673) (lf 3522871) (lf 1302673) (lf 1302673)) (node (lf 130304007577771) (lf 16912449603) (lf 130304007577771) (lf 130304007577771)) (lf 1925315) (lf 131407277777095)) (node (node (lf 118208171532435) (lf 3244397) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466515) (lf 17047683198) (lf 1466515) (lf 1466515)) (lf 102762974726248130400632852) (lf 13429734148749317144652)) (node (node (lf 6375612447) (lf 100065759117336) (lf 6375612447) (lf 6375612447)) (lf 16980091067) (lf 9150562459341049888920) (lf 1007715))) (node (node (node (lf 2483101701) (lf 3457285) (lf 2483101701) (lf 2483101701)) (node (lf 30239724216359) (lf 126456051843126) (lf 30239724216359) (lf 30239724216359)) (lf 117111747289221) (lf 123709890896033)) (node (node (lf 11879456909) (lf 3227975) (lf 11879456909) (lf 11879456909)) (node (lf 7449485359) (lf 14228774996) (lf 7449485359) (lf 7449485359)) (lf 15906480325) (lf 62129454243881)) (node (node (lf 88520954929301) (lf 3187075) (lf 88520954929301) (lf 88520954929301)) (lf 34638307581975) (lf 990910679573102740) (lf 130307497500845)) (node (node (lf 1318945) (lf 139648178307096) (lf 1318945) (lf 1318945)) (lf 35738356244527) (lf 68725718605853) (lf 7852564565))) (node (node (node (lf 1122439) (lf 3408153) (lf 1122439) (lf 1122439)) (node (lf 57727112241189) (lf 131953878499386) (lf 57727112241189) (lf 57727112241189)) (lf 44535120453641) (lf 15369789603)) (node (node (lf 10403111059) (lf 3375445) (lf 10403111059) (lf 10403111059)) (node (lf 35737416622121) (lf 125358553464916) (lf 35737416622121) (lf 35737416622121)) (lf 62127843385361) (lf 132506789388489)) (node (node (lf 102815008776339) (lf 1409159) (lf 102815008776339) (lf 102815008776339)) (lf 16711606425) (lf 9076798002144061472918) (lf 132507192058031)) (node (node (lf 123708011454623) (lf 16644276252) (lf 123708011454623) (lf 123708011454623)) (lf 140200686117039) (lf 123709890928845) (lf 16577781943))) (node (node (node (lf 15944059559941) (lf 3408169) (lf 15944059559941) (lf 15944059559941)) (node (lf 1342130966160039970) (lf 138551351017536) (lf 1342130966160039970) (lf 1342130966160039970)) (lf 128107668906121) (lf 128108474179749)) (node (node (lf 10268876933) (lf 3318163) (lf 10268876933) (lf 10268876933)) (node (lf 132503030833297) (lf 16644833376) (lf 132503030833297) (lf 132503030833297)) (lf 5839167571) (lf 7449960547)) (node (node (lf 88521223397525) (lf 15033171975) (lf 88521223397525) (lf 88521223397525)) (lf 105016045559963) (lf 123709622509769) (lf 132507192074417)) (node (node (lf 11208532131) (lf 126455112319016) (lf 11208532131) (lf 11208532131)) (lf 4362592289) (lf 1826911) (lf 16980476124)))) (node (node (node (node (lf 1106053) (lf 8389533793) (lf 1106053) (lf 1106053)) (node (lf 125905692598437) (lf 17047060606) (lf 125905692598437) (lf 125905692598437)) (lf 55531042054213) (lf 1843297)) (node (node (lf 1433759) (lf 3506491) (lf 1433759) (lf 1433759)) (node (lf 103915728511141) (lf 13422420040) (lf 103915728511141) (lf 103915728511141)) (lf 5436448837) (lf 135805726941351)) (node (node (lf 7896026202252887867526) (lf 3309935) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12550824083) (lf 119311307530437) (lf 132507057873069)) (node (node (lf 6375858207) (lf 13087473688) (lf 6375858207) (lf 6375858207)) (lf 12953559213) (lf 6376087579) (lf 811059))) (node (node (node (lf 11074084997) (lf 3244301) (lf 11074084997) (lf 11074084997)) (node (lf 56628540203047) (lf 139650191573046) (lf 56628540203047) (lf 56628540203047)) (lf 8412670172895966150788) (lf 1013431976714764448)) (node (node (lf 14026940553) (lf 3424585) (lf 14026940553) (lf 14026940553)) (node (lf 7449600047) (lf 15301640271) (lf 7449600047) (lf 7449600047)) (lf 15906480269) (lf 57731139051561)) (node (node (lf 10805780617) (lf 3416479) (lf 10805780617) (lf 10805780617)) (lf 11437512780695877238806) (lf 103367511405016791359471638) (lf 9298226494919463764140)) (node (node (lf 53330676293663) (lf 102265050841116) (lf 53330676293663) (lf 53330676293663)) (lf 35738356211743) (lf 68725987057693) (lf 8523800631))) (node (node (node (lf 1122313) (lf 3522841) (lf 1122313) (lf 1122313)) (node (lf 26940786647049) (lf 12885450816) (lf 26940786647049) (lf 26940786647049)) (lf 99135754527527676485877768) (lf 8634112179769926238370)) (node (node (lf 1220629) (lf 3490133) (lf 1220629) (lf 1220629)) (node (lf 62125695639569) (lf 138552693194836) (lf 62125695639569) (lf 62125695639569)) (lf 132505178579145) (lf 128108474212521)) (node (node (lf 981871590655615122) (lf 12483354682) (lf 981871590655615122) (lf 981871590655615122)) (lf 1384601) (lf 48934106603593) (lf 8855513644349823500462)) (node (node (lf 123705863905425) (lf 100066832859176) (lf 123705863905425) (lf 123705863905425)) (lf 140200551866551) (lf 123709890863261) (lf 16712016089))) (node (node (node (lf 112710479126669) (lf 3522857) (lf 112710479126669) (lf 112710479126669)) (node (lf 102815948431523) (lf 14227767363) (lf 102815948431523) (lf 102815948431523)) (lf 8560262138234951729288) (lf 1062975421309026468)) (node (node (lf 14295474325) (lf 3375461) (lf 14295474325) (lf 14295474325)) (node (lf 7084346957107568115856) (lf 131956697071716) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14430150867) (lf 15906726115)) (node (node (lf 121506572230797) (lf 15436144742) (lf 121506572230797) (lf 121506572230797)) (lf 855787295844155546) (lf 136903762043033) (lf 1085498367919390896)) (node (node (lf 12013854883) (lf 139649252048936) (lf 12013854883) (lf 12013854883)) (lf 12953575601) (lf 69825364451415) (lf 139104060407996)))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 1204359) (lf 1204359)) (node (lf 11611185285) (lf 13087719478) (lf 11611185285) (lf 11611185285)) (lf 55531042021381) (lf 106389051217826615441096736)) (node (node (lf 1140957193) (lf 3408193) (lf 1140957193) (lf 1140957193)) (node (lf 6936768500368374268044) (lf 123158724870216) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 7315497029) (lf 9076843046387410583718)) (node (node (lf 13745439023113) (lf 3539313) (lf 13745439023113) (lf 13745439023113)) (lf 12685041813) (lf 121510599237829) (lf 139104396091621)) (node (node (lf 14966595743) (lf 116558433779736) (lf 14966595743) (lf 14966595743)) (lf 139101174472861) (lf 14967070931) (lf 2023635))) (node (node (node (lf 13221601413) (lf 3260687) (lf 13221601413) (lf 13221601413)) (node (lf 127005875298467) (lf 109963645616186) (lf 127005875298467) (lf 127005875298467)) (lf 98531217785703672605851654) (lf 1859683)) (node (node (lf 7674638256168252833928) (lf 3195211) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16040468655) (lf 2031695) (lf 16040468655) (lf 16040468655)) (lf 778319) (lf 128108608659657)) (node (node (lf 32437673631771) (lf 3383707) (lf 32437673631771) (lf 32437673631771)) (lf 12819292311) (lf 119311441748167) (lf 62129856897071)) (node (node (lf 35736342700049) (lf 109961632350236) (lf 35736342700049) (lf 35736342700049)) (lf 69823216705591) (lf 68725718491165) (lf 17114800375))) (node (node (node (lf 22541666230281) (lf 3440925) (lf 22541666230281) (lf 22541666230281)) (node (lf 10920940888539839889416) (lf 13893107776) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 128106595147973) (lf 107598678076773038304280644)) (node (node (lf 46731190542357) (lf 3473751) (lf 46731190542357) (lf 46731190542357)) (node (lf 106114751783085) (lf 126458199326806) (lf 106114751783085) (lf 106114751783085)) (lf 132506252353737) (lf 136904835670185)) (node (node (lf 18143888236565) (lf 13422362631) (lf 18143888236565) (lf 18143888236565)) (lf 16711688345) (lf 48934106505241) (lf 7584211053)) (node (node (lf 8265006124671624773784) (lf 13087604776) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 140200551833759) (lf 139103053717661) (lf 8389615707))) (node (node (node (lf 918820095555379332) (lf 3211569) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 129205167055019) (lf 15033172035) (lf 129205167055019) (lf 129205167055019)) (lf 745551) (lf 108203214782563847118798886)) (node (node (lf 30238247673875) (lf 3506533) (lf 30238247673875) (lf 30238247673875)) (node (lf 3959873587) (lf 131956831289446) (lf 3959873587) (lf 3959873587)) (lf 14430134419) (lf 15772442795)) (node (node (lf 121506572181645) (lf 2031751) (lf 121506572181645) (lf 121506572181645)) (lf 35738222026781) (lf 136903762026697) (lf 1007733)) (node (node (lf 1351717) (lf 1597612) (lf 1351717) (lf 1351717)) (lf 869299194305052832) (lf 123710025195735) (lf 140203773386943)))) (node (node (node (node (lf 1597603) (lf 3285391) (lf 1597603) (lf 1597603)) (node (lf 8412490009117514285188) (lf 116560447045686) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 125908377215173) (lf 123710025179297)) (node (node (lf 3288604689) (lf 3178821) (lf 3288604689) (lf 3288604689)) (node (lf 8707709974640019669132) (lf 16644636744) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14832771277) (lf 62129454243941)) (node (node (lf 10330573015638421454868) (lf 3506547) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 103366039732372) (lf 990910679573217476) (lf 139104396091565)) (node (node (lf 12819095703) (lf 126454038577176) (lf 12819095703) (lf 12819095703)) (lf 139100905906333) (lf 1810525) (lf 1728691))) (node (node (node (lf 73735) (lf 3424531) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 117660227125306) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8486430125394151096454) (lf 7181492323)) (node (node (lf 82814444134824463330082835) (lf 3342667) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819226791) (lf 17046683727) (lf 12819226791) (lf 12819226791)) (lf 1827023) (lf 132506789404841)) (node (node (lf 102815008792731) (lf 10469212167) (lf 102815008792731) (lf 102815008792731)) (lf 1499305) (lf 9076798002144061571270) (lf 132507192090855)) (node (node (lf 87046201075363972919820304) (lf 123155772080156) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 106115691405487) (lf 123709890977949) (lf 17114783975))) (node (node (node (lf 110511187435657) (lf 3457315) (lf 110511187435657) (lf 110511187435657)) (node (lf 8560081976655523119240) (lf 125357211287616) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 119311039013061) (lf 107598678076771388835266596)) (node (node (lf 117108257235091) (lf 3162463) (lf 117108257235091) (lf 117108257235091)) (node (lf 97318390276241) (lf 139652339056726) (lf 97318390276241) (lf 97318390276241)) (lf 8855446076609906966728) (lf 9150666052578913616040)) (node (node (lf 85837127663781805736280084) (lf 14227767303) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 34638576115739) (lf 53332287234073) (lf 132507192107241)) (node (node (lf 2617548835) (lf 116559507521576) (lf 2617548835) (lf 2617548835)) (lf 9371810785588483047582) (lf 9298167940976811344028) (lf 2072701))) (node (node (node (lf 647199) (lf 3408183) (lf 647199) (lf 647199)) (node (lf 1053944579064430763) (lf 15436636262) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1794253) (lf 108203214782563297027211302)) (node (node (lf 47832447000599) (lf 3424615) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959840787) (lf 16644964464) (lf 3959840787) (lf 3959840787)) (lf 46734814781461) (lf 68726792478821)) (node (node (lf 8117414157133615939724) (lf 17046757502) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12953559227) (lf 123709622395033) (lf 1007735)) (node (node (lf 1315106069256880132) (lf 14228488276) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 811075) (lf 123710025162911) (lf 140203706269886))))) (node (node (node (node (node (lf 286727) (lf 8523751521) (lf 286727) (lf 286727)) (node (lf 15369281699) (lf 16107536496) (lf 15369281699) (lf 15369281699)) (lf 1613893) (lf 8265145767599913156766)) (node (node (lf 1433745) (lf 3359035) (lf 1433745) (lf 1433745)) (node (lf 95119232770189) (lf 16913031292) (lf 95119232770189) (lf 95119232770189)) (lf 1925339) (lf 135805324288167)) (node (node (lf 118209782145171) (lf 3309933) (lf 118209782145171) (lf 118209782145171)) (node (lf 12550856883) (lf 139654889193596) (lf 12550856883) (lf 12550856883)) (lf 102762974708232082422267924) (lf 13429788193594314408012)) (node (node (lf 2080595991) (lf 102264782405656) (lf 2080595991) (lf 2080595991)) (lf 103916399599773) (lf 9150593986187843141784) (lf 1007699))) (node (node (node (lf 4630618117) (lf 3482023) (lf 4630618117) (lf 4630618117)) (node (lf 56628003282983) (lf 131953610063926) (lf 56628003282983) (lf 56628003282983)) (lf 125908377182341) (lf 123709622460577)) (node (node (lf 14026940557) (lf 3342663) (lf 14026940557) (lf 14026940557)) (node (lf 3154468903) (lf 14362001487) (lf 3154468903) (lf 3154468903)) (lf 13758931085) (lf 57731273269289)) (node (node (lf 88520954912905) (lf 3219847) (lf 88520954912905) (lf 88520954912905)) (lf 11437260579116744491030) (lf 1761367) (lf 139104127393965)) (node (node (lf 18144022470681) (lf 92369446043676) (lf 18144022470681) (lf 18144022470681)) (lf 35738356244511) (lf 53332555767885) (lf 2023543))) (node (node (node (lf 1237127) (lf 3424537) (lf 1237127) (lf 1237127)) (node (lf 26940786663433) (lf 16644522042) (lf 26940786663433) (lf 26940786663433)) (lf 57729259986953) (lf 15772475619)) (node (node (lf 12013723795) (lf 3391829) (lf 12013723795) (lf 12013723795)) (node (lf 62125695688745) (lf 126458065109076) (lf 62125695688745) (lf 62125695688745)) (lf 101553310987325458780586000) (lf 132506789388457)) (node (node (lf 120409073901723) (lf 12214255623) (lf 120409073901723) (lf 120409073901723)) (lf 1581225) (lf 9076798001593970114710) (lf 140203907735727)) (node (node (lf 106113677893777) (lf 138548935098396) (lf 106113677893777) (lf 106113677893777)) (lf 140200686117023) (lf 139103322218709) (lf 16577650871))) (node (node (node (lf 1207006482650996740) (lf 3424553) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 96218878664867) (lf 139650862661696) (lf 96218878664867) (lf 96218878664867)) (lf 8560262142083443769540) (lf 1062977070778040516)) (node (node (lf 117108257235077) (lf 3375457) (lf 117108257235077) (lf 117108257235077)) (node (lf 132504104607913) (lf 138553498501216) (lf 132504104607913) (lf 132504104607913)) (lf 6107603027) (lf 7449960491)) (node (node (lf 121506840682651) (lf 15033491552) (lf 121506840682651) (lf 121506840682651)) (lf 105015911211163) (lf 136904298930391) (lf 132507191877809)) (node (node (lf 11476967587) (lf 131952670539816) (lf 11476967587) (lf 11476967587)) (lf 4362477601) (lf 53332690034775) (lf 16980476092)))) (node (node (node (node (lf 1204357) (lf 8389533761) (lf 1204357) (lf 1204357)) (node (lf 11342749829) (lf 102266795671606) (lf 11342749829) (lf 11342749829)) (lf 46734143692805) (lf 6510338141)) (node (node (lf 1695903) (lf 3277119) (lf 1695903) (lf 1695903)) (node (lf 130304007577765) (lf 13893173320) (lf 130304007577765) (lf 130304007577765)) (lf 7315529805) (lf 9076870068535266394310)) (node (node (lf 7896026205551489900678) (lf 3342703) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1548467) (lf 119311307530389) (lf 139104127639781)) (node (node (lf 10805829787) (lf 109961363914776) (lf 10805829787) (lf 10805829787)) (lf 12953559197) (lf 14967087323) (lf 679987))) (node (node (node (lf 13221568645) (lf 3162383) (lf 13221568645) (lf 13221568645)) (node (lf 127004935774371) (lf 105565599039546) (lf 127004935774371) (lf 127004935774371)) (lf 1630279) (lf 1013431976714698912)) (node (node (lf 11879587985) (lf 3457353) (lf 11879587985) (lf 11879587985)) (node (lf 11879702699) (lf 15436734566) (lf 11879702699) (lf 11879702699)) (lf 8707854109071898083468) (lf 62129453998121)) (node (node (lf 14563877001) (lf 3441021) (lf 14563877001) (lf 14563877001)) (lf 11437512784544503480342) (lf 103367511432038939215052822) (lf 1957999)) (node (node (lf 18143888220177) (lf 105563585773596) (lf 18143888220177) (lf 18143888220177)) (lf 69823350956087) (lf 68725718556749) (lf 7986798679))) (node (node (node (lf 22541666164741) (lf 3277083) (lf 22541666164741) (lf 22541666164741)) (node (lf 57727649128457) (lf 13087801408) (lf 57727649128457) (lf 57727649128457)) (lf 99135754527527676485861384) (lf 1876069)) (node (node (lf 15944596496403) (lf 3539285) (lf 15944596496403) (lf 15944596496403)) (node (lf 11216124826914795094032) (lf 139652204838996) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 132506252353741) (lf 136905372803273)) (node (node (lf 981886983952629915) (lf 12885426183) (lf 981886983952629915) (lf 981886983952629915)) (lf 2039977) (lf 48934106603545) (lf 9372026984762365821102)) (node (node (lf 123708011454609) (lf 102265856147496) (lf 123708011454609) (lf 123708011454609)) (lf 140200551866543) (lf 139103322218653) (lf 136905708339416))) (node (node (node (lf 112711552868493) (lf 3195179) (lf 112711552868493) (lf 112711552868493)) (node (lf 129204227498147) (lf 14228676692) (lf 129204227498147) (lf 129204227498147)) (lf 8560262142083443769480) (lf 1062977070777794724)) (node (node (lf 14295408773) (lf 3391845) (lf 14295408773) (lf 14295408773)) (node (lf 8855234388183685070992) (lf 16644866148) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 14698586323) (lf 15906726059)) (node (node (lf 121508719730843) (lf 16107044871) (lf 121508719730843) (lf 121508719730843)) (lf 846779546229620890) (lf 123709622493385) (lf 1085498367650955440)) (node (node (lf 15235080355) (lf 12215222326) (lf 15235080355) (lf 15235080355)) (lf 12953575585) (lf 52232909938719) (lf 2089087)))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 1335431) (lf 1335431)) (node (lf 15369347237) (lf 109963377180726) (lf 15369347237) (lf 15369347237)) (lf 97926090784102505085681668) (lf 123710025212113)) (node (node (lf 3288473613) (lf 3440961) (lf 3288473613) (lf 3288473613)) (node (lf 8707709976289488486564) (lf 125357748158536) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5167947789) (lf 9076870068535266164902)) (node (node (lf 48929945346057) (lf 3359091) (lf 48929945346057) (lf 48929945346057)) (lf 1548453) (lf 121510599237781) (lf 132507057823949)) (node (node (lf 10671579287) (lf 117657945423896) (lf 10671579287) (lf 10671579287)) (lf 12684992669) (lf 14967070875) (lf 2023603))) (node (node (node (lf 11074183301) (lf 3293455) (lf 11074183301) (lf 11074183301)) (node (lf 6715398561535624495238) (lf 12482895930) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 98531217821735768159698950) (lf 6913040483)) (node (node (lf 1204243) (lf 3244363) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 2031823) (lf 11745452199) (lf 11745452199)) (lf 909391) (lf 128108608659625)) (node (node (lf 32437539397651) (lf 3441023) (lf 32437539397651) (lf 32437539397651)) (lf 105015642841239) (lf 122610110881991) (lf 61030076833839)) (node (node (lf 53328528744465) (lf 10469629980) (lf 53328528744465) (lf 53328528744465)) (lf 69823216672815) (lf 105181121531399715726917660) (lf 16712130791))) (node (node (node (lf 40133852274697) (lf 3490077) (lf 40133852274697) (lf 40133852274697)) (node (lf 10920940892388331929608) (lf 116561118134336) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 119311039013063) (lf 107598678076773038304280612)) (node (node (lf 46730922074117) (lf 3490135) (lf 46730922074117) (lf 46730922074117)) (node (lf 132503030849709) (lf 131955757547606) (lf 132503030849709) (lf 132503030849709)) (lf 123709085524113) (lf 8855486620552901755048)) (node (node (lf 18143888187405) (lf 13422878792) (lf 18143888187405) (lf 18143888187405)) (lf 16711491737) (lf 53332287332425) (lf 7584210993)) (node (node (lf 8265006124671624741008) (lf 109962437656616) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 7084410014100092207262) (lf 139103053652125) (lf 8389615675))) (node (node (node (lf 918828891648401540) (lf 3244337) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 129205167022243) (lf 15033983072) (lf 129205167022243) (lf 129205167022243)) (lf 876623) (lf 108202919607636519910162470)) (node (node (lf 47830433718291) (lf 3539301) (lf 47830433718291) (lf 47830433718291)) (node (lf 3691405347) (lf 16644882534) (lf 3691405347) (lf 3691405347)) (lf 14698569875) (lf 1071986469458690218)) (node (node (lf 6936696433977169445004) (lf 16912449543) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723839311931) (lf 119311307448473) (lf 958563)) (node (node (lf 55528088969251) (lf 13423181896) (lf 55528088969251) (lf 55528088969251)) (lf 565315) (lf 140202833862875) (lf 140204243271902)))) (node (node (node (node (lf 873787397950718084) (lf 3293443) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 117659958689846) (lf 1368103) (lf 1368103)) (lf 117111478853765) (lf 123710025113761)) (node (node (lf 5436088337) (lf 3227973) (lf 5436088337) (lf 5436088337)) (node (lf 8707709976289488437388) (lf 138551887888456) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 15906513101) (lf 57731273498697)) (node (node (lf 10330573011789929414664) (lf 3539315) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1499191) (lf 990910679573217428) (lf 132507057627309)) (node (node (lf 14966579351) (lf 131951596797976) (lf 14966579351) (lf 14966579351)) (lf 9298023808194401632412) (lf 53332555817045) (lf 135255098540210))) (node (node (node (lf 188423) (lf 3227927) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 123157785346106) (lf 1384489) (lf 1384489)) (lf 8486466157489704943750) (lf 6913024035)) (node (node (lf 10134659219) (lf 3178833) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 17047347326) (lf 16040452263) (lf 16040452263)) (lf 1958095) (lf 136904835915977)) (node (node (lf 120407194837147) (lf 10470088732) (lf 120407194837147) (lf 120407194837147)) (lf 1499289) (lf 8191327264458147414166) (lf 140203907735787)) (node (node (lf 106113677910173) (lf 125354795368476) (lf 106113677910173) (lf 106113677910173)) (lf 106115691405471) (lf 139103053766869) (lf 17114783959))) (node (node (node (lf 110512261177481) (lf 3178789) (lf 110512261177481) (lf 110512261177481)) (node (lf 1400875) (lf 126456722931776) (lf 1400875) (lf 1400875)) (lf 128107132035269) (lf 107598678076773038304034852)) (node (node (lf 10537312403) (lf 3211615) (lf 10537312403) (lf 10537312403)) (node (lf 132503030833321) (lf 125359358771296) (lf 132503030833321) (lf 132503030833321)) (lf 8265082710607389065360) (lf 1925227)) (node (node (lf 85837127663781805736280076) (lf 14228185172) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 94905178124558541550665770) (lf 123709622509781) (lf 132507192107217)) (node (node (lf 2885984291) (lf 117659019165736) (lf 2885984291) (lf 2885984291)) (lf 9371806279240076607646) (lf 9298167940976811278492) (lf 8389500989))) (node (node (node (lf 647215) (lf 3424567) (lf 647215) (lf 647215)) (node (lf 1053944579064422562) (lf 16107724912) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1925325) (lf 131407277777123)) (node (node (lf 47832446984211) (lf 3457383) (lf 47832446984211) (lf 47832446984211)) (node (lf 1499315) (lf 138554572243056) (lf 1499315) (lf 1499315)) (lf 51132995510293) (lf 68727060930661)) (node (node (lf 8117414155484147122316) (lf 85772107743256) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115557187757) (lf 136904298930329) (lf 974947)) (node (node (lf 95119098552483) (lf 14362706006) (lf 95119098552483) (lf 95119098552483)) (lf 1614019) (lf 140202833862815) (lf 1148553160883421374))))) (node (node (node (node (node (lf 286739) (lf 8523751489) (lf 286739) (lf 286739)) (node (lf 11611218085) (lf 2031788) (lf 11611218085) (lf 11611218085)) (lf 46734412161093) (lf 9371954918371161129118)) (node (node (lf 1302663) (lf 3391803) (lf 1302663) (lf 1302663)) (node (lf 130303739125925) (lf 17046683715) (lf 130303739125925) (lf 130303739125925)) (lf 1053962173398220994) (lf 128108608413863)) (node (node (lf 6715326495144419672198) (lf 3211631) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12282388627) (lf 102762974726246480931749908) (lf 132507057873125)) (node (node (lf 6375596059) (lf 105563317338136) (lf 6375596059) (lf 6375596059)) (lf 139100906021037) (lf 9150593986187708924056) (lf 1007667))) (node (node (node (lf 78582687194285503361908741) (lf 3514795) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 56628540153895) (lf 16644489270) (lf 56628540153895) (lf 56628540153895)) (lf 7822338331541218279556) (lf 1013431976714764496)) (node (node (lf 10805715081) (lf 3375433) (lf 10805715081) (lf 10805715081)) (node (lf 7449468971) (lf 14362992726) (lf 7449468971) (lf 7449468971)) (lf 15906611405) (lf 62129454227529)) (node (node (lf 10805780629) (lf 3375485) (lf 10805780629) (lf 10805780629)) (lf 11437512784544503578662) (lf 103367511432038939215151174) (lf 9298240007368016167116)) (node (node (lf 35736342749209) (lf 11544002588) (lf 35736342749209) (lf 35736342749209)) (lf 69823350956091) (lf 68725987057749) (lf 8523800679))) (node (node (node (lf 1368199) (lf 3473689) (lf 1368199) (lf 1368199)) (node (lf 57727649128487) (lf 138550948364346) (lf 57727649128487) (lf 57727649128487)) (lf 99135754527527676485877828) (lf 15504007331)) (node (node (lf 14161240211) (lf 3424597) (lf 14161240211) (lf 14161240211)) (node (lf 35737416572945) (lf 131955623329876) (lf 35737416572945) (lf 35737416572945)) (lf 101553901283135817486237712) (lf 136904835899593)) (node (node (lf 120409073868947) (lf 12214919222) (lf 120409073868947) (lf 120409073868947)) (lf 1581209) (lf 1777753) (lf 140203773485287)) (node (node (lf 123705863938193) (lf 139648446742556) (lf 123705863938193) (lf 123705863938193)) (lf 105015911309487) (lf 123709890928797) (lf 16712130793))) (node (node (node (lf 95117487743109) (lf 3457321) (lf 95117487743109) (lf 95117487743109)) (node (lf 102816082665643) (lf 13423370312) (lf 102816082665643) (lf 102816082665643)) (lf 7969930299079227113608) (lf 1062977070778040484)) (node (node (lf 14295441557) (lf 3440993) (lf 14295441557) (lf 14295441557)) (node (lf 132503030800529) (lf 139653010145376) (lf 132503030800529) (lf 132503030800529)) (lf 5704933395) (lf 7181459499)) (node (node (lf 86322065875085) (lf 15301640199) (lf 86322065875085) (lf 86322065875085)) (lf 855787295844221098) (lf 123709622509721) (lf 1085498367919587536)) (node (node (lf 15235063971) (lf 16644374568) (lf 15235063971) (lf 15235063971)) (lf 11806208975238779502624) (lf 69825498701911) (lf 16980345020)))) (node (node (node (node (lf 1335429) (lf 8389402689) (lf 1335429) (lf 1335429)) (node (lf 15369314469) (lf 105565330604086) (lf 15369314469) (lf 15369314469)) (lf 55530236715013) (lf 6510338081)) (node (node (lf 927837191354318982) (lf 3350935) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 130304007577741) (lf 116561655005256) (lf 130304007577741) (lf 130304007577741)) (lf 5436448781) (lf 9076870068535266394278)) (node (node (lf 1253401) (lf 3375473) (lf 1253401) (lf 1253401)) (lf 1466533) (lf 121510330785941) (lf 130307900350637)) (node (node (lf 10805829783) (lf 10201194520) (lf 10805829783) (lf 10805829783)) (lf 16980123837) (lf 14832853203) (lf 111830139851395718072385586))) (node (node (node (lf 10000375941) (lf 3211535) (lf 10000375941) (lf 10000375941)) (node (lf 127005338443943) (lf 12482797626) (lf 127005338443943) (lf 127005338443943)) (lf 56630687899719) (lf 1013431976446263456)) (node (node (lf 14027071633) (lf 3490121) (lf 14027071633) (lf 14027071633)) (node (lf 11879702695) (lf 16107044943) (lf 11879702695) (lf 11879702695)) (lf 663631) (lf 132506789404901)) (node (node (lf 7969714099905612644488) (lf 3539325) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 93696104730988573316399126) (lf 103367511432038389123694614) (lf 62129856929895)) (node (node (lf 35736342732825) (lf 10469531676) (lf 35736342732825) (lf 35736342732825)) (lf 34638576148527) (lf 51132995575837) (lf 7986798647))) (node (node (node (lf 40133852209157) (lf 3375389) (lf 40133852209157) (lf 40133852209157)) (node (lf 10920688686960707141640) (lf 109964048269376) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 114912455614661) (lf 64328745918501)) (node (node (lf 46730922074131) (lf 3359063) (lf 46730922074131) (lf 46730922074131)) (node (lf 11216124835161333678096) (lf 123159664394326) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 123709085556881) (lf 136905372803241)) (node (node (lf 981886983952621714) (lf 12886007872) (lf 981886983952621714) (lf 981886983952621714)) (lf 2039961) (lf 53332287348809) (lf 9372022478413690945710)) (node (node (lf 7084274890716363292816) (lf 105564391079976) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200551866527) (lf 139103053717709) (lf 8523849851))) (node (node (node (lf 95118293049477) (lf 3309867) (lf 95118293049477) (lf 95118293049477)) (node (lf 129205167038635) (lf 14362001475) (lf 129205167038635) (lf 129205167038635)) (lf 8560262142083443753096) (lf 1892455)) (node (node (lf 7822122132367603810436) (lf 3424613) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8855301943827497287824) (lf 138553766936676) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 14295916691) (lf 16040943843)) (node (node (lf 88521223348365) (lf 16107233392) (lf 88521223348365) (lf 88521223348365)) (lf 855786745484361882) (lf 136904298930389) (lf 1085497268139327664)) (node (node (lf 15235113123) (lf 12483657786) (lf 15235113123) (lf 15235113123)) (lf 12953559201) (lf 105784551419033653416149022) (lf 115457101795695841518534718)))) (node (node (node (node (lf 1335443) (lf 3227907) (lf 1335443) (lf 1335443)) (node (lf 125905692565637) (lf 12214460470) (lf 125905692565637) (lf 125905692565637)) (lf 117111747322053) (lf 123710025212065)) (node (node (lf 3288473609) (lf 3522881) (lf 3288473609) (lf 3288473609)) (node (lf 8707655931444491223180) (lf 126457259802696) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 7315496973) (lf 9076870067985174806694)) (node (node (lf 18143619751945) (lf 3391859) (lf 18143619751945) (lf 18143619751945)) (lf 1548437) (lf 119311307415701) (lf 132507057823917)) (node (node (lf 12819095707) (lf 123155503644696) (lf 12819095707) (lf 12819095707)) (lf 16980091053) (lf 14698569883) (lf 1859795))) (node (node (node (lf 13221666949) (lf 3326223) (lf 13221666949) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 13893058618) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 127008023060679) (lf 7181475939)) (node (node (lf 1543675923) (lf 3260747) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 16912449615) (lf 12819226795) (lf 12819226795)) (lf 1712335) (lf 136905372803303)) (node (node (lf 50031738724379) (lf 10200743943) (lf 50031738724379) (lf 50031738724379)) (lf 9076653868811560468630) (lf 122610110881943) (lf 69826438291503)) (node (node (lf 53330676293657) (lf 13892812828) (lf 53330676293657) (lf 53330676293657)) (lf 69823216672799) (lf 123709890978005) (lf 16712130775))) (node (node (node (lf 40134926082057) (lf 3522845) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920940892388331913224) (lf 117660629778496) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 128107132035271) (lf 107598382910851810972958756)) (node (node (lf 46731190509573) (lf 3539287) (lf 46731190509573) (lf 46731190509573)) (node (lf 132503030849705) (lf 16644751446) (lf 132503030849705) (lf 132503030849705)) (lf 132505178546321) (lf 9150634525732254580904)) (node (node (lf 33537319477269) (lf 1105999) (lf 33537319477269) (lf 33537319477269)) (lf 1116998272919339160) (lf 53332287332377) (lf 7584194641)) (node (node (lf 8265006124671490523280) (lf 11274936360) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 9371810785588751548590) (lf 9298167940976811344076) (lf 8523833403))) (node (node (node (lf 385041) (lf 3309873) (lf 385041) (lf 385041)) (node (lf 837765199746654370) (lf 15301640259) (lf 837765199746654370) (lf 837765199746654370)) (lf 12175328519692063703106) (lf 108203214755541699262988326)) (node (node (lf 30238650343447) (lf 3359079) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691405331) (lf 138553901154406) (lf 3691405331) (lf 3691405331)) (lf 8043744303020015894674) (lf 1941613)) (node (node (lf 8117288054694580748428) (lf 16912539772) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723570860061) (lf 136903762026649) (lf 958547)) (node (node (lf 55528088969221) (lf 1409103) (lf 55528088969221) (lf 55528088969221)) (lf 581699) (lf 123710025195679) (lf 140204243271870)))) (node (node (node (node (lf 1089541) (lf 3326211) (lf 1089541) (lf 1089541)) (node (lf 30239321546787) (lf 123157516910646) (lf 30239321546787) (lf 30239321546787)) (lf 125907571875973) (lf 123709890961617)) (node (node (lf 9731940489) (lf 3162439) (lf 9731940489) (lf 9731940489)) (node (lf 3288719403) (lf 139651399532616) (lf 3288719403) (lf 3288719403)) (lf 14027432077) (lf 57731273498665)) (node (node (lf 10330573015638421454856) (lf 3252619) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 34638307680295) (lf 972894631594852500) (lf 139104127590605)) (node (node (lf 14966841503) (lf 16644243480) (lf 14966841503) (lf 14966841503)) (lf 1564735) (lf 68725718605909) (lf 8389566565))) (node (node (node (lf 319495) (lf 3277079) (lf 319495) (lf 319495)) (node (lf 26940786663461) (lf 125356808634426) (lf 26940786663461) (lf 26940786663461)) (lf 1646665) (lf 15504023779)) (node (node (lf 10403094675) (lf 3211601) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 117661971955796) (lf 16040583343) (lf 16040583343)) (lf 1712209) (lf 136904835915945)) (node (node (lf 102814874558611) (lf 11274616839) (lf 102814874558611) (lf 102814874558611)) (lf 2039991) (lf 9076798002144061571222) (lf 132507192090799)) (node (node (lf 123705863954589) (lf 126454307012636) (lf 123705863954589) (lf 123705863954589)) (lf 140200686117051) (lf 121510733455517) (lf 17114783927))) (node (node (node (lf 6198790635083801870468) (lf 3309861) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 32438747488291) (lf 131954281152576) (lf 32438747488291) (lf 32438747488291)) (lf 128107668906181) (lf 130307766132963)) (node (node (lf 14295408787) (lf 3244383) (lf 14295408787) (lf 14295408787)) (node (lf 106114751766673) (lf 126458870415456) (lf 106114751766673) (lf 106114751766673)) (lf 8855378520966094717072) (lf 7449976939)) (node (node (lf 85837127663780156267462668) (lf 14362001415) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 94905178124558541550665754) (lf 119311441764553) (lf 132507192107185)) (node (node (lf 6644129827) (lf 123156577386536) (lf 6644129827) (lf 6644129827)) (lf 1581121) (lf 9298154428528259072156) (lf 114852565098911132447113276))) (node (node (node (lf 9961593105864873607174) (lf 3473719) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 97318390292645) (lf 2031683) (lf 97318390292645) (lf 97318390292645)) (lf 1794255) (lf 128108608643271)) (node (node (lf 84023517546408279781031942) (lf 3506535) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1532083) (lf 139654083887216) (lf 1532083) (lf 1532083)) (lf 102762974726248130400632900) (lf 62129722662989)) (node (node (lf 8117414157133615890572) (lf 92369177608216) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12685107373) (lf 136903761928345) (lf 974931)) (node (node (lf 11342749859) (lf 15033794656) (lf 11342749859) (lf 11342749859)) (lf 1630403) (lf 140202699612375) (lf 8523849841))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 8523620417) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 95119098552453) (lf 16912842876) (lf 95119098552453) (lf 95119098552453)) (lf 55530505183301) (lf 9371950412022486253726)) (node (node (lf 1433735) (lf 3440955) (lf 1433735) (lf 1433735)) (node (lf 130303739125901) (lf 17047249022) (lf 130303739125901) (lf 130303739125901)) (lf 1679437) (lf 131407143526599)) (node (node (lf 7895918115861830975622) (lf 3285391) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 12550824099) (lf 102762974726248130400518164) (lf 139104396091627)) (node (node (lf 4228112407) (lf 10201096216) (lf 4228112407) (lf 4228112407)) (lf 139100906021021) (lf 6376104027) (lf 811091))) (node (node (node (lf 10000343173) (lf 3547567) (lf 10000343173) (lf 10000343173)) (node (lf 56628540137507) (lf 138550679928886) (lf 56628540137507) (lf 56628540137507)) (lf 8412634141899923931268) (lf 8302034753247350751392)) (node (node (lf 11879456905) (lf 3408201) (lf 11879456905) (lf 11879456905)) (node (lf 7449468967) (lf 15033172047) (lf 7449468967) (lf 7449468967)) (lf 14832738445) (lf 62129454227497)) (node (node (lf 14563877013) (lf 3391869) (lf 14563877013) (lf 14563877013)) (lf 11437512784544503578646) (lf 103367511432038939215151126) (lf 8855504637150434525356)) (node (node (lf 53328528793625) (lf 100066027552796) (lf 53328528793625) (lf 53328528793625)) (lf 35738356211759) (lf 53332555767837) (lf 8523800663))) (node (node (node (lf 1630343) (lf 3490073) (lf 1630343) (lf 1630343)) (node (lf 57727112241161) (lf 139650460008506) (lf 57727112241161) (lf 57727112241161)) (lf 99135754527523827993837576) (lf 15772442787)) (node (node (lf 7748434236364146507923) (lf 3473749) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62126769446953) (lf 16644735060) (lf 62126769446953) (lf 62126769446953)) (lf 101553901350691461298487312) (lf 136904835899561)) (node (node (lf 837756402579759250) (lf 12482723847) (lf 837756402579759250) (lf 837756402579759250)) (lf 2040001) (lf 53332287348821) (lf 140203773452463)) (node (node (lf 123708011454621) (lf 11544100904) (lf 123708011454621) (lf 123708011454621)) (lf 105015911309471) (lf 139103322218701) (lf 16712130777))) (node (node (node (lf 95118293082253) (lf 3506473) (lf 95118293082253) (lf 95118293082253)) (node (lf 129204361732267) (lf 1597519) (lf 129204361732267) (lf 129204361732267)) (lf 8560226109437932765320) (lf 1044961022799544484)) (node (node (lf 10537312389) (lf 3514795) (lf 10537312389) (lf 10537312389)) (node (lf 132504104607889) (lf 126459138850916) (lf 132504104607889) (lf 132504104607889)) (lf 5839151123) (lf 16040960235)) (node (node (lf 121506572230805) (lf 15301927012) (lf 121506572230805) (lf 121506572230805)) (lf 855787295844221082) (lf 136903762043081) (lf 1085498367919587504)) (node (node (lf 11476983971) (lf 138549740404776) (lf 11476983971) (lf 11476983971)) (lf 12953575613) (lf 53332690001951) (lf 139104060407996)))) (node (node (node (node (lf 1597573) (lf 7584096321) (lf 1597573) (lf 1597573)) (node (lf 125905424130181) (lf 12214362166) (lf 125905424130181) (lf 125905424130181)) (lf 55531042086981) (lf 6510223393)) (node (node (lf 1187857) (lf 3375425) (lf 1187857) (lf 1187857)) (node (lf 130303739076749) (lf 117661166649416) (lf 130303739076749) (lf 130303739076749)) (lf 6241755205) (lf 8781695141208057757862)) (node (node (lf 18143619768341) (lf 3482023) (lf 18143619768341) (lf 18143619768341)) (lf 1466517) (lf 117112149942421) (lf 139104127639725)) (node (node (lf 12819112095) (lf 13892780056) (lf 12819112095) (lf 12819112095)) (lf 139101174472877) (lf 14832853147) (lf 2023651))) (node (node (node (lf 11074117765) (lf 3244303) (lf 11074117765) (lf 11074117765)) (node (lf 127005338427555) (lf 13087752250) (lf 127005338427555) (lf 127005338427555)) (lf 98530627489893313900199942) (lf 1013430876934635680)) (node (node (lf 14027202705) (lf 3539273) (lf 14027202705) (lf 14027202705)) (node (lf 12819243183) (lf 16107823216) (lf 12819243183) (lf 12819243183)) (lf 647239) (lf 136904835916005)) (node (node (lf 1269787) (lf 3359103) (lf 1269787) (lf 1269787)) (lf 12819292327) (lf 122610110882003) (lf 69826572574823)) (node (node (lf 53328528777241) (lf 13087506460) (lf 53328528777241) (lf 53328528777241)) (lf 34638576148511) (lf 68725718556701) (lf 7986667575))) (node (node (node (lf 40134925950981) (lf 3391773) (lf 40134925950981) (lf 40134925950981)) (node (lf 10920940892388331929636) (lf 12885549120) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 119310502125765) (lf 59930162274341)) (node (node (lf 15944596496389) (lf 3408215) (lf 15944596496389) (lf 15944596496389)) (node (lf 97318524526761) (lf 125358687682646) (lf 97318524526761) (lf 97318524526761)) (lf 132505178579089) (lf 132506789159081)) (node (node (lf 1286173) (lf 1597575) (lf 1286173) (lf 1286173)) (lf 16711688361) (lf 53332287348761) (lf 1974385)) (node (node (lf 8264866511433774596240) (lf 11274838056) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200551833775) (lf 121510330736797) (lf 8389615723))) (node (node (node (lf 112711552966797) (lf 3178801) (lf 112711552966797) (lf 112711552966797)) (node (lf 102816082649251) (lf 14362894422) (lf 102816082649251) (lf 102816082649251)) (lf 647245) (lf 108203214782563847118798918)) (node (node (lf 1237015) (lf 3457381) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 139653278580836) (lf 1466419) (lf 1466419)) (lf 14698602707) (lf 16040943787)) (node (node (lf 121506840682645) (lf 2031623) (lf 121506840682645) (lf 121506840682645)) (lf 1548349) (lf 123709622493337) (lf 974965)) (node (node (lf 8338730055520019054755) (lf 12886310976) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12953460897) (lf 105785658228184424664121374) (lf 140204310388927)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (node (lf 15369281669) (lf 13893025846) (lf 15369281669) (lf 15369281669)) (lf 125907840344261) (lf 123710025179345)) (node (node (lf 5435957257) (lf 3547567) (lf 5435957257) (lf 5435957257)) (node (lf 8707709976289488486540) (lf 131954818023496) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14027432133) (lf 1908841)) (node (node (lf 10330320810210796666888) (lf 3473779) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1351829) (lf 121510330671253) (lf 139104396091597)) (node (node (lf 14966579355) (lf 125354526933016) (lf 14966579355) (lf 14966579355)) (lf 16980091037) (lf 999920078253867162) (lf 1859763))) (node (node (node (lf 13221798021) (lf 3391763) (lf 13221798021) (lf 13221798021)) (node (lf 8486322024707362447494) (lf 116560715481146) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 7896134315035445444742) (lf 6778806307)) (node (node (lf 1812127763) (lf 3293515) (lf 1812127763) (lf 1812127763)) (node (lf 16040452267) (lf 16913129596) (lf 16040452267) (lf 16040452267)) (lf 1695943) (lf 132506789404873)) (node (node (lf 10404368998033204142098) (lf 10201653272) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1581239) (lf 122609976533143) (lf 110621361578709332567638062)) (node (node (lf 53330676293649) (lf 117658213859356) (lf 53330676293649) (lf 53330676293649)) (lf 96114251527134608856825886) (lf 139103322218715) (lf 16712130743))) (node (node (node (lf 110510650499205) (lf 3178785) (lf 110510650499205) (lf 110510650499205)) (node (lf 15637749927) (lf 123158187999296) (lf 15637749927) (lf 15637749927)) (lf 128107668906183) (lf 107598678058756990325784612)) (node (node (lf 10268876947) (lf 3277149) (lf 10268876947) (lf 10268876947)) (node (lf 132504104607919) (lf 138552827412566) (lf 132504104607919) (lf 132504104607919)) (lf 132506252353681) (lf 9150666052579047833768)) (node (node (lf 51129505521685) (lf 1695879) (lf 51129505521685) (lf 51129505521685)) (lf 1531963) (lf 48933972287513) (lf 111225344864161882050265136)) (node (node (lf 1335331) (lf 13892911144) (lf 1335331) (lf 1335331)) (lf 9371810785588751548574) (lf 8265136760400524181660) (lf 8255266875))) (node (node (node (lf 647185) (lf 3359031) (lf 647185) (lf 647185)) (node (lf 1053937981860438178) (lf 15302418532) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1679555) (lf 108203214782563847118569510)) (node (node (lf 47830836387863) (lf 3408231) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959840803) (lf 139653412798566) (lf 3959840803) (lf 3959840803)) (lf 1744981) (lf 62129722712165)) (node (node (lf 8117414157133615939732) (lf 17046683655) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723839311901) (lf 136904298930377) (lf 958515)) (node (node (lf 1315073083908046852) (lf 1695916) (lf 1315073083908046852) (lf 1315073083908046852)) (lf 680003) (lf 140202833862871) (lf 140204243140798)))) (node (node (node (node (lf 872488965) (lf 3350935) (lf 872488965) (lf 872488965)) (node (lf 56627600613411) (lf 125356540198966) (lf 56627600613411) (lf 56627600613411)) (lf 125908377247941) (lf 123709890961569)) (node (node (lf 10805715085) (lf 3211591) (lf 10805715085) (lf 10805715085)) (node (lf 3288719399) (lf 14227767375) (lf 3288719399) (lf 3288719399)) (lf 14832738501) (lf 62129454243913)) (node (node (lf 10330573015638421438472) (lf 3449251) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 34638307680279) (lf 990909030104334484) (lf 139104127590573)) (node (node (lf 8191210140627843104918) (lf 138548666662936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738356244535) (lf 51133398294557) (lf 8389566549))) (node (node (node (lf 581639) (lf 3375385) (lf 581639) (lf 581639)) (node (lf 22542605918217) (lf 126456320278586) (lf 22542605918217) (lf 22542605918217)) (lf 40136939708425) (lf 15772459235)) (node (node (lf 14161191059) (lf 3342673) (lf 14161191059) (lf 14161191059)) (node (lf 1450033) (lf 123159530176596) (lf 1450033) (lf 1450033)) (lf 62128917192777) (lf 136905372803301)) (node (node (lf 120409073885339) (lf 11275395112) (lf 120409073885339) (lf 120409073885339)) (lf 16711606441) (lf 9076770979996205891734) (lf 140203907735783)) (node (node (lf 123705863954585) (lf 131951865233436) (lf 123705863954585) (lf 123705863954585)) (lf 140200686117047) (lf 139103053766813) (lf 16577781975))) (node (node (node (lf 7379454317793297612932) (lf 3375401) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 58827831894059) (lf 16644571200) (lf 58827831894059) (lf 58827831894059)) (lf 128107668971721) (lf 130307497681093)) (node (node (lf 10537345173) (lf 3277151) (lf 10537345173) (lf 10537345173)) (node (lf 132504104607917) (lf 131956428636256) (lf 132504104607917) (lf 132504104607917)) (lf 1728595) (lf 7315742763)) (node (node (lf 85837127663781805736230924) (lf 14362402902) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 94905178115550791936065562) (lf 136903762043093) (lf 132507192074449)) (node (node (lf 87650737709102135901454371) (lf 125355600674856) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4362592317) (lf 9298167940976408625308) (lf 139104127525053))) (node (node (node (lf 1187975) (lf 3506487) (lf 1187975) (lf 1187975)) (node (lf 97318390292621) (lf 2031811) (lf 97318390292621) (lf 97318390292621)) (lf 1794243) (lf 128108608643239)) (node (node (lf 118207768879251) (lf 3539303) (lf 118207768879251) (lf 118207768879251)) (node (lf 1466531) (lf 16913465468) (lf 1466531) (lf 1466531)) (lf 102762089264516544363790356) (lf 68726792429645)) (node (node (lf 4228128799) (lf 11543969816) (lf 4228128799) (lf 4228128799)) (lf 12685107357) (lf 8265118743802991411352) (lf 974899)) (node (node (lf 11611185315) (lf 15302230116) (lf 11611185315) (lf 11611185315)) (lf 1728707) (lf 140202699612319) (lf 8523849825))))))
set_option maxRecDepth 524288 in
private def p2478430 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20c04083da8a831d143fa453b8a761e442a043b785860b241db888b00f920c64838830991b163c1b34c8b9476291c2f28a3899031c6c3b44c7598ea3202214c3fb0851322635b873f0ed523d649888f48bbb053c2ee4c878e761c243b44c85857e1da227cc78709f2195a07fc0ff0a79320e270850099031dac3b684a50dce121263fc0ef0a4d31f624f849908c531ee201846298f30e745fc4c778bee1fca63ac3fb07fa118a639c3cf07a20232587c47b161d31c625d84b50ed531be27085288bbf120c2ea45d98bbe11e42ec4c6d8c7a3182635c6ef04ed31a60fd82690521319e13481ee9023248440880069137247444d4c6581f2046a461c9290806230c27e4c6381e2046a630c7b90e7e1a2a62fc7b90c8a1e6a62ec69f085a111429288cd1149048e05280270246017262dcaf70f5a28a262ccad90f5e28a262bcc3f18ab21dc08e4c53965a217a45cc8b908e9314617e837d0631313e319869d17ee30843294c4d8a3a312e3cc83188c7318e431d8b1498931e7c2d2850096530e7c17883e5165230fa623c7830a01311607a80f1102d310e1c98a08983f102460f4c418f1614025eac79f0fba2f542804c3f81f21ebc1934c3d885a19d2604c2dd05a20232437c86f00f921262ac8c089087247c4214827904e2122416c82d00f930ee201844685d70bac1f84c39832e053261bc6bb0f9530d6037829890cb1c8c3f4482390462192431c91f10c530ce10983189863128c3344c2f8d5a1992616c0d1181130ae178839f044a2fe45b68252905320a44314c29869627a2459c8b308e9309e12d835a984b2194487884498470e545044b419682230a610c8eb10c1307e3198650983b1024352865a983715540da81189833195c3c385029827154c6094c17901e2bf260ac40916fd304e20484fe981306bc6044c11880613fa607c577181b1b143e54c0b8aae302602a811e916b1acc332481988ea206445a4c0780de0a6a602c221075a0c92423c8e7108d2c6e31f8b1b0fc1300e20e8666980320a44214bff8fba1e043294bfd8d5612fc2244bfb8c7a1efc21a86b10d212fe63d6822506492fde34e8225049d2fd611286a304a12fb62dd8bec97e7170c2b68520919b24c44664bf1817a163c0a4488b9062241c4454bef883e14625f6c4eb0a3d2fae1c687e497d318f420c86b10ccd083e10784230ccd2f9e39c86430d152f962f884ef0a712f8e2f987f297c32c9c49242d585aa023216bc2e705ae02325efc4d501192f7605582b1011907563d483ab0e5e1a8458441d183a202040ea46e18dba1b843284bdb89c2149a04bc447012e11125ecc7d506b52f5e3a182d50ed52f5649588c5923e23125e9c7a907620c9a429c853011a04e41e3836690a709944294bd189a218b25e7c4190cc52f363208664916322c423a4bcb85e20e7c1ae4bc986fa0d9a429c3c506c920964128852978f0f2c1e6808c978b29643888a5c978717dc3dd87f6978309a41b54b8d87722e325d8c36706d6063c5d842cf859e02325dfc3870fc92ef64068afe97771b2c3e54bb98f2a146a5dbc3c1078602325dac7b10f952ece134829297630ad40464baf8c7a198a5d6c395175707fc18c4ba984262e9e38f8664909f24a44274ba58c4a18bc0c881cc9747128424f87e097431cfc3fa4b9f873e0f925cec4350f7e14fa5cdcb2f0ce92e663d987b508752e5e3c78664972b231448f88509727106433343bf877e1ef43fa4b9187f60ff42344b8f85220a4c2548070971b0eec04648ef91de243c4634b8b855e063c0464855904e2152475c92911d52e261de8366970f1c643f14b8589d6146a5c1c46b08d2125c2144b818a2e18ba5bfc4e10a052df62fb8b7b8f7614f25bcc0dd16e52dde38f87e290d7248c43545f58bea165a535ca6b003515ce2be8573158d2dd64ad8aa101192dce27680c691db247c4764a2f945e252400d4b71869a0d244f242e385c61daa5b7c7b30d5e1f2a5b6cb2710bd2dae320866696d3191c3cd4b67832e052243bc877126220fa5b2c07d08ea20b449188b096c7120c2ed45098f2a14243334b618b8a146a5afc6bf0f952d7625087e896b715b45ab4b598ba21f925abc5c30a352d56274853e96a71b9c34548f9923e23e2440c827110124be498892e91eb23d43384b51832603040824b4f89d214f25a6c93310f7247c43d4b4b89d61e6a5a4c7730ede2d1e1128670968b1c54170829b01461db25a1c4e90a712d0649488409227244c3c64b3f81d20c6259ec37f06312cee3d686710f120ca259cc0f905e20ca2451c0a904b120d6451881f80fa207c41a4b358d7e2cd259bc7150426199259ac7150cc9232641288c896670a6c14b81e304f5249e49489269663135c3154b2196421f8a597c8e9165b24c447a4b2b872a27ca594c88f164f24c443b47618ec202c2592c1e50c9120a648f8892902f001c03e8813124620b2031c15f02b2018c0998829102b001c40b88149647243c4774b218e3227ca58fc4ef0a8522564138894963b24a44614b1b8b6e171c2424b198102020c1e94b1781920c6258ac00708ea205448e88b29627170c3f04b11871a1f8a587c4830bb92c3626b82e50ed521be415892110dd2c2e0e281bd01191206240801a9613089433887890649141e3d780f90a9e14a227fc4ff0eea141a583c2290e6219c2582c4190a31) (ReplayFast.packedGroup 6 0x323c0dc4d4793ae003c00c801711b13516513833d15fd350e19e8a269a83076c003885d03f134fe1c98a069a7b1bdc31a86529a770e545024d39811202041764957801e255a69bc39d0e561fd269ac3970fc934ce099835e9a63086c077833499cf29446734d2f8d2e194c60e8633149a1aec52d4d2d8ac62952695c55719f133460078cd09a531ec43db8a289a4f132c3b64d258cd62c746084d1f81a2169c68f8b909a47111c32b8d2191d6229a68fc841163a304a68ec6e70e91346e05d81069a3310242254d17836a06b44dc4d15872a27aa689ca170032003c00b891899c71ed46714d11867a282a687c4e10aaa306c2938d0d919a20fa685cb1d09fd34261ca89ec9a0f155406885a70a01341631e86af0cc91d2e345869105761d2a44ec39512fd215e07c84e10a9621e443f8b1d108e22b4280811b023224ec2c38051030206e42f7889d10ad340e40d88a1086134063d682250d3a33f267fc22519fb18cc33a4cfb8ace303267cc6a90812306267bc34714c1334e0078cd299eb1c643f44cc9801e3322679c0510366047a678c0550d560952677c11f023201446164ced80960942675c9f714061c5c66bc00f19ad33a6272850099cf006400b800f122d339607380db1235338e35d8ce18ace1f2a66fc839108932ce3548cb299bb001c436826099b71ecc61b4cd982fa05e406d814c99af005c00c88d2962f07c458b4cd5886a1192669c019002e28ba668c019002e23ea5fec0550ab22ff24abc01912ad331e1108cc6999f0d1c5154ccd987e24ec665c39d0bc21fda664c019002e246a663c21d1859331608d887717a5330e20584fe998321fc4568528996f0d1c52e4c9b895e20d42194a87950e269263ac6af0c7a31c63338665173312842124a8786e227b2541c7b314ff1ad43e54a7b8f520c9253cc9d5139e205a53bc4d70ed929ce3a286430de529be1848c9b002d29ae29d853d0f7e10e2533c63f0f352996184830708fd292e02c84d5016128464f88ca3052e128c28f49f1894a128428f43c782720f1c1b445f586060f241b2414389d6050c2da85f493a30dec16882dd171a023409c836892b7163c4ad89af860e0daa4c4c7990a3d256e23f814506120daa347c68f0f1e1a4a0a2c14508fd255e00b892892ab0fec28f494f8e2a1c2400c88e690a70e0c429493b8f5e32da00dc96d003524864b18920923f25d448f491d926e247248dc971123524664a28918922f253448b492992b629aa48ac95f1229243e4b4890e91f724ec47d48e792ce239a470c97911c1236649f88d891a7250446948b792a622da242c957090922364aa888c87fb011c1fe4923896e2e6221dc4b7087510de25b8436887312dc21c4433895e10ca218c4af086110be257842e88670fd4219443187ea10c2217c3f5085d12164a7848480330064242400f801e121200bc0170909006e53d801a924329cc00d491f9506006a48ec9890035246e53f801a9233284400d49179496006a48aca6f0035243e53c801a91f726bc00d48e794ee006a470ca87003523664e8801a91a727c400d48b794ca006a446ca67003511fe23f801a87fb0ff400d43ff87fe006a23bc47700350fee1fd801a8803100400d481d911a207223ac8e108e901f6470807c800f2384003483b923a20ea450c91d114122c649188b09027248c40948219242208244ec92111b1225e490889c90d3225c43440b9923e02e2454c91f115120be494882e905724a4415488592522212456c8e711a522ae47388ac83bf243c0ef4025921e009242cc90f11f520e648788aa8f1b245c3c6483792321e32419c91b0f1920be48a878c88eb22dc23a41df90b2077a05cc839017120ae41b80b880fb20cc03e4821905601f240dc82f00f900964108024800f206c003481d903a001a1dbc2c7076d31766388c74988b1eac62e4c2d8076311260cc7a11831214e18188528c730fe431c4b918aa630b25c1cb91170532de2a58cb6983b1e8460e4b1b88022c6a583c7ad160d2eb617f8bac97a70bc45e9473789661cda262c4ad098917b625885ec8bdf12c42f7441387e6104a219c03f086510c601f8430885f00fc21744c3895a130a263c4ad098d03f601d80fc97bb12ec5ee4b9987fa2e62212c3fb08490176020805c89bb12d426e44db896a136a26cc4b509b1041e0218106820b010c082410b8086042a11bc045046d08d602282348e9312ec3a44233808a08ca11cc0450471181625c860489eb0ffc27a442787f6109a3a5c4bb0e952c962008b248c93100432446078972181a301c4b90c0510ee1fe843a886f0ff421b474d89761d3221cc3fd08710426021810880bf010402f4c6b856e31aa091c04102452fc60b38bf096a3010c5a84cbf8e5e32f63198670997717dc3144cb98f7e10d43454cb789c232d607c8526906320c403e48139026001a659c409088d32c6135829292631cac33848839262220a5c5c0ab171532be32081ee995b17dc26885610c49244e498891299570b84169808c995309a41b24ca789e6031a1ebc26b03dd0f561eb808907a932962c587f69947129425382969943010c02289790f7a0cd264fc7950de532761818383193709b41b24c998e761fd264bc499094a1da264ac7150cd5324e0f4879a992324c412d888306b513e627c84fc991f01f4415892110ad241e39587669117)) (q (ReplayFast.packedGroup 6 0x3bc07c8a390f6a14fc5b784389bef1ddc3b7811d107e2c9c1938329075608945238c5f147d35de3bb87750ede28d43c884e909d628e400c80f9023a20fc59388cd187e0ca465a8527073a086c2f08d7703dd1f7e6e48df31bea0c6452183471456148428e858d0fbe20345224df58f320c0417f851d084628ba6f9ca43199e290c19e8a0b0aea260c2af8a3901f215c44a48437146206d42a287770ede0d2c3e387c91396015408e883f164e0ca410d8225147e18f43484dc9842627b23efca350fbe1734334863f19a534663cc851a99df17346694cb58eea1dbc51c8c8b196932a63da855f16850aee15c82bb0fe932163be84e109ca19d4409889f085d16b615985ac90cf1d4c48f8835860e32a23a9c309027a0d9a327cc3f1b4a24ea2d6c1e704ed0b5617282d48b3f1f2c35a86cb0871044e08984c38696279a0eac7b50ac617dc29c853b09e22f0c19f81990209044e0898aed0d8a2a6c0ea886702262bb43628a9b00aa1abc57a8c8515f61a5c1a38a61058e094c1128d428227321457d8697156a2a044b9811315ea1aec54d81d511e2130c46588271a31130e20485570f42034427f85031a56167c3c381f51be507564238d188227192c11d8c8515f61d4c34b866d0da633dc19e8a27044a1eb421e85ad081e1044319860901a22ad45408973035a0b1c6e481f30c9e2074261854b15ae1ed40ea885f04a6014408988350ce222fe395872f18ee2c0a40ec2c7044a1eb441f8845164e2cb44118b0704a601446168329065637641d4882c898733bc6af8119160e1cc40788b2d103a243445f84c30ead372616382250f5a18cc3d08c4f17ee217c59687510ce116b62d68cf70a962b5c3da86330f422ad45408973058e0cf451387ad044a075442f88e904a622e4328811300a21d44338883591fe2204194832b1bb237220eac2250f5a2c9c59681d50ce22c0c3958c768b5b2ad45408973068e29840d682c71a8618cc3d080d10f5a089441a84ff16fe16b42cf8df50ce219d4396842f114222ca6fac7a111fe23dc43488eb1b02093c6f9c65103e61bda642c7530d2e1ad436686cb0d7e2bd44f38a9b15da155c02a8409067a289c3d68225190a34666d58cf6990b18cc3d0883f1082211459688eb104620e4338865104a6346439586f519091d4e6a18ae301a21a5c6f98aed0d5e1afc36286c715ea2bec54d875313cd37ce0688ae3035e169c3e48df313ce347c54d86cb15f6203c67b4835844a1eb446088cb165a209c58386750232357c07c80f5106a10ba6f9c55512ea1b3436886bd15f62a6c21c84bf1826232c462882711ca046430880ef01f2178429d8ad68ea71eb41128055109220fc4208845165a2c7441182530ea62d2433887871a0d37c668f8aec9bdf06340824ded89a211b233bc22517f219dc6f5c85910f937a628c8de78a36379601a84269bc7132c3174de186de0fc26efc5b50be618a26eec04b019e047a2f5c8b30bd6206a6edc0f701e6205a6ecc2f305ea204a6ebc7ad0d46375c3c4878717f236942924dd78f5a089433a88ff11fa22044568bf90f161492640c2e1099e32026eac4191b9e199a6e9c5f7168537461e487bd1931373e3ca851c9b9b0e2c4d44dcb8f5a0894338872b1ab20c926e4c3a9074e20b26e3c6a3085a1eac2238449080612f433187650c623716395866e9b6f31b439f8db69b871ecc348868b1b830aec1194dbf8f6a158c3e54dbd8a0636ee5a0811a9b73084c64a4db78a661fe26dac4090d5236ce328878709f936c63208b369b5f13446d6c5770c5d36ae06881ad18152e663578b989977158c65d4da98f5a155c270842d01f2369e66083289b4b22b443f4b998f6618f4348868b0e8e08cc00681e11a0a2e643334d8f937a039c6c74da3934e039c48c4b7f8a962dfa6d0c7b1181d367e1c980db0631367641c88c69b370c0417f891a9907152c6414d998262068c0ac4d978aaa31226cac62b08be18a26c9c4f306021e6a6c8c92b118a13fa6c7c9bd01b6243a6c6c63d166d1cf639e87689b17039c06d89289b1318d43284c0585e2301237ec2f101ea1bf26c3c73b0fe536164598637102924e649c89ad16c9360e077842b0a8535c62fb8d7090d721ac4164d8191d62c7420881f5183121d61788bf8859b21d416647018e02240e23a89029aff138c27e4d7d92ee2a145b24d7b872627126bcc9bf0726280a0d3c1a701ea04726bbc6ef0ff535d61c58389134935ce4dc80db01ce24826abc30112312aa631b8d5694eb18f4358866492cb2aa453a896516c935c62b086289adf13bc3cd4d6d864a331c1934d6b8362206a6b4c6410801359e32086689a3312f42688a9b00aa346245cc04b03ea09520ecc25503b2094a37ec3af064d1bde37e86f70c9e22e440e84e5019a140a550cab70032003c00b891e92af2a844ab44898912130a6b2c7110fc1358e673871714b93586265862a9abf01440d5811e9abb1c643918d5b955e00640078017003535661ce87f4876b0b1c4f743b3876a0ecc4164d5783e6194a6aac0db01ce28ba6a9c0510362047a2d9c1ff180e00622c3c5870a02123c2d94021849e00841294d518c7619d26a7c38d072e26aa6a6c31905f60d526a5c395072e26926a4c3ff08021e6a46bc8b1091f140424785028b67206446b85b2991f0fdc1f985028b0f138c2c385008373) (ReplayFast.packedGroup 6 0x66c05d81049c23127c2144e0f8876159c21c4df79bee198a706c4e10a49382e27485189c1303bc29d4e078f0e19ba702c6430f35380e2dd851a9c0318cc596866e9bff1afc33184971bfb1db43b282b10e9928d63658ce0854f28d452082a70e3227b26fdc2bb07a537e63c5877d1ad924c649887f49bef00dc2124d098d3618cc6844bed8dce2fb26fac42d0cdd369e2f087f2986f1ecc2b88c36946b0d1c5158a351b4d34465a08c1a9a13233c46888eb1072216432b8447047e19d2678c72b0fe533863da8ce099df0ca443b811a99a713842808525196b2c744674c45919221fa5f6c2bd0e912f4632888ef91de13f251acd090fca0a9c51a85c70b6e334c38789ec905323cc4348cf08a170644303414b835a1404091cb410231025e5218ccf024628dc3cf8a450f4228f404b850b062a052a285c50b1b4e2902285c097024628dc3cf87a117a22912091c123012e03740758a2e8247290c091850b148a1e7451e86bf1482202c667450b8a1629044148a370f4228f45f6814b188a28ea5f6c315012d20a668489ed0fc61f943878cee8a17048c35f8a3d0f4228dc68487e30e0e33bc3f2412382462fb44c141239486142c5208123068e28ac6df8da68247048c68847758a4e343408c41239472142c5208829024637d44e58097019203e465a87cb0eea21fc423811b00aa28c42b885771bed1dd62858a4110521f2c51c80f9024637d44e5809701921ddc3ba876f12920c9c194839d043608943fb8a3f0bc219143488527086e23542b88577104e37de51b8a3b1836333a65aca3901f2142c520882902461ddc3b78a47196a21fc19383ab199d32d651c80f91bea272c04b80c9108e22b408d8cb500aa28c45c0c5770f9520a66fa89cb0eee1dcc3b787b10f6e1ecc3da8a47141628fc51c80f90d42089439783291bd619c2285c8291702291404b850b146e1e845e8c3151b8a28f2285c829024637d44e580970abe142c2b68571147228c402a8df51396025c17f833d068e03a45058a2b1a2e03e46fb4b81812e1e7c3ce8a37147a145432082030ccd20a6091833d14161f2c6fa89cb012e03243bb87750ede1ec43d987b5147e28e411280f9065220a443f8a31108e22b408c8527196a06842f08bd0824737d404b89490a8a37ec5188a431bf228dc6fe8a411bfe1ed44918a390a9e28ec268846b08c6048c5c04dff8f96290a6fec545068e28ac3e587b1100a291a6fcc5550a9637e26fdc5590aa2290c6fcca3b1b7e28e26fac34b148537ce686852899df28d42dd8cee9baf1ec43cd4dc9835e04623efc42d1bad025e04b8a370f3e29143d08a3d0fbe29046848dc58e221f8a3efca43068e28ac3ef8da7901e28ea6bbc8ad11f92fb61a68a428fbf025c51b87a1147a1e7c5228d0902971f943f185b70fbd025e0a58a3d0f3a29145f6809714762d4e2e187e4812f052c51e80970f322fb418c81f114860d344c184e914720cf450580f90696272c1a38a2b0f2a252430481b50a9e2d4c51884370d5220a402a8b5b147e0474163883f1482233435a8c6119692d4e521814b147a1e745228097068e28ac2758a350ae22d4c66985cd082a14825f6c14b147a1e746848a4496e71aa402a8b5b84aa309408e40979486025c2a6c34b1395025e2a68a43012e34422a6ca43029628f43ce8a4516b628ec3d883470a9a291a04bca43012e14742ba89830ae228c402a814b147a1e745228a3517da147c2e68cd316b628ec2e889a9035e157c51c85450eee03e4414811d147e20fc59388cd187e32d41ce8540812f290c0a58a3d0f3a29145ad8a35012e15c420a851b0b76334c5b98cce99170d344c14b7394762d4e5b9880f1481025e521814b147a1e745228b5b1476025c5a98a83148231161a3880f14552fce1638cf096a714440a58a3d0f3a291468487e48a9b201c51540979486052c51e879d148a2d6c4a48a3f0872025c5a9854d14712d4e3da855f0a7214fc28d819b093e109c005833d069a04122a6ca31029628f42018a3b0f3a29145218a350a4615345a98a411746334c5b9c707054f34243f140979462052c51e869b0806290c3ce8a4516b628ec3bb87750ee61dbc4a38a2d146611e42dd84270a3600742a285750abe0cf44c18a39141610b407c850711aa23443f28beb104e220441c8859072e28ac04b86750cde26a40da82a7044e046461f80cb0752205a5a9ca39085a28ec3ba87730ede12fc34f8c45088a178464588a50f622cb46e287f28fbf28d4385871d19a5052e5218a351b92052c2b68df5068e0c643ef8bf30a42373c2e285b50b8219a41cd870d19a51f7e52189491b92052c2b6834d13060d2c4e58df506320d1c19e8a0b146a106420f8a310fbe1e543c884e909d628e421b8cd301f215444148a3f0d5e2d4c68248298eee1dd43b78225085a369a3efc41f145615b451a851b16b62d842da8a450736334c386863f0cca1afc4058a4082d720a4129414b9486372419e8a0b0eee1dbc51d8df3068e0d2c1a68a2b1396260c0da8df506321f7c20c84231462156402a8d77145e13b428d814b023a20fc593832706520eac1128a47147e1ec431e879a829713b44a480ef01f22dcc51c816b0b1e29ac0cb814a9aef290c4a48dc9147637cc1a689830696272c3ef8419146201542ac841f1bea0d1c51581b5067a282c3208d771bee))) (q (q (ReplayFast.packedGroup 6 0x2712667c217199e198a717ce2f114d337e66f811c99fb2cb467e4c2398461ec43da8ad90f662bdc694879101d60d2c3e3834d13d214744d0841b1d822a72611cecd0f621ecc57b8d29069627a461187b515b225e43c88ed71da203a40ff8e8316c2174457283471d9e2c0a76dc26d06d53b66054805c9daf1ec45044ed588321472766c7b11412308c3c98e5a9d8b1c3c3f14dc981f2153c6e44c238f623b145728ecd068e298c6118ed3901a2c0a768c5710aea2a7476089a09d9b1ec47628ae51d9a2c0c3d883471d9f20345314ecd8f621f943f184a50b763afc765c70f14113b2610c83189d8b1ec44e28ec906de1ec41a38a6306ee3b12764c7b112f2248c3da8ad90f662bdc69487c5068e0d2c1a68a6313d226840d68ec1153a390457e82c71652025c4058b030b863b1e1c087e49d8308947604ec596a62c0a761c34d13413b0635182a69d7f2aec00c801711c12c3e3a4843909a618b431281c5161d3af656384e915a914de319869b0ca514d629b853508c9381e4668b2d1c0e14a222bc54308ae14f221bc047086d3aee28c851b006a02ec2004d9d9b3a13f275cc63104361a4267ec69b19f93ade27881030a853ad61c1813d02f530f634d863318793ace203840d1629251e319869b08121e8471c89470cad3ac62048eaf8f42195a756c19d0a853aae01a84249cf31db473c876a9d5326ec0738e8a9d4f20244058a569d4b14a441bc8ad106d3a8e27085af01a22f52750c3950fc53a7e47286109d3b1fdc3f982bd0e9211ec24186e70fc21f8c1cb85d69d1f11ec747461989ea1e6a30bc6190c2e02c24a3c8ad11e10cb63d689470659369e3958da69aef1eb421680f91aee19ba6d9c7dd125623144768db29d3714cc3f94e998b72165a60fc7a1183d3a5e0ce86029d2b147428d849f084d3a4e376879a9cef030473b4e9193560e4c4f74e8f8906175a746cc6b0ff53a2e47380db13753a2617e838106cd3a1e2cc85a71a6a269a742c5990fc910a625084289d07146c28c80dd07f53a063a187f498ff178463f4e7f8f3a1bec31986990ca532fe3d28cbe9cfb2c746414e7b897612e43f94e798dce1d323ebc7d710962afc2a78abc909715542a58acc8faf26444ca8547132504de418884b16ca04dc3eb835c9cef064c083425f9166097c40d4b578ab62d5a73ac5f30fed39ce01584289ce316bc6414e6f901a203c57d4cd189061bbc1b580c10291306658e88eb18312f2617e8bc8936b26d46684de989d2156c2e18de89cdb2acc385871d199139ae55987170e0e3322734c0550ab2047a733c2b5057207ba6b7c7bb1add30c62548c309ccb2fe461f8998963f11fc48a83fd00861eec58f4e63890a005c00c83ff07fa24542fb87bb0a8614e42b281049cc31c246584e5f8836313272ec31907120d5251ec0f105ea28f41944e5b87262cfa72cc5030f0e19426c2c6351b09395e3dc8e569133204444c84129caf1d1c1e087f4854317dc3dd8538853f0a8414f867097431ee45d04871902621c26c6c6ad1b1939562e987170fcd394e14d82910e1209ea726c1c31c99394639c86431971393e39c86430d19225e44b88ba9c9b06ec046407382ee05cc25380729c97128c2124bdf991239245ef4c6d8d5a31b2724c73f0f721fcc0ce87f49487025c5214dff8f021f726d4c5990fb915360d0811e812f025c2a64ccf884a11ec6ff4c8b89d2157c28d41d58ac607545da86bd0da210e2622c8db0bdd05fe07c8827110204740bf8c3e902f088410e8816947b08fc08d4a3b83360412518cc450651282e5938b2d065219d4077842b0a7d25262058502812f025c66742a78f5a03e42a8842d054e14a43c587870652251e6f58674854f1eb446a88d11102216419487890ce9025e645833d141608ec1538a4512922004406880b148e28ec5208947146e025c2a285770ac628c451c84370f5e28b451f82250d4610b471c8da911a21e2442c8674945b1ec435a8692812f251c51b82a7148a200452387b1101629044068a3b1916043419e8a0b012e25243e586cb0d7e1ad45188a3d147e10e45168a391c8f17dc29c853b09e2386608281990fed28b63d684090aae10b46848e38928f0a9c5228801148e1ec44058a41101a28ec645833d141625244a38a2d146615b471487cb0b3e28c434b86bf0d6a015451e8a3f0f5a08943198e19168628e407c842d0cea23fc4408e330655386619e8a0b054e29144058a411002291c3d88c8b101a28ec2b687cb0d6a28fc3d686bf147a38a451885e10bee28e407c85511c3128be17f8301145d3916270850697031ec45c04e439bb220b2720c57709a2118c235802b00ba02940538daf0c5a162c62e46938e7e2e8463086930c8a38fe15c82329c7b1e2c2944e3b8df207cc58a4e398f5a03e42168c6e9c6f03a45b04b6d84a62db41954e35819a034c4094c4b872603a46258b609c670ea41d3888110d2094412981f503e60b14616882d1bb20ca2718c5f70ac614ea690c6511a421112717cb1d09f938b642c88c69c57154408e4e298ae22eea103c20700da0a6c14886eb04f5389e35e86929b3b36742254e258806388e2cc85189c431a7c2168448997f1a6465f4e1f8d962e0270ec6bf16d5386e20186509c331aa43198225085a19d46bbcd770a55385e3d987ca9c2b190433386650e3a1092709c53f0a72) (ReplayFast.packedGroup 6 0x1d44522839f0b0d1d462bb8975156e0bf4628837d0ea2270c0898ac901d6037448f826906d60d940ca8bf1178e052426985f30c491d461be8c5105fa25d455b8cfb01ce247c4338269079a0f2c5e3836b1616134c5f8862e8b0f08943d68633058e18244b982f117f221f443f8859115a19c439688bf15ae1d444e18c4b15921e8449d83f70a96161a3a8c1ad06e20f92088cda115da1b2c57d86bb15ea08943d886970c660cb442f8d53140e07c41638253111e03240888115138631445228371173d0cb63d68b27165a19c439588bf15ae03e46ac832a8223032435d8af5044a368457686330d962bec1638577087a1a5c30487b112e62a040f881f3140e312c1c98c5115920c645228e3505de30ac1cf889f02220cb42178a81156a1ebc07c86970c66394411282c712e613842a581130f4224ec2f08e5916da0cac028804b10f221f458e88eb104621646a98b070ce207cc3a8872d0ca2161c20780cd102a17aa72cc39d0fed394611282c711aa2344440886910b20cac1948253160e0ea401c4e4183f22c0c70f8ad713ce289c54d84371d8228b457a4e33860e19140fd8c669263047443b832a92031d3c3da8ab512e62a0449880ef1c821a5c36586bf0d6a1b3454d843915da2bd44f38633068e0d3419e8a61133e289c02a87ad044a390c56484090aae38b43d088af11e623fc2258657183e19c424581f503e61b743818901102a0bd40668cee9c5b08943d680551c6638b2721c4e91686384c0cd8e9500160412720c7b50f9538e644088f292631ed45dd893094ff1d0c3b349318f6a2a6c53f8b550a7e2b243cc84df0f961afc35a86cd15da2bd44f389311a7f0d344cf4931881218cc34b8ab51502044c02a855713860d1c19e8a61144e24c47168d3f1c4d38b611287ad00aa22044348bf906562fd412982f303ea0b141608c2c9c4f1e8446588f30a062c5c32b4931844a1eb43198ab512e62a041ce83ab1c662c0c47f893094ff1ed453f84389b671c6c3848aa0991f09b438487390de532160fc87ca961f020c5874587991e161a1fbc3f71909052e068814a8b3f248c2cf4b5789d22d5a37bc045008e1a3a326c64d0ded2c3e0238b0e8b0f12c42c34c858f0e32120a5c79f0295310e3cf8db2807300e46214e1587e63aca6bbc5511aed383e3d08e58902f00f440b4df987ee37e2584c7ad1611376e01d8dda8cef1eb433b45eb896217aa6dac7a11b6916ce1c985b29c0f1eac70349478aa2251a6dbc7951d7522661f988988d271ee43494d9f801a3852103c00d040d362e3568db690cf0e0c4334939936624e24a7c71b129d29e649e8a789afb152471c4d7b8d9639022cfc0470b3d216e386885a983f1a6c60f4c778f7631da617c63d185d35763d98e269a531ad45da4cfb8602367a64dc03f193533ae63d8cea99af1f0c75b4cc98d6e3942658c0e91b1531ee3878d5c98531ed467d4c2593ee335a611cab3199128be17e8a2e947b011c7074923808e248a21dc047087510e6023843890b70804658438d9576003c75f41f98f6207e442d424d871a37120fcc1f91a521ec43da8ad91c5a03e46118acb0f662bdc3d18a3d044a3b0454e824d0eee1e841948aef10fa1b144118d5318f62bf2126c7b11a521ecc57b87b515b238b451e8ec1153a08940fc8c231596152c07c8ab912ee2a143d18c2901a6093443e88231aa62bf43658c249aa71a84163824e984b28f471687b10f662bdc4bc89231a521ed456c80f918462b2c2a581f9044a3b0454e87a3150a25dc55c8c2901a60934612805110fe22b449d887d10b2208c43c88eb047604347208ae50bce178c63d8aef0c661a745fb86570ca619c4160840f0dba35f263dc7b10f1e35ea612c87f108e21f4411823b021a047412881b50d2e1a8463d424d86520cac6ec83a7075220b462182c503620474612824c98531ec43d18d2918462b2c71687b515b203e40fc87b315ee28f4112854b157225dc542878f18520ca419583a70752354c42288231886094434b86a10d3a2bf45778d7b966e2822621c0511885354e08d8d531887012c7214c298f6234a43d98af70f6a2b647168a3d1d822a746118acb0a9603e443c887f163a211c4568c830232306c49d859903422b942f085770c5128f63d88c28946330fc40ec881106507e63d88c290f8a1ec43c7881d15de07e45818ba9141107e63d881f9138a310c6948e2d18462b2c3da8ad90a9603e4270879f0296216e1a38a6283f3310c3d88d290f662bdc3da8ad91c5a3b0454e881d15de1e3c0f887c50cce107420b84030cca08946118acb0a9603e42708977150a1e8c3c98a310632036c4708d7b03ae2c0c3cf8dbd0a06012c46088cb03f22c9c413885b147a20426bdc70b1a6a16fc75f4a31872e0dfc5818a470f3e0bc45188502988707c43d88e2d18462b2c3c980c901a2310c18c4c7b95fa3904572481d8f6207c47168c2315961e4c504881d019203446bd8318903b1f1c3d88a0903ea07cc3d98af70d3a18cc6118acb0f4234a43da8ad91c5a3b0454e823b0f8a07c42a580f909c225e44918ab912ee2a141a38a6318f63b344e281ad02960464581881d072a1f8c38c8afc9d9b1e4c0738393063131ee3d0864b021a2e0c024805d1b7a02a463d414b8b5e052a716c7b11d8519d631987a109c210b42a484090cea38b42814c439886)) (q (ReplayFast.packedGroup 6 0x36ca5cdc633085a2e6c60f49af95760d1c4d74abb957607e473d49af900229424a7c1ad1651214e17a80f106511f5e1ad83c7910a21e2195c5d30b7e006216cc56d19090b3e2bb8563086d0a2e35d8cb882230e0c13482d9022226bc0fd822b1e0232ec4d781fb05160b3c77c849b0e3600341c18013178209a416c8ef110a610a437a830704563c047818645022207fc14881ef1e16314415f821b014e0d34064832b14a6283452e89850d4e3c1c52686bb19aa3c1423387d714aa295c21584e1189232d4283432b83fe0a2c62880c9060e0e0c1a6826905b20a440fd864504563c044d782cf1df21c6c78580a703de086c15f849b001a004c5e08ef110a610a437a81111e122b144cd832b1dc63c1c54b432b8fb23c1478642cf9e020e0c009800d178209a416c8ef1129e2962145c1fb1e063c041158645135e0b641348383060e0a2c3a781ff05220a6478584a501560cac0be428b870609a416c89af03fe0a6438d8af883f70e0c009826905b226bc0fd83c7059e0a2a62fc79f0f3a2b025f8cef715fa200452e42cf99561c6c14b428b870609a40fd85f502223c0419e8ef715f107ee1c1801304d20b6477f89af02220e0c009826905b20a2c5f88c5f171636b40fd82cf053204e477e4dad87060b641348111135e0a2c65dccbb0e3638ca65dc9cd18d3202c4f14c5f84d231a414b82910e3607947794bf1870620d2145c38305162fc441a428b870609a416c828a97e326bc1c1801304d20b645c58bf103fe0a6425280df02f92fc60098bf1135e04441c1826905b238cc5c5823b094a1c6c24d8a5d15e2288c69c899b1dca2be462f8adf197636b45698ee79d822a5a62fc7d91cdd2fc611d89af02220e0c009826905b20c1c3a781ff05220a6469c84a5093631441b2836b02c2037c77283551016261452d8a0d1d4e32ec6d68a551d8229324e8c2ad046d26be1c1826905b238cc16c82690706004c0ff829113a20c1c1348013001a2f0400c864703fe07bc1c1883505b20a445c58e67135e04e41678f0f1e22214c088832f1dce08dc52f81ff060e00546288c5f17e213d465d880914ad3c467878013001a2f0400c870907060b641348eff14b93c3e009800d178200643848f0915f2004c0068bc100321c24784838305b209a4009800d178200644d78139059e044441a864710a60c1c00a81ff067a0a440f78e6718a23b9c11b8b8b17e21ee43ec8af90f3613d465d8f0d9cde2b7a779c1ff04d20c1c0f78e67046e17d4779432b81be0d52191c32b0efe0c8a785c29103de0ab41764f0990160442783c0550aae10241298861163a23ac707494f82220e0c009800d178209a416c8ef1002a07fc14c894f10162ba2782c5770d7611b2781c30704d2191411881ff03dd3c0616c826900260e0c77fc9d105153bde40587fd14c5044616c8269002600345e0838302223bdc7194111870609a416c8111051707fc1484111801a004c5e0826910a63be47778aff13a20a2c0884efd894a05e2088ca611592314406f8111133d3bee3c4877b06493be61c1826905b238ca66ac56719a93bde7778db29c6707fc14c4853860e3bb216cc38310a620d2115c22b1c650b3e0098c6905b20b3a77acaeb15f21bec57f4ef393c61ff44f44ef184020a64775c70d1dd5214e1348013001a2f041c1830700de019c00c8b8d178e191c4d7819510a60f6473382bd051e1bca777c7230e1e0062776c1ff1cb53bae39080189dcb0abc7724ee99dd23bac57386a115d13bae34e86a715e13ba64ef89e30d322782773c26907060c1c0098e6705223b964e883d89dc73b8c35386ab15253b8e57486a9152d3b8637d865a8ad315a42be843692131f8c25287e4804312cc416807d1026242401082c70e6d29ee1d88a7a9dbf002400988b68bbf11ec2ef4b6388f62d8a76ec3990e3e1f9a5e0c383027e29945e04d8181a63602674c0cd19d13b5e1de83649da3172c3f24ecf892e1482766c42313113afe3b5849b0ecd3aee013805e9d6f0ad41484eb3827e05e2728c5a509fd390610183189aaf0bfc6ab41b3836638fe028811c877301f44844271877209c41b24d8b80aa284a67bc7050cc92e7e09f836697331bac1b24b5b868e289255bc7e31caa16fc3838d1295431c1c3f140ff89e203fa41ec831107a03f21dfc7b90d1e1a2c32283bf1cae08ca3a8c7130e0a2a82088ce6f15c62bec088880516050cb643b832683ab1ec439f8c751b1618f40068e3f0d19044667b87b1021a25d40888a9b065a36fc0ea85f70ac6240434b89e715f60cf402a82c7144e39643a88e47117f1a043f9475195ea10e43d682250a7603bc5b641118f6215dc08887ca865b281c27b833d065a290c56b8a2701f21ebc21b8a9b0a9613843f58ab515020d2c4f38e4100aa3b0457d8af5058e1aac5cc8aed0f4210246de80c9019a03440698c51138607c41088b5b10ce06940d8839d102e2db22c3c1ff0422247a088c1111a850cb651382f1069a267c1cf84c315ae289c07c87af159210dc54d87eb156a2a0411d80551c823b0457d8c3f15ea0b1c355887d164e2e645b6882315da087445c84090aae015441f885f114a094c2258221098230b408d811d019a069440b41118d2e1ec421e85770d96368435d86d115f62bb457a89e7058e18cc1128111065a217c44788c11aa622e40f881f3140e) (q (ReplayFast.packedGroup 6 0x379c7054773940a0e4c4e0420984122e5a32dc17302ee01bc141895b0ba9195632a87730cb53fde1b28ff706d53fee5c38a229ff3281c1b989ec8e07122c3814e2f883a19aa222c6a5081238bc2224ff7832a05227fac43718e93fce184813d1db6005a55bcab70fc90f6615a83d89fe3089465e4fef844a29ea5d9c1ff17653f4e1b98a43140a314408882111235240e0fa8fd28e07240c3814fed83e22fda7f5c22518793fa6358863d1751198e20186310cc53f9e19d8a249fcb00c42134fe38812296263ac7b30d5e31d27f0c3091f3d0f660c783d89fbf1a8c54c4fcf869a3f3c5704eb985e21f5453d8eb9105d0786348868b03c237027eec2fd0f353f3e1a68fce9fb71c3c00b800f116d3f6638789ea98eb18f46e18691001a078463a4fd78e3e0e127eac211063103ee192832701f6205a7e9c4110cad3f4604083d89f9f201c52f4faf9f5e0c627ddcfbb158d3f3610b820312353e7e2788f9e9f973a5401b851c9ebb229c2234c158f4230521c3c3870fca1f8c5cc8f5c9f8f1b3c7e340e381c6246a7e4c63f0de53f1e26a846a97fb16ec5fe4fc584b607ba7e1c59509e93f061be8a069f7f106436084629f630c0c7d84fbd8c662baa05ac4e7016a14a23c6c8590f1925561ff89549a131e8468448ef8c66102447786569f771e845754fb9900a2b7a684c4091a113ed6655829a9edf1c1c7b74fb19f6a3ec27dbc7110d8219927dac33503ce0d927d9ceff032a05ca7d8c33506ca0acc11a4faf8406085c48b486b90d60982681c4af1a053eb600489149f5700ec01f8c6f12b93ea60f988149f4f10244758b1d09f2304a7d2c0d701c2246a7d1c1fd0416246a7bac6451ee93e8606e80eb1a913e7e09e80c69f3b00d43334f9b871e2dda7ccc06902f93e0600780191f013e5e38686689f2b17f43fd4f938846085610a86688f4f2bf43d38ad29f232b943d38acc9f1f281438d8f8d8e12308a7c5c7130e0a308a7c4c5fd0fe53e1e7ae89c09f0b06741e94ba784122e9a7c1c7210e1a308a7c0c01712393dfe4c087af13253df635f8c849ef7003c00b801911cd0e161c287e29cc7003c7314f7993fa1c3c7a040af8eca02bc3b34f778b82308a7bac2310d213dce39585e10ff1316e62d87a50f5228827b8ca630f5228327b7c5bf0719316662c87a90f4e286a7b6c6bd0da210e2781c7e512121f8c4e28f0314113d162b08f449ed739d46114f6990162be27b3c74518453d963a286430d293d8e3878c229ec30044004890e9ebf16fc2e98d129ebb16fc2e98c229eb71c4c6114f5995aa1eac5794f579c2614727aaca67083d3d4e28d844f0a3d3d461e4830306693d3e20f86669e9b05dc0bd818d013e074a7a5c5bb07193d26278879a9d9f3b3c3174f478ac218b27a2c435135d3d0e0078017003224527a0c017001e0064490441f8846107c2428f3f802e00641fd4f3d802e0064007890e9e7719043cd4f39883e1c843354f378fca24242dd8c229e6b1cfc63b4f338b8e16dc6114f3181de0472797c3030f35358e52e87071ac53cb62758c229e57010c023853e8c0331cc3fb87f50c023ca63a1808c961f2c3c0464f27802a0412792c1390c053c8e31e82090ccd3c864058ade9e3f2b743d68a1c9e3b07841194f138e7e1a3274fcaf50f5a289a721cae70f5a287a5fec5cd19cd22a67218f12897f12fc2ac8bfd115206bc74f4f1b952a15445684f19943e1ebc5674f179e2e274c34d89e09e2f1aa434e8a949e2b13ac6a34e438f5a390a789ca210f5e2b42788ca230f5e2b4a787cba10e7e0cbc3474f0d943a28844d78e438f56286a6d9c4e91c8614fa51dca3b0a710cae2748db28117022c1954111811604420fdc08b03f53bbe0458eee9dd7022c7754ef181163bc2731c08b1cc52f7e0458bde9c9b022c72642d581160b522d9c08b0b65003e045800e802f022c00b4a6f811629ba604c08b1811006604580189717022c5c54c73811631ca5e3c08b178d2ede0458bb69957022c65542d781160b5a58dc08b16352ec60458bb0971b022c5c6408d81160232585c08b16153c2650687ad14b53c1650687af14a93c0e2df8f018e1e0e3277fc17302fa163c0a64efd934e1ebc4db4ef9944e1ebc56b4ef38116323400b800f090a352265dccbb14092d661c38b589dcb146401a851a9cf716ec2e68c229bcb146428d8ba31bc9391e2aa8557152138ce66486b7086a2d0c63e858b1845323e3218c8e9b6715745824dad806230c42124cd58d4e194a65dc7e50b8e16dc7628c2299731afc6df4c219842195a55dcaff15c6158c56b4ab3900a2abe4808afa9557155c54c4aa598f61f8a545caf315aa2a645fd8aea9077106429042438486047207ec83b01f929462e885bb0b9a26d250bcad719162b2242ecaf30d9a2bc20fbc037084d001e003885d03ed275e0b28298931f10b4292408b81162aca25dc0e700da05ea25cc817065112de101821709da0ffa25ac2850631022e1a38a5115762014045447d83ce08ca045cab301160d344c7408b956611f455784b509761d9436686b50d96275c5558a8b01162a94760833d142d022e55987c90f8a043425b808b097214e429d84f1067a0412330c21318a1117628f851b0cc200dc22e8426978308941914a7b85e229ea23ec47d156527de0778542935f1eec723447d93ee2abc23e8c7b135e) (ReplayFast.packedGroup 6 0x1ec43fa4f518f7a3d422a0c7b90a813bb63dc8f648f831f047ba47518e221d422cfc2ff1dd90b3e167859e88fb128c7f242b3856611f26abc2fb1aad2e9e31e8ba69f6f1e1c2824fa98f822bca774cfe7133936960d680d1023134c6102901f18a133fe0888971173e0d943a9826504da246c5858c2300da40fa623d01114051fa61bb87e9137d3056698811c981f07ec51f492386e614d61bb85348fd30dcc5019011148114d65028a43203e198225acc3f1b4a35f21d5c66518e21c84386800e874b1c641c241238aae06b4068812318290ba62bb8cda85631ba432442898dea307a094c1a5205503b62a48c1480b30d2c02c8c4701da417c4e340ed80b220144f14059a026311c1d58059021a416c0768c0f0d8a1e3c5d48b2081db311c80983ab0aee336c02c810d20b63ba427b80ed012e0e943ea90130aee336c21e90670f422c841ca833d100a25ac5788a230c660bc41128bf910f221f4475882f1046216448184df09c20fdc67f8ad303e62aa421587b50a7e195c12886f50a72100c02487e90c2614d2076cbbf07021f943f189090b6e0bf4667870f002e003c7fb80ed096901666239013075615dc1ee8129181e1b143c789231f52134482d8dc50e223edc23587650eda016414482b105d104a680983ab0aee13dc7d4905b0b3e04a27bdc34d13313b261a6897e999f1c9c37582fd06d63fdc0058015017a3b221d5d013188e0eac595c7eb09ee2c6c5954c2586de3092595cb2b16ee2c82595c3951643201450143aba0c2311c7ed83ab16562c821d5d013188e043427b9063012e0eac1b8836f1da241a21d5c4f7021a418c04b8ffb07563dec66743ab8756352c768906d970e26927fdc74f20da0cf47fd506d872a41ae19e89eaa0c70e0417e8bbf170e1f943f189090b6e1c1c00b800f0032086407683189fb7418c8324eef86de1f943f189090b6e27cc7778fdaa0cb201454b5063a0c2418c8329067900a2ba2832d013188e1024833836f100a419404b83711da226fa834c36f150e417643287e520ba1f8a432c5c710c9419e2049013100a419404b83ab137e34ae1cb8ed087570eac0d680d11b5620fc4208843164e2c74475889314f634ac11e83e4a0cb155c1c08bbf0fca26fc2cc80d11a1636aa831c33d100a288a7ecc36f0fca1f8c48485b71fb2344a830c34d20c13dee1ca89fe999f1f8c3f289090e0e16dc7bd4b1b8d7e1c4465c833d16363fd46678664a0c3311c7d4897f20bf0e545c3505d8e1e26d62db89b4984b1f8c3f289090e1616dc61250539fea158c5b74fa9869a3ea25dfc5cb177d3ea6402899a9d733b0457a4c47a02640f44008daf09c2148c1a6899f156a2a044b989e709ee416c54d855700aa10dc19e8a2707563b0407c8af50f661ad47fa8aed0f421aa42048dbd01a2033406989c3183224c408e821b107e21044138691164e18c43cb8eb91c4e0dfc04b4c19834a06c440b8b6d0582311c7d48c18988f205c4168c4704a136be3048abb12022b5a094c4d10aee1b2c231846b025239cc63e8dae9ffb21e443f88eb108e195c7fe811a976327ac4a2839305fa04446d19053062e04fc2dc8177038a2ec282dc6cb0aee35ec49187ca9dbf27cc109901b19f63b7a7d6c9b713f6084c80d8db119f63eb26c7ca01137a2cdc1c98db10f2e363c619505984260e4c6035057928a269c80d89eaa0ab08446285053934e0dfc4f581111b46084418b891920823ad40378ff283f70bf44de81fb140135ae420811a983306946b54bf38d4e155c2048bf31832218280ac9c301b64052828c9bf20230bf41bf81112021413e1a6899a9ec30bf4807904d1ec207f2826c9c7201e3142754c2fd137627fc0888ea918a208447b088e6a0970d344c65049827a41040bb5047867a0d344c0504580aa094a808d01118a2084400d8f61802241120fdc1fb1ec2363c6288211121e411609e90411d6a05dc821c067176141062dc85c91fe5368e4d38cfb1b46314281fc5c902f93e8e3a98fa2a07b20044028afaa07739ac61190398b8e1f8281bc7e50b6e39ac3f15035940a40ce10881ff123540c635189e4a05f13842a4898e8ceb1a6c33a4fa39f462792105c9cb06fe268a0fed02f040a07f410588d2a05f271c10881ff11b140b61a589dca05706c44164bcd84062f32809c807202620045714f4d827a3d3475a80c700de13cc7f94f9f81de03e47cf8acc848721e44208243064540a61788a429a17342c420502782e216fc0458eef04d60a6280ad01513853f061c08fc0980f1c5435f866b180e0a6c812c0310849339667289c0a0472894810c33913c9407e5029017138120f601d883c9d1726ec4ff81111d153e9e3d08fa6a03b30cc3cb8b36a03704443308b3701ce036c200500781a6401a80cc4f1020614f280bc11119c94056073891ea027201c4fe8395100a2e1c56f4c4790be21845938d81188d34366378d0d0235404606d80e70035403e4d189c70222036c07388d89ff73fec4f54c479bb235b23b8c771188d3e9e3548fa6a01b201c4ca500b8e46339a2e9c5d30b7e339a804c04904b1401e025811ea00b1f944849003991a175a437c86f0595400631f86649ad31b143358665083a35a27ffc34d1f9e2c0225bc41917d212dc28e4ffd819207c46284d53844a354a701cc6f113e10c23c6c6330f19379e2758e0292b7))))) (q (q (q (ReplayFast.packedGroup 6 0x40be50290138696271a7fccff92025368e6d18111134d3aa65598ea915b540968288ade9fe703e43d78774913b3fcc570889d14493fce19e8ff2a0272acc4d1875303fb07f48264ff9869634c27dfca0913fa2f0c4fd4bbf9b0a195a4dac7e30fca24245df89b49c7735fc6c286571c76194275ac2fd0022036c75a90431fe13ed6004806d04223ed26aacff906de36c480e901506e635544d44fb98342302a251c4a32049349e6938df79bee19924e5c93f1346272c80d89c69e2b16dc6b24417882e420a6bfc59d1afd26d638389b49dd30044004891c9c6728e41bf89b69c5f0c941938229044e30b26f4c12f02b1375638c8a0499eb0b1c8104c9d8a8a158419680f915a92006400903e98b720048234c59840a0d525d2ce3315e52d6606e8fcc86572d642b584d10d823efc5e7832b0e0a3dda5acc56b0f2a18fc7bb8b0486570cac582843b09da3f345f446c988321b2410686671baa1e3c4034b21979a3f34717891a878b2704502839305f625c444e901f078a41fc18c489d93820bec64e480186962002403c6411f412006590889d1002201c62c8b8713f92d5e3838cea815315c436280a8913b20045908059113a043482d8b53067a2d62049c09302bd02a620c846908c602a402e8029004e3752400cb5710012d763ca86451d052d6683a908896432d645908ee896b32c84400c80120e1016e268805b17492c8602c8b57113a04341ca8b2b16412d5e44e810d00b240f4595c34b20b52ace1bf837d13491f0e3e18354900b33d4502405980b240bc55946bd8f661af43e54059869601623d3c6eb06d501663d387b5100a2acc02c855f16be31645ab8b1b8b860c543f24059900a2acc3f58b1b0e22371419e83950626341462d805913f12c6e55987a7100a316465c8b2b211120168098ab30f4e2c6c2b187eb201a20147dc4b1b98b21e9c5598563067a41d4844880589d22d5c6f485c30a320c545ae47a7956622743d38b591486201458d8dc51dd30e5440389fc96373164402c7eb100a3ba458d4805867a34ac832880521192d661c08dc518b22d4c59587e512121f8c2db870b12ad1e9e559889d16b2290c3d38f15100a2a5c84788071521423e2e18cf513e53c5678a908f100e417c4fe508f98b23c563d38609067a170c6958805211a412467a8f1513f627ac7608a0099eb0e5467a508d93c62b4c51189bf00aa154407c81ad18aa2f4a845c9b7134e3b044de4f91964e2f4a3d3c7eb0f4e201c7c88059157d1e9e3f588050f4e40347dcc05920be27e23d3c7a700b22b1262cc8071f712d6662c838116b21d3c3f187e50e0e16ec6754b59870231645ac89090fc61f942dd8ccf100a31ea62cc7eb067a316402c908b100e2afa845c10d20c642264028ac49e2b27744f1856d0b862c4c6f287170e0e3c52843c543210b2d442cb50838e2619aa59fc2fd167d420607580dd12352ace5599046993b41ec64e8a04a0ff2c2c7de507b940a270480f907a967f0dfc59f507d904222ec263507b87062e7c6118c510b9201bc75a9032a0f303ac06e8920a0ef2a445668a1d1d822b7234fc69f13c21aac54a469f8d3e1a844e94b558f6a2d5271ec0f9164e233471e4cb1822232c43305075900a01643d48a22a0e713b474a506f907e04626a1c71b0ed92ace6a1906f0abe2aca837c8010986200444e8d43067a289c8379071900e2b8a837ca9b15ae3b0457a9049207938f671e8c3e9d073b94741506989da07f2833c34b13c541262b68a829f9f157c3da8db29a8741247e787a91a861ea419e9061901a2872824d03d0fd63f3c806c33d18b631642b18a829f9f01644008ac88f4f1fac40287a699ef18fc67b4f778b6a3dda071c47d084e128414a40d981b2038a01bc03707f51f063e0891a9dd3170c6b2486b858a21aa44ec7eb07ba3ba444e8ac7133a03947e78fff100a2be4806904790022bfa806cde71cd62c4a40ec633103a2fe244ec34d132240341a68801133e170c44e87e49fb73d342e785bd1fb53f3e2b78fcea08303ac06e891c9f531edc7d44ee9a0821ea477490410f52411a820c059207f200457f902fa026201457c8d3b206d3ef67f89032907b1bfc32841838d2e1b047de866e816f060c05b883ca0571bc40f686489a6334c45025027840a3142196c32d1b4940662b08438a02338d40944e0f84c607ba5f9c54b18de047402a80511a05193606886a70aae10246d58bf3108207cc0fa8b1d11d6140c70784e30c993f0e0628fc29f3b003c00c8d4898e30c647ce8c709ff70d2c4e44ff3976228727f5c33d13393f5e1348ff6974f1acc5d341d583aa2dba5d8cbb1134d23be34d88ee9c6715747194b9b8f562e6a614c7ad1fd5075661481d481f71ebc07d4e2d8d5238b267fc38319fd28c63d78a309e0f1aa47834f9f86123e7a222c7a1088923be3d088ee9e1b3c3462d4e338f7e38ca612cfd718491c0e25687029b0b0fe46c246018f7a18025cdc69b17353fc61c1904887330e6481349038f42240a7f5c69d1fe13f9e3d78fea9d9f1704767494f86e2253a559c801156519d63d586749dc31e747704fe5870641027e3c7ab205d340e01f8d0280b7016c7e34c3d8f5630f25d9c37d17653f6e1c18ff29e5f1ef47974f238d663c8a25dc39309753b762df8edc9b6f010c6db4f958f8640627c4c7bb1f293dd63dd8f889ecb) (ReplayFast.packedGroup 6 0x1e8450f8dc50d7e35943888313194a19ac5d18d12891b03440da854b09c20e746838cd311962314216882710aa2394679890102be1844097848d098a3a2445d8a430742208255bc397156d32f62a5810d165639d45098d1300aa2d9c7e348678e561cfc65e8af48b0f01a40458aff067a20040fc8069144e01a41cf8a4505fa03e42a58523073a13dc3fb85e1127623544138da513860dfc841852f9faa219a045c08b073e161c2978a1a94830e5c6a245878b0e022c1ce839f1481351672a87e50fea329439d8d43802e3e72520cbc31482350c19e880f15c1350e3dd8a251eca1fdc2fe8d1593d60e5448487e30dce344a520c7bb14820cf457c87f70bfa39ac681cd3b0fc529063dd8a23144a3d943fb873b0bfa344c68a89088b0f01a4045839f1a89022e0458a428a5f0cf456a408b85fa01a41ce808b15ae0e041b28ad51eca24243f286ef191a3d0a045c08b05fa0e743dd852f0702161a297c52f0e9e01a451cce6f15c514be034839d0a5e0bf456b838112121f8c3f283650dd6340a297c39d1785022e1ce80691a86022c3de852f15f62b4c520838105fa161a480c5a702b1161e1b287f70fea24243f285fd0dde3e8a297c069073a28e4521833d06061ef41ce84f71e823ca2045c39d00d2350c27b852f15f62b4c520838105fa1eec1b28af91eca242472c87e50dde3bcc2fe808a8a5f0e740348d4309ee28e43dd8de3012e3e643fb87f50bfa1cec17e88f5019203447df82fd0f761fd439d87430fee24044e1852f06fe1d4c3cd8365063207b42c3827691eb1eec3fa873b0e7e1cac3fb85fd05fa371c1a581b511ea3efe1c089090fca3e8e00c8ef291eb28d44808a9b1d3e2bd44f3852f1cd20894351879b107e18c447a4f4187021fdc3fa87e512123d0251ccad714720e0417e87e512121f8c64687071e85378e1ce80691a86378c5214f998f76289c1c087f70fea1f9448485fd0e763d7c2eb4de380d20e7427b82fd1bc62bfc1c087e5070e400a6f1cde315fd3d062fe873b1de6022e04585d69e5301a457f4de3870224226e3c7bb15c60e043fb87f5121217f439d8f409a872f0c56b8ad314720e0448487e30fca1c1c681c5b71e85133e26782e11a8510fe2f085fb1c1a023421f808f1a05318635a8c60888719e43388443085d336653e896f1562308c2438b64972b2d046414b67885a2344684883910b2287c38988518d7e371a30cc563135d185e7c18a0487c32c2c2e48b3080d71fdc3fa85fb1e5101a6035880114860e7c83a806b14860e7c1d183a1073a2004406880b00d207e419e87f70bc21fd40868a15143a25144a19051144639d42fd854b06962cac39f87430e7627245098a21011a344c02a86a3085a3f1c047848711a241f441c844880d313dc5128ae115f20bec3de8bc31cea41fc3fb87f509c2152c2fd873f0e861cec6118069066a0ce411a8175802a07ac30c406992e2023408680ef1cee346c0a589c116161724034817484e72be43fb87f51cea17ec4b887430e762c2c0468c2302cf17240348cd880d720343cf839d100213dc1ee810d00d62b945f88b0116562a741a5855713d2059c4e280d10b5e36ac4208b1d190613fc56c8409208d059e0fc897905fa0dfc5cf875306ce0d940b388e11faa28220b3c13904de09cc0f68019011a2c2c3cd85c91662378c2978fc280d70f841ef880b101a0bf43cf839d100213dc0b3806b06fa05240fc87f70fea185c00a8c6b06da04bc19e8b6701a216bc0ac8851108623146418b9515be2b341a58a3513ba302c5484b95821a2f0c569903f1656302c5474b6783f21fd40869065137226fc11d8bc320b61cfc3b0d08b1361185e0fc82fd03c60db463581ed0f36164427a85231f7d078e2c98b66829327045708af903c641fc09784e10a960db40a580ef01f228947a88dd10b5901ae17e810d06ce0d9409781e303f21fdc3fa8593032e0adc3778149002a09dc0058011017a0314537834b011a30cc18c879b00d609f4592867b0e7e1f2c56f857700be185a0f1c79f13822b8406885af20fe05645ca8c8282cf0bf41ce880107ba053c1bf8b9f0ea60d9c1b2813902ce20d4136889d20f607e484487f71faa245430190911231059e17e837f06ca04340b3876103f21fd418c81e318d51d8617e837f06ce04e41b28b9f029e2b844b8876118d63e8c3fa823b0f7a0d523b0c26f04e60064585808d0b923e620b3c2fd06fe0d9c09c83650ea62e7c27b810d0192039c0b3816502c23fcc0fc87f70fea420c15b86ef18d62f0c7a0801303da0d2c56f808d0f36133c51a852f00be1d843e54ff3821a2b8448d897115f22f0c83f81e704de02345988e7709c2152c2f08f511fe628927eac0e71fa9424e4048af8a1230bf41ce836504da20d427b83670a463f0c3d780f90a9613844008ff920f607e43cd8e590fea178449d877511aa03244138c3306320474324821100aa19ec2008b8112a5423e07382170631423676088b6913b0c6c44e5089906a0bf43dd8bc31372258c6b987531faa352283dc2fd20f62b82841cb9f0ea61fd41b284f518d607b43cd507f97862b52828cbc31435411e65c8aee9f470bf4832836518d641448238fa2a0eb28a4838c33d16013e8e7d189c0a0cb0d5c105837f06962702828c31919ca411e0fc87f4a08729f41a589cea07f2b5481ec34b13b5)) (q (ReplayFast.packedGroup 6 0x29c4553896115220bc402a86e51e3e2b74112810f17f20b1416083e310f221f443f8931110a208c423835b17ea401c0ed8c2c836328d4723823b100207e403482fd06fe1b944068a1d14e22a9c4b0896315223c7c56e8055044a043c1f189fd126204447ea8d491ae63e7a087c6a3044a01543cf806904a62db442f886110c603c45938b2d163a224c5fc8b0907ca1e2c17981b1021e1404281848f0b3a102c616873316291b9654186b50e7e3a6c349453793fa258c80d42898252059c14485370beb202c569453782ce04a411d880103f201a427b810d0b5a36fc2fb8619148610ac1f0880b14462ba417884b5117e2bc225acbf91bd634021fcccdf088d0f866d0905308710a2611d806909ee04341678b2b0c3228b45478a1b15a2015435183e10fa60bc46158bf9057e21e443e89fb110a23ac411839306b62fd412d81f1180e0a4c1448ace87c3025c71989fb04eb0bf44af81111faa245406d8ff10ea60f2c585420b948606163e98184825304a40b3834b134504a60b3833d02ce04a413a41858a96138429180f905e20c9c3278a3110f221fc25883f9110a2c74456835b06ba3eac0c24129825217d20d2c1f1128d04a63cf8069021a0d2c7fd880d13ba0b3c5958129145a274c10589e105e212d2094cffb01f20d2c034810d059e2cac51689d313c235f446a88cf112a209c4408b1d11d630fc19182ef05ea0bc41798229012e3fe41a5810d1656274c49f89d5127a410c2a584e1100207e403483cb178e2c2c04784d707c21fc429b81a5025229e471a89488a6f0f9408c82bf01921dac3b483190d7e1bd40f8853713bd09ce1a5903f04e6277213ac16704ea17d6405906684eb40f4086880d04e916b65e18dbf0ac617dc30c83cd07961fcc0238681161d09d68168273859e18620b3c77302cd0866382863f0f361bcc27a801504e9077638986c10ec9059e57f81dd05f61ef427b810d12e22704810823b101a202c5708af90bea148c2d6827307a20f3c6398b0b0dca135c2f987f102ce308c10c8cab190d08664e088db0c7e1ba4323876919ca028418c8fb30016086246dc79b09ea002c00a80db04ea0c6437987050431235e6118709140909ce08684f70a4616b43de82728beb202c57c880d15c227044b887bd15aa17dc5e183cf0dca31ca2d6d02104760bec3de85f5079233fc1b38e771f860cd47d88f2f0c8616b2372c9710b132c2c1f0cb310b7235120eecaff07c2152c270806910021e7c4068ab114fa25bc5128d1714861f4c178864f187e28c443c8885163a0d741ad81858b12061437281dd0bde236c71a88d69a2f203457089c112e2345c4068ae11382281467fc2fd202e33fa68bc3cb1a2d0f8657f880d15c20f841ab907f07ba202c4b889c115aa2be42fb8c770e760af41e98b0b032a350c61184ef1d310f861f08a429ac312943154d158aaa2b821f0c3e11a2935163f9873b1202350e2e48d6087c30f2c1e68aff12e2270456a8bc7101a202c5708af90bee0f8463b4d179616270417e8a05203e3ef418c43e196162cc42dc83e10e76398a68ac9c105fa1d4c50288351faa246a679cad51786334e57f89b5901a2b8205bc1ad01a20562048c36f06e23c0a045c0d1104e024408f406980d2022c4009070812303440d6882710aa36940ac815f012202da034c801011628a41cf8a4700d22c0c1ce84f719e60bf47448381136a04fc4848cd30fc533ce400808b14520e7c523806916060e7417e83810fca24243f185b719a72e641c64cbd8b8e1c8c3f0471d97461c745d74cbb8aaa2b545e18ae099431b446704c5986de32ec570458795c240dc57c452f98b20c620c3c2fd06ca1d4c1b38b9f030e13d409c879b0c0607b474643df8c921e6a045c3df0115061e17e852e8117022c0c3858683d71ef43fb81eb06692ade3fa87e5194a290648487e30dce24024dac381200926b637782b70e9108d64f58599072a1f920c3c187046a0e7419e87bd0fea203c4d68ae093670cf43de87f5135b39d4410cd3b091b24243f186e7184508d61ce82350f261ec4512839f14860e041b289090fca1f8c64686eb184508d6410854b09c20e743fb87f50bc226b4521839f046a269c0d680d11b4a1dd4420876f163a341c2468a1c935b0bf4744838106ca164c48486ef120312146a14821830e03e4410880f143923961ca8b76904303e44008a25073a3d940fc848d9cea34521c3cdab142508d61cb8d350fc61b9c7af41878a460e7427b8187046a03bc1c3833d15f10e1e17d880119421ef42a584e10a462e8419e8a410fee3d644e085e111c908d617d87bd067a0cd457c833917421fdc0f5c2bb046a00540f5879b0b2213d20c3c39d09ee061c24687930f62289457c839f14860e041c39037200912361ce8523104212344808d17135a2b7c4df87f701a2178468749ad8a9613841ce8ba10fee17845ed877511aa03444138881134e27044d989ad137a04741d383a90696268c1128039065124061ce84f7072e2404511839f1a6a1f8c52185bf18f60bf48414901872e1f943fa87e30b7e1cec675448d873a148c410854b09c21fdc69585e1091a23960d680d10ee920864548ba11e2112364d389bf073e290c1c089b4830f2004291839d0076061c07c8a15144a3fec51181f91eca2e843fb873b144222a42f08cbd143a3a1c55b89a7091a) (ReplayFast.packedGroup 6 0x2f0c3dd85f70fe60f741b086cd0b6e123469d8a4486c30d841c0848c948b202c57f46cd8d9a1f82125cbc30bee1eec3f982bd1b0e3cd438b89490e5a0f4c12581990872150c3cc84ef1201252638b87bb0bee361c5e18523079a398c1b0c5b709de165c1b087e48e2f1c5c81c465f964e2cb45844587a03214f2061c609021e01a40868a2515f2030c2c3865f15aa0e042a580f90f5e290c178832c8cbf1eec2fb8f351b0e40ec2db8cad08721bda236c3e5180236aa061c10d07ba030c1aa4443844a1eb43c5878717f204de6f5867881872bfc57c8a250c12043c034880107ba030c521818515aa04dc2ab8a9909a2092c3678bd70e5a33ca214c4cb0e7e1ae475f87f90eca2e2c6b0413795aa289452182f10b5e1e7c57c8a7d156203440d6806907ba41fc63b8f350e862bcc4a483d30f5a14040c788c11196092c5938827153204dc08f40c395f225c4512810f09ee043422185450aae152c54c8ad520fe13441258f45195a1b3c2fb83cd178e2e2c0528c5d0eda11b42c68b7b056204140618d6e8563197c214800d0561110e2218ad5134b138407c814a888708ec2d7879f15f229f4558897112de03440d680690a462f0c63b8f35178e1cac579808f0f5a25240a5850101ea23044658b27165a2254413885507ca047c0af886f003e08a47178efb0886376444f494995e61eb42fb87bb00d2137c3c58947065a10e40778c9d16f5251e03484df0f16150c46dc0ef06592146008800900262c7c24247738e76361c74b87f48d9b1eec5e185f70d9a063c3f982bd07a51b363dd8bc30bee35c458c87f30c561d6c36647618bc2193a37bc4ef0bfa421a366c49b09b9043e36686f71372203c0878d4b20da26fa37bc6cd0ded1cce3d78e3c8e5b063c1e946f7821e1bdc1cb8d350fc624242df872d101e3de2396cc7b14051bde1cb874f0fca1f8c2df8b568d9b043c2ffcd2b0bc7352c82e89a488170d2c4d182cf021a186420541df8c7219c437181de83d71ef418181ea898717fc3fb41eb8fee31fc0f542f58d6a3c3a125c4d10bee3d1a124c7bd12e231cc035424395061ad439f8e9b0d1d08b61678a2d0d9a1cfc37b8ba11aba2c341168bc702cf39241e9413780a60134717410f82ce0cf408789c302ce1ccc57181371cdd00861638069100208943508bf917822c240b582f505e603d4396873100a2008209bc4c3021e059c4e1873315c615540da8a2715022ad44b980690ec229141788763146a1b2c56b8ef901f22ca43278c3f058a0b0412185e30bce21fc503882d110a23ac42388ad0726047460d8bf30492092c06480cd1c6a407409b863b15da103c7574763948a08ec5718555036a20040fc84f7021a1d8c54d8055144e0bc45408ab512e601a427b8af51d3e08943518bf9126230ac503887d10fe03d407882bf058a0b0482c8823108e20b45768bf5200e07cc409476182ce130c11d810f13861ccc5718555036a289c4ba880103f201a427b837f0ec228d43658ad71df2061c1e58bc709aa1dcc5168bdf08560afc71e888f07c91dce56b80f909c215540da806915ea10ec1128bc1126221e443e887f164e012458e8859115a223c233893b07ca100c2f0860b04961fcc27e872b16911d86400810f02ce130c11d89c30e662b8c2aa81b503f201a427b810d15361d843b1ca830dca15fa3b0c05513860dfc17e8a2715ea3a7c760822515ae24c40778a0702223f5480a8fe1123d05ae0b583e48987043c26181668e67289c5408ab512e620040fc80690696279c0948afb058e162452282f10b3a2b5c77c854b01f22ca43278c3f0342178443c887d10fe2c7441188470dd22a6c5c085771b42336c6ca869715da2bd42cc87a11856045464146e9858e01a402a86ab16da076408d8221202116764f38a2709ee04346df85f70c3210ac1f08aed096a22fc57a458985fa0dfc50381111faa247c105c13d1fca3ad20d8ca2701f2152c27089e7058e2a0455a897300d213dc54d8ec100aa1aac57a905315da1e842048dbd019203340698319183207c45b9412993ce289c0868daf059e2cac5168eb91535043e0b3833d0252059c0878523041620344dc81b1081708ec08682cf165628b43b0420b821e04a40b3820b03b64184291823b100207e403484f7021a20340c28963012e0dfc2058a830d6a1cfc5168e490afe114c3f987f50ed6180c5e38b8b0142162c759440b81f2148c40081f900d241dc56e86cb178221f443f8859115a24ec2f087f30e5630a429b8ada8417043c09481670416102c247c80b1445102e105880100d218240c2840b012d06163d7879f0309102e4058c468417152c291823b100207e427b83dd021a0b3c5958a2d1152082c4a28a131442015421686a30512102c50989450fe61fdc395873b0e862c64585808d1a86065468985b90b2e18ac3ca84bd0ebe1d8c3ad84491a4e22947008a1e88170bf4205428984760b3c5168a21085a148c45485e10be638344688b671a1220e442c8d13143e1c14428420b8c121e7c0348801041603e403482fd0512254c54a8bc110fe22b449d85e108171fcc3fb87430b122f1a144c37f1d8207ea087c167021a043c4db828907c720344dc42898c320b3c0d8c80b137d043e0948167051206c408781db901a3c820d8c80d1599043e11d880103f201a451a8e470362290c3e9880d143a))) (q (q (ReplayFast.packedGroup 6 0xd2c0a4815f02262bec5c082c708da2a6a0afc069021e034400f80fd0696052440081f909ee04342d7880b14462694569861902960f845788ae905d22a5c6d584091a15052e51186190b5a10ac1f08a4315d20bc425a414993c6202c4f340fd8c1220040fc80d107ba043411682cf1c3e0d2c30c81290f3e16bc07e814909c2320c0a588cb01f2209c1c3414981a201a450d8ad1151e36ac41f8841164e2c746208bf8820701a450d8ad1151e0bc46d5887717f103f60868ffb134a09ca061cd650e2219ac2cc8c10816f2d046d2401f803e2b84407801f19a62be46ea801f1a06334a045c80f15f1008e3c58d06803f030c0458a450f7a25c4011801f0a8a155c2a58cbb15322b54639843509a617dc5f286250fe6171c7b3401f804619b453e8ab112e225bc08780c3011629143de80d1035a053c03484f701fa2b5427081030b32171c2db8c230db61d142a087f3079e0f2452182fb19ea38141f284f5111e224444980b3110623344278b1d108602dc0af8d990a021dc427f811f026a007c3b7877706b6124c58a825d087d040e034810f035a030c0458a45004625c43a787bd0fca1f8408187f70fe631cc3a28219184633d41f2889310860bec1ca83390e4e279431e8dab0f362a6427986b109a63f343338625083a113c3e04103811629143f085f30432092207ec7bd0bee1fcc3a28f330f7a17dc3f9874517860f241e881eb01fa308a011c0c3011629143a787bd0046152c65d8ad5079e17dc08187f2804729f4558897112de043c061808b148a03440d6806902922b540c183c918e6290c04782570b32171c2db8c230db633d41f2888f1122220c4278b1d1b3202dc0af8c830ee213fc099813500461ddc2498b1506b609745b242578186060c1e7808b148a1d3c3de87e10432095c68e87f284af17cc124cc230e1e281210cc08b148a07ae65e8a048307030c04589b314890526061808b148a1d3c3de85f717861fcc1e781038e92120c41040fd89de165c0a3830519ae1a1c6b7408b95f2022c081810f029e030c07e8ad50e2e05244b887bd01a206b403484f71cd640ec12487e10e76020c04084d70b321da415f8cab07ca224417d8b1d04323eec64141038b6e201207ec71702921ef42fb8bc31b0e0f4481d85b7094d022e034810f035a2bfc2d780d10f3e2be40458ad51906232c44a83e5057e152c270897101861ef407e873f0fea0f246398a4309ae1f4c3b486f517a903f608781ad15fe16bc068879f15f2022c56a8c83119621540af854b104e047c00f8069112a0f9404a80b709c2052c07988c114fa2ac44b780c31eb22bcc07e814914861f4c09a8bd5092a040a0a4c7bd1ba20f247b540fd95e62be40458f59021e06b457f85af01a21e7c56a8c83119621540af854b104e047c00f8069112a0f9404a80b709c2052c07988c114fa2ac44b7848701fa290c3e98135020718e448982f700c503f657c808b1eb2043c57f85af01a21e7c56a8c8311822334270854b029603bc4b880c30f7a18240d6814f09ee0f241818f51029201ac0f58257099d022e06180fd0ef61de43bf87bd0bee361c4b8810f178631dc79a860101160f3c1e4872b011e135c2a285570c5a189454c8b8b014a027c0818c2309de0cc45bd41039f2a290c5798aff0b5e1e7c06881ad00d211e424384a5093e317423286970d9e1b0421589e515d6040c1f2888f1122220c596884f124e0d6c1ae86731b321f7436f813505463362081ca4315fe16bc53e896f01a206b40a7806907ba0d841cd9033052a096c13d835b03ae221c44488ed104a240c03140fd81861ef42fb8d8715fe25c408784f7178631dc79a860107921cac579808f09ae290c04585450aae18b43128a991716029404f80fd184613bc5bd83331ade040c3ac82b11bd9040e3b686c10c922c940f68295140903f63e985af0f3e03440d6806908f2127c62e84650d9e1b0421589e515d6060c47f88f7112a215449383e51b3202dc3ee82c1026a1be466c408b92e2030c30084d717860f2479a87bd0bee361c57f810f0206308c277808b0f16052c07785870a85022e57f8a430fa6023c29185af0f3e29f4558896f063606b403480fd07ca097c37a87dd124a24b4441808b053a0d6a12fc2bf0eda0cc412f40fd8fa616bc3cf80d1035a224407e884f124e1b360af84950fb9129e2778f350bee32b42cb843919ae051a081c0c317860f2452189710c02023c0878aff0b5e1e7c53e896f01a206b424381030f160bdc28088cb104e215408f815f003e018a081c48715fe030c5e183c914861f4c4b8860109ae023c1e78f350f7a17dc6c38523021e16bc3cf8a7d156225bc18d80d1035a053c03483dd0d9a129425380fd07ca0afc3b683610736040c26f84f114f21402081c2fb0f36097c0819033052a07b413d425f8a86115c21c40fd8fa616bc3cf80d100d2223c44888931106213c421835b1b32369458e850119d2138c07e825e86c30afc1b046cd95fe2f0c1e48a430fa625c430084d71e6a2bcc1e787bd0bee361c2d780d1029e01a41ee8cad16622a6421c8b8b013e335c36684ab06c2100c1cd84ff14f340cc4608c9105291b3637a871315d6102434d8c4286c32ccc50240c3821e030c522836101a201a45128ad50a9603e43d7832d1b4a1ddc17888411486123658e83811d0a320a1b0c0c3148a) (ReplayFast.packedGroup 6 0xd52091c01f021e04a4304801f06de0f74086837706e6290c09181eb079222720f5c10d16560b3c17e8bb1081608b430c81fb03d604447ea8275041642340fe41eb93f627cc76089c682470dcc521837707ba0f141aa40c3803e043c400812303d6030c3d1825f15d60cf472186e51e31097e3d1810f04be2bfc19e8ef90dca3a7a12fc7a306ee0dcc29a833d14861afc82b87af0f5a3eb43728d8e83d715142aa8d151efa2b6a061c01f024601a40f58aff15c62bb435f833d144e0a2451a8ad701f2097c06885a701850a5607c8c1b1a1e20fc3058b27119a09243bb8ccc85132bfc400833d144e3df435f8975003e0dbc27b810d0afe0a241b880d1148623d45038bc704262d12144c6bf04bf25d400f89c31aaa406c50341eb803e048c087836f100213dc1ee810d06ee0dcc52182fd03d62bac4ef8967137627fc0fc8fd5067a04444738e8b143e33ec7a6813d0ea6177c1b5865b178e0a1413e80ad0ed21db439f86cb15ce2c94549879b1d8213c456741eb803e0dcc52183770a6a1afc40681ea8493344464141eb8a6e26e2091c10f024604a657f833d0251048e304836f07ba0ddc1b98a431d5214d46d08cb90d7e0cf41168fad13962ec420581fb1d823b7a087c34b15fe0ddc1b98d311485007e400801f02462b940878c168247200400f810f1412048c58183950fc607663f288650e1e16dc1c64123803e0f745f8410f9002007c580833d1002007c0878ae5101a2c0c82f8a08821f200400f8a2903f22a1455c897700d213dc3048e1f201a0b3c54e834b0aae27a402a810f15b2138407c8ec115ee1ad48298aef0f42102435481231b7a271406680d31a5630645818931023a06145048a430436209c1c982fd0d2218c4713410f900207e470f8a9d00aa155c1678a8512f22ae44bb80690ac636fc65c8a830d2e2bbc57b84091c5a089445788f311fe28242258c1f185212f437a872b0ed20afc6558b6d0bf23822081c1d904a6088c6ed40b7811a2f1c740402185ea2a0c121873f0a660cbc3fc401f803e0cf401081031096007c08780b703b6097a05bc0210206212c05b8801003e07e408781ad00d213dc1ee810d15061cfc1a5857f145a10ac2298c89057e0f9444781eb101a09245d08e490fe60abc30183d30b163b1a124ca270e662b5a0f5ca1d0e662b32081c0b70042007c0878103051207ac6718249052a203c54b4295901e278c68f8ae90c7a1abc5d48a02820702dc010801f021e0a24671834b02050a2605b8801003e07e40b5c34b0dc902de0878021016e05ac42581db003e097e1258e6f04bb203c511809715a5092e4258a1d159a025c571416b816e0084400801f03f213dc1248e9d0bfa05ac4078a03072a2a92081ca9113ba040c56f424983b628e20b5c9fd072a1f8c4848f7882972e546e440c39b920cb442087771cf902de01080b7003e043c1a580c3003e417c010884b021e27ac82f809713f5030e0b580c302962872061c0d100d2030c4068ad713ce03e46e488771781030e4258ae3134a2b3205bc1eb003e28d421c8021021e02dc061905f13e627f44ff8d1f138d030e4008a351c8e07e4068814f09ee1afc6e28d650e220c4c061866b0cca232c5d18795104e175c6d285fd13ed02de0f58021003e28d4723810f02d6092405b824b101a37c44f3424b81a229c4553896115c6287456d89dd0b5e102471688cb09fd0926548880d153505ae56e80fd901a2bd205bc01f0d7e07ac51a84390042391c08780fd016e052e4068a26816f007c35f8021146a391c40081f9021e03440d680690f5a203405b89e70ea2212402a86a3044a20fc0b58b27165a0afc4838b0881fb034457189dd0b5e36ac42089fd163a30446dc40b780d217f427780b70a861ddc46d40b78bfa13bc4a385431a0e03bc05b40219002007c0fc810d01fa155c2a5802105d22a3c19e82348043007c19e801f100207e407e8545176a152c2ab810f035a0f74086824b049200840c1810f035a03f42a5810d003e20040fc8557049615145da8249004201a427b811310162bc40a589e284931b447b6824884970b3c70f82498c322a3a10cc841163a057e068879f1ce103f607e833d003d040e0d68069049503f608180fd003e20040fc810f09ee043410c834b05d2414c11a8257012e283c4a18a15142627245118249143d025e068806901f21ebc1968da502be1ddc420848d012d095e4ae8aa314da2b4c54789db159e09263d0864c846b17dc30c88bf1b7d0866081880101fa007c0fc810f01a206b403483dd021a060c45482191b420d2c01082491392288c50f82c70f420f944488b1d046a320a010c069143625745368ad315a2276c16383e5111e224c5938b2d10c6008210cc10d07ba007c40081f901fa040c0c188a9021e06b403481eb0432092450989c91446092e163846c8493138440081f901a206b407c815f0eea025c2f083810fe61fdc5f687e28433286c5698a8f15a2276c34f8225058e01540b541eb8696007a0c1c5f70ac618646df8bc30fe610e415e8d1d08aa1f8c31683810e59040e07e801f021e0f741168801049622a438b81f91c3e182406884f7021a0d2c0a48a430206057c7fd8a131b5601544208289163a361c0768d131e2a287a0afc06905e203e41964103821a040c1394149a0c60e046e240fd803e043c0d6806901fa)) (q (ReplayFast.packedGroup 6 0x8a4113824b107e046408e80c9019e032c0298c51102a290c43982cb129d01ae086801f158e043c10282db0e2a1b0c0a18b9700d606b409b40a5814a27920c1c41f0cd1029657f801f1ed202944da414385b608146c687150d8619ac3b38f39179a1db420c87430472228c26d4137840a270469883931cb6060c6cd40a58a462b1c0528137028610e212bc7eb03f20e0417e8b530fca2adc2dd83cd0c0629043f9424b81f223343998ccb0a5508d60fc8e290abe3df454184391f9d082e5508f3682cf1cfc3dc8ba10d1e2f1c15d816682871cfc3dc89710bee3dd46c38429184504de3dd85f7195a361c7bb40a5958e2b5475e855b054101a63d6801f15c201a43f581ad14fa2ac44b7839d074e0ea483f8551085a0a9c18e8227014a014c08e883f119a381c7b9852a814b20c440d88df102a032c2738ea50eea1f442f7406b803e2b1c1958a99041a1b0c67b8f77144a01a44b8823515e601ac3c787910f762e5c3338ad5083e154421685f30b2e04bc0528a43073e0bc43e9835d078e30fa052c5f3028602945868bc70ff1029616a87ad0e561d0c3ad808d0c56029412c821b040e14a43c58787026e0ca2103c7ad11aa2344440885906521e2433c406b803e2b1c195823515e608343618cf700d6081c1ce820a846b31b479a843684172a6400f8a2500d22b1c336843903b22b542a8842d0e6620fc447811d07ca012415f8259057608e2103c2ff179a19043898f2d0f3507ae1e5827706d507662ad8dd280d725c43fa8e7500d61cec1728f5b14ed02461ce8e590fea17843958d7680d32b1c07780f915aa3af42ad8b7c803f2004034801f03b2291c1b9809116050766034880103d627140ec8ae5003e28241bb8b0320be305a0ecc80100d2007c0f589c506ee2c0c504836f03b20e120f5c80100d2007c1b781eb1a56081c4008069182e2b92103ce551a6a3dbc3f141eb80d2200458082fd12f2007c1b784f707ba28240888fd511c2036c67d813d04160cf432d813d0ea60f641b541d186ee0dcc4d441878b46166c27d8bbe8307061c0c187f483633bac334418780da3adc103418380da081c15b829082930f2c1b282b70ff5025e3af862480d3025c1518069003e0dbc5218a8706e22e1c2f18186812f0a8c4008069003e0dbc0d887e30fca24240fc81eb0fb213dc1ee810d05fa2adc1e583c9012e05240c185d71096120c2c6858f1fba0dac0f68277170e0a1462880c903a2097415181b1100207e44d389b71dfa0a520e8c24b1371060e17e87e30fca24245958da10b6e333c38789008293338c0c18a350bae162c74e4097803e0dbc4008069036207e417e8ab705461f8c3f2890903d613dc1ee810d03a2025c2eb857f0b1616345da87f31fba19743ac867b0da5025e08683dd09ee007c1b78069100207ac0d881f905460bf455b81d10792309477785ff02923f642ab809704ad07461e483cb05fa1f8c3f289090a46060c0e885d70906162c2c78d6f06d621440f68bc704ee2e1c1438285050213646288ebb0161060e4a4823503050a8e034801f06de1f942df8ed10fc624247bc8289901e097e63d8ceb0e0e280a0f5c34b036301a400f836f18b204a65028b870115044e6f58c28818713bc2fe853c80d304a457f833d100204a457f81f901862bec4b98a81156a01a4513811314860bc41a589e703622b5c77c854b01f230fc327887d10fe17844118859108e07ac54d8a391b420ba45768af5049333c461441eb80aa1ba408e41b1900207e4034859d1471044e51c82fd100207e457d801f06de13dc08685890b5a270c56b8ef902260d2c5c081b08253030c00f8373148607ac0944187830e26e2094c1291cde007c1bb880b204907ae00f880b0fd106964d18f61138d061e40789be825327f4091c80f1405043e1b98a4306ee34c409440c3834a2bfc19e8123034a2b8c2aa81b515fe20040fc801f021e279c5408ab5018601a4513818714860dc417889c30ec628d456b8ef909c203e461f864f10fa21fc2f085e710b2211c4569007023206cc28380cd102e10ac5168af50d3a219c3f94187944e2b8c2aa880103f2279c3d084f703d62b5c07c825f0d96061c06885a70491061e17e8975003e0dbc27b810d1386061c1e68bc70216135450381111faa32ac2679015123e321c480813d194d097e56b810d153615fc7608a8315e907ae17e8a27100207e44b989e715022ad43a7801f06de28d43728a9b15ea3c5c02a84090c6638b445788f311fe389c2258c1f1852138c36e8702834b007c087810d02520cf4086801f021e04a440081f906e6290c1bb8123018613dc0f581a50d96203412f42758e5630a212fc2fd06de27f44b189b902223f546b98d49063204f43a9836b0cb62f1c142827d015a1db20d2c10d003e04a41b98a4306ee13dc2bf8a83034a203483b41a5939241344e9903f034a27820f5c10d003e043c094880103f20dcc52182fd06ee048c061864b06de13dc1ee8a350dca391c78b81eb04be09d450e89451b46284c4d381b50b4a07c410881ff00aa3e9c6a4884101b63cc47f04275803e0ddc1f182fd003e0ddc1b780691faa20340888e470f422a4456e8d73124201542048633044a3e7c7fe832284bf20344fe41eb85fa268c4e381fd201e04447a684f10bbe0f7a094c37314860ddc1b783dd1382407c7e987530792) (q (ReplayFast.packedGroup 6 0xe1e19e843d01920e1c52a843707c2294c1e2834d130a28340198a5714ba08ec7608a5b0d6a2a0c349851314c60c541ecc7e507531ffc5304387869a2614325803314ae10f452e834b139a0e345298d1f1d220e1a1c6cfcf0abe2a0c21c4387869627341a689850066295c0648387053e304a1c3c40900aa1aa42ac88cb118e209c41c8e690c1e112a14fc5990b4a1f945304033869a0c5452e82cf130a0e1c52985570066296420487a10c1203244a58a4f071a29543da8563067a36fc1a58a83141a3c247098697061e273452d84df044a015431985031b7a389c46088c701ea209c4348b2d10722c8c60582530896194404c829f091641f21c6c38714a600cc52c80c907510e1e19e803314ba15b4167843d141a3f3c1c38a548067297465c8a550066294c2b68b5f0f6e28341a6838786960e32019c34b09ee297465c8a55059e10f44e6834d067a26145068c75070d009e52e8033006a009c52c83d913dd0ea619e83e0804f03ac5298a5d004e00d41d48a57081629341a689850aae102406483e314c2039c4d585af09fe232c41388c1165a0b3c00e8a4f14920cf450683e1069629544e687b50ac6186470980551abe2a0c53184df0236296c4778c2903e61cd4616440b8aee1b2c6f643e3806600d41ef83a914ae03ac529833d14ba0d345958a4d059e03241f08a550f6a158c5f283151ac61f8a1f0c34d130a28342ab84090f42138407c8dbd00aa0f161a589cc875300d401980c9078a29841ef834d01d6039c4c28a5313561e842d3833d141a0ea40a5c14b14a90ea61a6898514ba28d41d443df94ba29645e286bf0cd50f161e280eb14a50f161e289ee87b31afc64a43c5806a297407389ab078a296419e83c7869a261452e8a0d0696273468f8a4d043228d452a421984320b521d4c34b075229321e2c6bf1b710ee617f8baa8753347c4e643a79f5e245c18b864118e10e6e1bf89aa852b0a5407580dd0a2a387448b438d939a261482d8a83149a0e1e7608a5a870728ac1b6c1f118a227ba1b0cd5917810cfe16482c316c90cce1088916866336344f7432d8fd607e45f1432b86ca26b43fa430589aa1daa181cec115790bd610d8fc484730cfc11c42e9971a2e62172c3931f6a01b425d818b02f90b560688dc885972004565801f13410aee2ba855f130a0ac67608a5485471ee478942a18abe10da13cc1f90f661edc3da8a5b141a295407c8278852b00cc06e891703fe27ba142c47909061ca213ccb2d164e1cbc3508225167507ae3a9813d03d509ce3dc81e084970e7c43a4203842e080a114c3cf065e07bc37582788407080c1ff41fd867a246a0eccb69120106965f48203042e0ff2083c18d020d050e3798c9f0c8e3a0a09bc4b307721cda087c55b0bee13a45bd87bb1e5607640878bc30fe62c640cc82bd0119043e2fb87bb05fa2f0c3f9879b07961bb43438748812b007c817804d021e27641ca805b92121f8c3f2870f0b76351a026c1a5021e279c09b805b205e20344ee804d03fa268a026c13700b6043c4f3804d14860dcc4e4839f0286276c1788c3f101a27742b687d310f222141ae835b10fe211c07c893d13aa1fac0fc81ad129e04c414e880b13c621bc5dd80951c56274a0fec0e90ada312c8348b608287050c0d2c33d00b5050e09b805b021e279c0868c6901871fac11a404d80b60cf402640918fd63df2026c10f1392279c02d8137205e030c4ed804d101a2772026c10f13ce043402d804d165631a2026c05b026e043c4f3810d07ba40bc0d289a30fd607e449f814913be274c634855100b604dc2b68bb50d2e043c4f38377035a03e449e89cf0fd607e43a78a8313c210b41538633012201341148227028506961be814f01d207f40d2827682930bf41be82130cc20a1459f80dd1f422d2c7eb40c385fa0df44f3893f0fd607e41ee810d0abe13a43cd8285052a05244ee80c304e62eec12540c385fa0df406e8fa104d220d47fb83cd020a030a139c55f0fd607e40868db308721b9440489e28293148c17e87eb03f2182430c85f71b7e09cc3f981490d021bb43a44295829e03a471b827703f90a1617e88070cc10a0667e88a484ef0e0c1848fda84bb1c34800424b89d21fac0fc855f1e56322c28e8b63093e106c2ed85fd0186163c5328b4b1952092c21a83cd1e4e1922125c24b1f1109663e98a4284971e6c1b6868704ca1d2211cc55f19421af464284390d8e3f3a0b3cb51020a06340b94137803e2764087c34b00b502963918f6280b7408400f8ac7205e016c1ca806b9d8a3cda02dc05b00d33da457f405b93ca40bc3a78a25014a2b5457f801f158e0f740868205021e01ac57581370f261ee472d8af3087627040348a99136a0b6c268856b00b6321c7bb4069835a18cc3ce80f914fa25bc2a8842d0d360a9c1148227009a050c4068068828715440d680f90f5e38f441f888f023204741f280cb00a621c4165404d881a01341fc413795fe40bc4f2806b15d602944da902f13ca007c56382db026e053c1ee810d028613442b58c8719123ddc21d805a828740bc4f2801f158e0b6c09b81ad040a2b54512897107ba2a6421b814304722bcc39f8b0d02cd08e62a880f90f5e10b434d824b054e20fc10d90090239050e2a8902f13ca007c56382db026e06b4102874f01f21ebc53e896f0d2e1ae442e82a7085a) (ReplayFast.packedGroup 6 0x158c52b813b0eee0bbc3c2878b05e228ac0f5884110c22e4412889ab03e22cf20f5ca5d163a249c68389ab053e0dfc53083190b4a1f740f884fd0dea23bc3ff840314b2298c6dc8bcd03d63eba09dc039067a28341a68985006629347608a550ac6295c15d8a53016e151452e82e5163a04ec3d0879f14b229846e2829f0626169c0688c1107bd0b96506834d130a29347608a550f6a294c02a86a3044a009c52e887911ee21044308bf91722049c12889ab057e07c44f7905918a22964515863307620aa66e58a62827700e419e8a0d069a26140198a4d1d8229542b18a570f6a0aec52980b7014e19b451e8545004e297458e813b053e169c0688d1f09fe29642018dc506260f7a14fc9ab1a9e174c3f2413b924e2c7452b8a0d130a3b0452a8a530cda3c2452e8a610b4a33a409d87dd0ffe1bd453182e5055235fc14f8fe285cb298424386ff19ce27bc52c86f7203a0e4c2ec42a9963a169415486a3044a29744a58a4f149218e417286f90dba296433889ef203a23fc1c98827172226aa172cb150e0207cc7d342a981a6330a14fcb1d09c635fc331882e82771694674894b149e29243c187cd0ee21f443e787d31a0e13f453180d3145626ac202840905fa0dfc58a8a5918663ebc0eb81ea806702dc19e8a0d044a19b4784834d130a00e42a28a5d0ae215dc2b38a5314ae295407c84e1052a26ac09d8a610f3e1ffc2d28a6303f20a7c43c887f11022c7445684fd1276100c2f087f311fe00cc52c8db913dd0a7e194832305de0bc41ce8a2b0fee0dfc5cf8f2506cd0a5627080f905aa20fc4208b27163a0ca43bb8d068277174c69a41278d46411205bc33d141a0d344c2803914ba02dc38387e30fc20e5c0938a4d05763b046968e8e824f15c42bb8e8e816f0cf4506834d130a00e4530813b024e0a543e380b6852b0cf401c8a5d0ac6157c52b8a53062633dc52c83c71d2104ee530833d141a0d344c28039004e29743c9830105fe02dc48b830d0ac6157c67b8a570bbe294c52c83c7135627bc38482e4824f0d344c28545004e297418c87c703e202dc2b18a350abe295c5268a530b4a015409d8bf5024e218431f8fa714b104ee26f84f11f5e23bc52c40b78906297452a8ec1149a15dc52b87ff0ee6298a053c33d141a08943368f09069a26140138a5d06de029c52c863313de0ee482f8a610f3a02dc09d82950632084448b829f018a137c2788edb14aa28ac07c82f10fa6074a14fc02706de27bc52e905f016e04ec14a831903e200e438480a714b229843ce833d141a049c3768767057e1f6c627429594ba1c24530836f004e0ee401c82fd060228ac48b830d06ea26ac1728fb500da020414c86ef0eca187426d85710bbd04ee05b866d014e29644f78a5d20be29843ce836f004e0ee4319833d141a0894784834d130a00e451e864919ce0a5409382ef0f260bf41808a2b122e0c341ba87d3135601b40b3813b0b1616f42a18a5314aa138407c81d390662204194413b80da009c14a83b9069a26143368a3d14ba253425d817d0276164c65585431ca629540418ec103a615dc526429587721e642798333063102de4f78a5d20be29841b78027077219b40538a59067a283401c847b0e36192405b8a2b06ea26ac037829509321db43b28dfd057e0b4c019827b11fe0a644348fec852b009c1dc8a5d05ca245c0bd8301018a049e3e3879a816f297438d84cf08f6009c1dc834d0072253417e8c5104221f1c48b802b0f3613c42768dfd099613242bf40a786de009c52e901d13dd00e61a6802880671cac39f8c2914b500ae5e380b70fee065c1b3402994ba26140148a4d1506049a014ca5d1656261452e894b149e292452b8029067a0d2c5418a350f9632145068f05139a296c52a843b0f22179411280f90a9e11a42358403097a00ac529893b11aa233c4138881163a06cc1948bc107661ddc1798e3516fd00ae2a780f90bca009c28d83a90b3217446f389ab1ac606bc3f186110702238c7c88a2a8053295c4c2802714ba0cf41a58a83146a1f2c6428a0d1e0a29543c987910f62179407c854f014e017401580290a3a0c645298bdb0ffe2354530882705aa353a013ca5d004e00cc52686cb00720d34595833d06960c545418a350f9632144c28a57141a3c1452a843b0f620a5402e80a7814e020c26a8e78852b03e42f280c914ba11a414a851707b10a562a78a53052a2e0a01cc033149a15c4529856714aa13842bb8a570afa26142a28a5d01920cf45068f0501f200e452c8295062a37145308c491196209c3068118852b13845ed8775119e06bc58e8c4914c2353c6e24039806629342b38a550afa261452e833d141a03e4782857114a613842bb8a570a8a03245278a490f42024446088cb164e233459688271276141c08d85e50bce298c1a589cd007210ac0eaca2d14b500e61128bc118520ca41548038812313846838c49190629842cc8d4f0fc900ce52e838714b21afc019834d130a02445b781278f96296c3da87b714aa283476083c48123296414a8a5c806729741c38a59006607547ff8127012107561e281d514c62974019838714b2295c18a8dc50751075652e8033070e296419e823b130a295c52985530d7e10f401380c90f6202442bf8317061e0c541d381d519ee371414f80db087226ac2ec86f71722339c42087131a49)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x472196c49d09b90b6639587f885a7084c31f8f9684ef173424241fb928a0cf44b841e59336278c5698ee71445050e05e8228821f0b4c53f40fd871e3b1204bc09715e5038e0708318812f0f8452d8097080a2b0a04bc3e114b6200457b80fd021e095c04b8a0109da13ac07e83e114b60e1c17e896906fa0e5c59f8c511fee09a47d0409795ea03f41f08a5b070e25a41c1814301fa0bf41f08a5b070e200457b879b12d240ac07181e5137a16a456e856d05b2146c74180dd062a191c7fb8365065a17cc1e580970e91079607e82fd07c2296c1c3879b12d20e9c1bf8b3f0a3e0dac0f2813d006d038e07e82fd06ae0f8452d8a0106fa0d340718377137a303c1d382770751038e50080fd06fa0d344cc83e114b60efc40680e315ba06b40fd43bf87c2296c4008af701fa0bf41c3879b20560df41b283cd073a0d341a589e115ce1e740878ad1077e28844b4888f11222c9c4938e650f0a1f74406880b0dea2b74578856d030e32ac28c847d052d038e07e837d07c2296c4008af705fa0e1c3cd902b06ca0e74406880b07ca2b7457882bf0ada061c28d8ee50a320c5c071438381fa0bf41f08a5b070e1e6c57a896907060f1c56e856d0b8216d479e86471f4228046288fcb1c52202c57843c795ea0f844068a5a870703f41f08a5b070e25a40a1c1491401043e1f08a5b10022bdc1a683bf021e2b74061880f15e103f6579834d147e0f1c57a87d307c2296c1b9840b10022bdc57983bf14420e7c178896913320e0c50080fd15ba15b40878ad1187e03e443c887f110a211c1ad880b04b62bc40c38a951e36015408e811b034206b40648ddf1d9e26f479e85c50e761c240a1410f8186043a07ec3e114b603f41e3ca0108160e543f287e3121216ec1e3440b95862bcc1f08a5b080b007c7bd43e386022de21f0c34715e5094e161825287bf06ac71f43d981ea068c08c43c78e1e3cf21e2c13106b906c6275850f03610efe19e8af287671bec62143a987260e5c18c43a781d2037c561801f13310e5e10881ff121d0e1e579880103f10e0e04a899886673bac6b341b18f2a13b40d883fe86631e7437d86a50ca10b96475892717fd0b3e3dc8e04853f18f445a422d804e297a114c593187107ae35a873f077d075621684b483a73a4c3fa40bb81760422090c121017637ba0c3c7b11c51059e77086570c662bc205bc41b082a3cfa053cb1b02ce170c2b5851b0f22148420a8799014e2c4c37387f30bf61fd43758de7016e1f9420d84ed17722fac1c0818703fa0c4c1144187870215ac2e185210836146c276879917720f4c04382b912aa0c4c0f74167962615ac58d85c30a361e6429084151d96029a05bc5c3197a1c3c05b413b812227ba05bc4850032003c00b83fb07fe1462053cde70a361e444804099803e043404a8acb15b22c0411c89e880730b2412940338e421c3467340298c6608940e9402794ba0d2c4e6834d067a26145068039149a04ec0138a53071a295405b8ec114c6296c4f7904914ae417c1d44027869a26141a589cd005204ec52c87a1067a0d2c4e6834d130a00e4526855700aa28340138a5d059e026452d8f090066089476087c50f9229544d78a6302ce07c41b689ef014e28ac4d582f10762034467787d5103a03bc26f853e82cf18cc20487a10d5230845fa409994ba0b3c19e834b139a0d344c28039149a04ec52c84090f42155c3548055141a009c4a58a4f14921ecc35a822d17ce36fc531900d14aa138407c83e101a2034c06689ab053e29840b38a2b06da0bf41bf831903c218c432b8e2711d2209c43488cd023a094412a8bdb0302026440b41678f9a03e427087a105e20ec45e98a310c9e21e431a86370bd22c7458a85ab09f904ee1a589cd14ba1afc019833114b502de5268a0d139a295421b8ec103a90246387900a8073297436580390ae2294c2bb802994ae27bc19e8091030e13dc3048091141a00a43da843d021a009c52e894b149e1afc35a8a5914b610e468f89ab016e07c43e480a6816f01542aa8bf502762182053c393077233ec18c89170f3201b40b3853e805310f40868a5d14aa15fc76080290d6a296a048ca5d149a1b2c0198a5b067a02446c68a588123297452686cb016e2c7401c856714aa13843d08d07135600cc52d823b0aaa043430484f7004e25344a58a4f1492283478280f9014e235446680910726209c44088e301a603341dc81b303d60c647ea8917057628ac647813d1e9a0a7c32d8599034213f420782e506460e743a942e5819a034c2aa821d102e38d42f388bd098a184215dc2f10dfa12e20f5c0f9149e292417782fd187e0ca451583af102d061e1a6833d0c1200cc52d87b309ee08ec01c8a5d087a15fc4f786e520be0ea4531413b8d5236043d088eb163a3e9c67c80cd030d02de0198a5b047600e42a28a5d10f2233c4208861114e0cf405b8a631ee2029c52a8567149a01545c8803314b600e40138a5d02761ce414f83a88277159c5268a0d09ee1ecc11d813b18ea1a3c52c821b0d5229ec1c182508277151421585311966296431e879b0d1a0bf410d8a7b145502de0198a5b119e0cf450687b3047600e452e873f145a10ac7228e9b14a9029e50680f918de24ec21585e50d26298a019c0390a8a009c1a6833d130a283411280a7016e00cc52686a300aa0aec7608a5314aa) (ReplayFast.packedGroup 6 0x11b42d385670ad215f41a08353012e367c2ff464d83f238a456f434f84760d3c1a98a5d1336200404a8afc8b9b005413481111fed14fe27485370f3506c62e685bb1ab5002600481b08057002401542038012080a174c00905d102de00480b6806f002401b41498012052225bc0090d911216004869289030024741447f801212da23bc0091ad1113e0048fa0887f0024326442980123932205c0091a9105160048144880b00245324401801230221fdc00907f50ffe004840087c3002423f43c7801212021dfc00907fd0e9e0048a6a870f00245c54311801231ca16bc009178d09de0048bb683fb002465541fb80122f72053c00905ad02360048b8c810f00240464085855a08ca026c42f1aa1011e2b8851c808b157429c401b801211dc23f84811846002440088e1012a10041ff8047123e375c0fc801f1252043424083fd03fa28bc6ab804500fe294448a894f058e234c82f801a808f1f6440088e1009a08ec40088e11236007c494810d07fa20344058921003635ec19e8047116d01fe2af8042808f002448c810d08020ff4061807f0d29011600483ff080211dc23f848117d6245c00f892912aa308c6eb83110fc9010e51d853e808317843f640138ee21f72008c7850f162f52004c40b0012004c008804110020212020c9710026002400882770022004c0048041116e021c4b888e1030e029c00d40418022004c00489710082200413b40418022004c00480410036021c021891511b207ec18d8971008e23841d3860e808300240098011008224840228809123d09de1a38916808b004c0088009008224844018013002200241c38917010e010c48a88d912e207ec023804511c20d4448e8ec10cfa09dc5f543878026002400880a78082113a021c971008e010c2af8b54810f00440048013078e10a448e4085887e245a020c9710026002400883bf0816010203fcec1122901064b883470012004c00888d9008222dc042807f00350216268840480ff0024009801112e2245c40088d9008222dc043808500fe202c48f80a716ea007c1c343a79d820e1e1a6891c8083004c0088009122e1abc00d843d008201fc26e880111c20e9c48a8047008a0f8433e84850be618941c3880b123d1abe00980110012245c40088e1074e24544b883e10c1519b6336902a84e719b44d6409784e6025a0b3c66d02cd0a7e14f8096859f0b3c04b432b8cda0caa0d2c1a5012d07ae0f580968d5b381404b42a38546025a121c243012d1a9638e80968043008404b416b82d6025a34fc66d20ed1a5663080968d272d7404b469197ce025a347ca83012d1a3666d80968d172e9c04b44b7896e025a0f0c1e1012d1a267fa80968d0f3fa404b468598ea025a341c66d1eb11a063368f0c8cff2ebc04b467d9dda025a33dc66d1e1119e678780968ce73c8c04b46638cda2742145c28b012d19766478096845708ac04b465b9cae025a327cd8d012d19365ef80968c931a4c04b46458e96025a321ccc9012d18f672780968c7330bc04b4635986e025a30cce49012d183e51680968c1734a404b46019c2e025a2ffcdc3012d17a653a80968bcf341404b45e394e6025a2efcbe9012d17665fd80968b5b2e7404b45a796de025a117c22f012d168e3428096846308c404b4435886a025a2cec741012d166e3a380968b131d1404b45878e72025a2bfc645012d15ee33686d28aeb1a0404b45678d5e025a2a9c683012d15063dc80968a6f1efc04b45358f66025a299c6b9012d14c635980968a2719b436a450f8d76025a281c6b1012d13ee35b8096846f19b411b44f58cda1d22279c695012d13663478096899f1a3404b44c58d22025a25dc68b012d12e639f8096894f1a2404b449d8cfa025a24cc67b012d125633f8096892719b4592448d8cda1922245c643012d11b631e8096887719b421d44658cda1d3221cc66d08711056356809687531ad404b41258cda1b5a020c48b12e2004c0048011024a15ec2b68ee912520104236893e8083004c24589710af63ba400880090ada24a400f894d0ac6257c27081fb01f215140208953075212a425280550926259c20487a11b7a032406888fb038e0e2c0be43c7802600440048929003e1052092c48b0752126c25280130012004421f8917100223841d3862f0c4a257c2f083c703f61ebc0d0804112a60ea425084a50026148428c80c9024a137c77480f90aa21dd2020c48b0752126c2508971008e01042bb846489170ea4246848b12d912360098009002224841d488090919124e21e897103f60c6c023823b1d8231d44b4448d92ea1c8c4a0448b8e362502236c01f068625321e3c92912e2007c1e3444f901e24821d4c07f010e02140098011001210fc48b844f003e2dd41d4896d101e258c2e087e1101625d2227c3c712e1105621f894c875325c420a897910020ea220ac415087f0d1c4b8441592e21ec400980090022245c20a89531c52132420289290afa007c7744415802600440048917008e25c40fd831b081628b404b893f0fd6021c042807f082a10a61a68970882b3ba4760801f12be08d45ba440b869625c2202c971008e0104365846a87c325c40fd8ec1078f0d3449b43bf8ada24a42bd8ee9003e0ea61a3894c874f25c402380431c610e5e17e837917110e1e2db85c7090909de2dd827687071c143b2437f82ae)) (q (ReplayFast.packedGroup 6 0xc9443c8885124e0d743ee880b025e20342cc899b0e2a1c6c3848997120217cc2cb87f309be05ac25c432593020bc41cf8bf90afe07bc10d83251efe203440585630d1e266a0b2c0df003e11bc00f80df02ca2672239c263010d059625680e701b6037c00f891d05fe07fc1c9833d02ca267c13fc3991a69059600f8111130626041cf897d100226840f3829902e205920f3c7d306e60bc41cf825b03ce07b423941658222260c3e9879f13020bc44be827f02ca01bc03384af03de32bc3ca857f0c8e265c0b5801909c2165c2fe8992895f198c11782ed0c32021a256c0df003e039c06d891d0222260c0ff880113420e4c149829b04b6079c0f681710fce267c1b987d308e225f44ce833d13020e7c178847386b6221c43d8bf91016266c1d482a288e3007c237c34b1339118e4bf801f13dd025e3dd85f70aca14e202cc059156101ee26981cb00fd01de21a856108c5016602c8a9f068e0d3403b405980b22ad403d8ab1101a1ba203dc097156215b4237807b067a1a3c1a589d50d960d345448a15131a0e347608aa288df2ac402c846f190909be268856b0be210d432180b708c5025e04b8ab10ada11c20a3c4eb0b6a18a4240851b015a165c00a82ff01ca03a418a818b028e0734043826f1dad11c602c8ab11efa11be62d86e888d313a44ad444389961704312420d8a06083203dcaad00b201ec55a420d8ad602a420c85df08fe11a4231820d042e039476c42578a0611b45e74097812e2ab2103c435008902b631480ad0c49025e02c8ab5156201ee1a3880b149d016625984af00b201ec12b86e5149e110c5588801012e1ed41a6833d157232144ea898d142a17dc34b801f1cb21fdc3f98207153e19dc15e84f50dda13a41778dd6888b1eec2fb8d8688871b94527825700f615942ad86d284af2ac41038aad068e203c5274207956201ec1a3834d067a293c4c68801003e08d454f409786962ac203dc07b0dd62ae203dc05915461eac25884b3095e2ac419e8347069a2854527898d01f2025400f8225153e081c12b852d14660e7c221407989a21db202cc059072a27d202cc059156101de527801f1319016602c8ab90da22a24239847108de01ec03c807712121f942cc834b0fc6275437a84bf153e008455686ab095a11144b28347149e007c04b898c895b155c82544458f42102425784ad088a1e1c69040218696150401083a9067a10dc32444bf8b3211cc238846f00f601e403b84b1095e0d342e185bb0ba2263436b8939097e1c1c55646eb95622004374c347149d016602c86e5149d016602c86d18dca293c55888010a1e2ae41a68bb5131a15c436846e5868e2ac236ec5f70fe51b6e2e187e483bf021c053859d0ed5001600281de8d031e7471d40298f5a00a20b5c7ad10390086010816a8c5b0b0443542e58f3a0b920b3c79d02cd0a563d782948c131eb434044c98f56263a0eec4c903b916163048584839f18240e745db8c12176a2ebc6090bad175630485d48b0718242c144db8c12136a302c6090c09180e304860280ff18b403f46278c4e01fa315c62b00fd18a6314807e8c4b189403f462f8c5e01fa0e4c1c900fd072e0e5807e837b06f403f41bf837e01fa0e0c1c100fd17c62f8807e8b7316e403f45b78b6e01fa2dac5b500fd187e30f807e8ab7156c03f45658aca01fa2b0c56100fd15e62bc807e8c43188403f461d8c3a01fa311c62300fd1336266807e89af135c03f461b8c3601fa269c4d300fd1346268807e8c2b185403f46138c2601fa2fcc5f900fd17ee2fd807e8be717cc03f45f78bee01fa265c4cb00fd17062e0807e8b93172403f45c78b8e01fa2e2c5c500fd07160e2807e8b97172c03f456f8ade01fa2e1c5c300fd158e2b1807e8adb15b403f41c7838e01fa2b5c56b00fd1b5e00c8017001e223236ac537086a1312369c6d1131915de2bb807e8da3007c54f46c9940a280c4fc818713e50a8631a82a10f951b1e48487e50e1e3d2a226c453089919e633c8648889b113428e46c589d2384a35ec0eb20a91aee2a88e208d7310242828787066101fe03f8ae08d6f1b045c946b387ce0c6221fc0a7087d1ac632083fe8d3f105423682a28c9b150425c87f480ff01fc359443b89c21e347f3407f80fe2afc00f843a83b720fc08e407f8d6e076c03f810d0fd60d1c52b86b513ba1ac43268439067a3f3c34f46b1868e3a9c35841db8d621ae41a38a570d1e076a35cc6bb0d720d0c52b46bb8ae21f242af84370d620d1c19e8a5710022b9432481da8bff14d42bf8b4b0b9901fe03f86bb0bfd142627682030a1117fe29a855f0ae210dc2368567067a0d2c0f085ff0a120bfc3cd46bb80fe15c42af833d06961a7c4ee46b990021ad4572407f80fe1ade572880108770d1c52b407f80fe169a054c1a501ba11fa03fc34714ae043435a89dd00fe10ec054833d0d3d01fe35b8439067a01fa35bc4e90d8a106428e831716d641e203fc4e90f6232a403f8e130bfa0c047aa851c8d631ac44fe46b584760252358cae10d62295c57183950fca24243f18f790b762afc00f86b3869a2652358c34715c1038e10880e28d5f12e43f946958cda0d922d6c55d0b59130e13b84c3010d1a4e08f811b035630b233ec39d06550c463fa87f30ece02bc0ce82d7055e0c441e9457d811a0d9a1a9c2770fed0d062be868c812f) (ReplayFast.packedGroup 6 0x18e4178839f1582317c31387cb08d60c0c32446278f921b2c1d48a8d087205ac76084df157a11e62fb8538831f0a6c149809f031e189a089c11315921c8c3878957072a1f942db8719158a2b1c40784b282272b1c0898715158a0d1c4058a5282271a4c0898680879311e424187248227044c50c833d158d044e31680bd146e0f244ec82f115822b1c1a38a5310020e7c56581f90dae17cc2c887f317f21cac08943c986962b1a1b1c5610c4902f634980bd06c5078e2db87e4817b2b1c1a38a53069a264405e86391581031635f8b44817b2b1c1be834d13221ec41a38a530696276405e87f7079228643f9872b12b229a40628ac50b222e1c6148ac911fe11cc4068a8d06062eea062cac7068e294c4058ac706fa0d1c5298ac9018a1f9440785b6817b0bf41be80bd1db619b452986e50dd21abc0f185f31792255c16b8c810d011ba636b86e586fa2b24062858b0fc91b5e336880d14a51b4e0fe87688da307040e58086817b02f4357c3630d27294c336c347158d0d8e4008aca818b0df406241e38fe20df417e8367017b2b1c1be8593018a0bf42e681970f6202f41a382d70fe20d8c52986810c5a07f43b480a3052d031656487e312121c3c4ab40bd86fa0d1c52982fd0fee0d941b3826d0cda02f47ea8753125102f655b8ac90fee078c05e80c506321e6c249864d0d03202c562466d9962198405e81e28c7320045658ac70d6a27644728ac90426202c4068ac51efa1c5431c833d14320c0e2bb85630605190e26b876886070c0c546462d8e361c244ab4627856a021a03cc6cf00f117463dd85f70fed11ae2bb8563086d01be2db85c700dd01de26884fb0ac210d40ef80770c5e11ac63e8e7283bf072c0e081de8b6733dc7a7426f89d616d4582404589d214dc21a804509f609ba1c1c587070516560e582e707e116462a086ae88271eec53342078a6e13a410341718826226c0b8456581ca0ee225fc5c10b6a344a259c34714a5016602c8692867f016419f42bb80b20aea002c0590009040e02c81028963016434044af80b22c52256c05920f912a602c862c88ef0164437447580b2361207dc05901f511ce02c8e2c87ab016470a43b780b2205a1ccc0591bf10c9602c8dda837301640dc42ad80b235b2146c0590e010a2e02c847484ff016440c427980b222c2116c059103d08a602c882c80fb016403e41e780b2331a0b8c059116505be02c881a82cb01641db416180b230b2088c4cb0c5d0426400833702c101be4008ce68067037c2318165064a036c073891703fe0e4c0f38a61095a2974404839301b6039c48b81ff01be2614088822d02de13dc0f38a61021212b452e8a5f067a28ac3e9879f05fe05c413f803308ee01bc13582ad052501be0888393003216cc037827880672734088828d00660064254849b02f208a4315403394ba00cc52c86a7022228ac23d826b0c8e1b9c0f7879b02ea137c2b1829100ce0aa4117828b010e13742fc86268553283417886330cf605ac419882f0762220447b82a8851b0a3413ccd39029a05e20b8c9cd019213dc0b885c919ce09ac3238ef105320a440f78a590dce0afc10d86631e0e14d4526828b02e905be08480db01ce245c0ff839302de12b452e8399012207ee4048a6082df05b408480db01ce245c17f81ff072606f40e2808704c60a64148809103fa0e1c0fd8a6104f21e3c3fa8bf082c30cf452f41098726042452a84ef07aa05bc0b084730be2165a239c16f0fca11ca1eac10901b6039c48b81ff07260f540f3847394c2297c237c809004d0f561c985b90fca12b452a85f10b7213bc241847901b6039c48b81ff07260f54320857f0cda165c39289d687ab297452a85f10b72036c073891705fe0e4c6b78ef70fca2aec314410988f2036c073891705fe07fc1c981090c823b742378a610e2a297440485b904f209fc1eb847102f2019c315862914be15dc26e427f9dee1ec452f427982da06f40e2808704c63c2a084ca5f01b6039c48b81111456296413f8a610fa61e842708523090611e44e682ff03fe037c4c28393029e032419e8027141a04243a782f101f21c9401482790a6a15fc1cc83d702f2019c1ea8471033e021c1178e0e88e316443cd43d59456283417884e1073a0f5461f87eb10f2215c58e8d9687af16543cd439982da0a6c1cc8298845b273406d80e7122e0bfc0ff80df130a0e4c27b86f508e2295427083d708f209e42378a59045a1f9c530422d8df608b2237c91709ee11cc6b34279819216fc0b885b90b1a298414c8d9703da297c460879b04f2009a1ebc6f501b6039c48b82ff03fe0e4c23b84ad14ba09fc53086fb14b2359c23783d7055a127c00c44ad8e9e08b2238c471045911de320857f0cda191c61a801888e31bd406d80e7122e07fc06f874f04fe298437d8a591ace11c424f8473884a11dc52f447183fe359c32082ff07ae11e427784250f3611dc3e143d78c82044417f81ff072611bc69c82ad029a0f5a237c39310b616ca1ebc019186230d41cc8178855b0f5c13582ad0532019c176427f81b6039c48b81ff04fd0e6669c80ab08e50c960b2834b14bd059606f84630726036c073801f123a07fc0b2899f03cf0e643f2416582ca037c00f80e701b62474088898310021e7c2388feb12fa1f4c1b986f505fe07fc4d08981133a0e7c17881f903ce))) (q (q (ReplayFast.packedGroup 6 0xc9c43f8847115a03ec2a7852b0c1a047207dc3530a8a15ac6378ac681b308942a082470d2e086c0f586a70d52090c57c8a99054612e431e879509b210ac21a8ad501b226743fa87f30c320e740d4801f158e03ec2f9856b016e139461140fb81f2153c0da873303b50366121822503d61aa454c821b0d2e1a9c57c84b909b20a8c2bf87950a8218f407d8ac701b215cc7a98dcf016e162c2c840fb848608940f586a91532086c34b86a715f212e426c843515aa1ebc21582a30c62150431e82410f421fd43f983110c320e742f086f5050a1c5c2a38e0d11aa233c44a888111d6196420880fb035310fc52f40fb94fa091407d83e5101a0dbc3f28afe81f7088401e81b703520f1c6ec80fa850b13442bc85f30ed6308c1c384a50c5d090e11d831b0436089434b81eb0d4e1aa4121828508a60d0401344538d4e0f7465b43418ec60d0437b42858a821fac30784b9062228d437487410fea1fcc22986190c721c5c3b583e903fa0abc1428ec707a5090e2a08a970486183a0f5c697044a086c18d823b15d61d8c3b28a931dc607ac3558601004d1d965608341132e007c1a38a5883d7150411d8ee303d6090e12184368ec7150411d863502463b8a3afc3bf090118062a0860f0542180456085690ea7007c4cb47518e5214b2398cb37004112262bf83fe84230844010403b844a1a9c37680390c6603c401d879d0df62aa4328816110220b0c39888bb024e1d5c40484888e9b007c05e4695844a2cb465f81f9164e1eb43258ad701f20ca45e082ef05e20e74521802106fa1a543cd474b8f5a282a168c2d100411d1e1c480208acf36e40104095812a25f22afca0d0f620d344c28a4d08723b0452a855f0dd63d542b34745869a2612380cd8b13911b9617883b117b10a061408cb28daf1ed42b187ca8d9732540104215842a0082364c7d507623fbc5a687ec8acf1ed42af84e91ead078629a856703c10e46354855708122c744758d81072119e602a86a90aae10246ce844b114e2c744758d8107190e461c684fc86630e442eb40ed8812138458e88eb01da13f46bf833101a603342d584748c4f015435181f303ea0c9408182230c4d040e079881501ee05bc16081028c8b0b7c010460386f6008221dc7ad08750e1638486d686c30e14010404d8c661a8411287ad10f223dc4308c29160e00e4376872b009a0d821a9c07b06a50e3e1c780208827156c5a143c7835206dc11443118c32150425c8767014e0c42175c4f1082508c617d87950f2213a427684eb04061994334841f0832108c1e38437024a08c41758cae86132c9c4668309065113962e0851889a7106c075851c832f164c0cb860288c71b44314862f0bf6134a1dac4e90ab6146a137c56b04dd0bae37784f284ef09dc17541f78a3e27c40fb8318871b1e1c272883d09610a262ad8e0a84bf1c0429041e188da12ec32281e10dce179a010c747021a00841da84628043281480989f90e8e097c4fd8a050042280c11d83b513de200450481f90d921d2c091425f940a00845018747021a1ed451a855f16be0cf41c640218042281c404825e82470ea4150867880430ed44f78801140a282412f86cb051200840914289940a0cf43a383b513de1d144e386cb13e61a8c02a87d905123f044f6810d08c627e44008a0513d63b0461589fb058e08d450146cb8e8e0ed44f7880114120434231825f087a203c3644289876a27bc3a3810d08c627e412f87e50fc616ec14446898b6e2faa1dac34714090e0611d8523087a3b042d3856d0d11097e50283470e8e043450289ef08c620043a289f9141207e44e3856d190a097c50186c907521b2c3a6425f84be281c40589ee84bf28144f78747021a118c4fc856d0e8a271c2e186db0dca0e0419e83151a9627b44f58c8b170a27ec12f83b5129d1d3621c874913f61d2e760906a8e9313a429c47479d9228123a2c8010d6a28223a0c5770d19165e1a189e48327064c2cb473f87ae165a39cc7e50fc616dc73647359a96270a397c2a3097213ec21b84f28e5b15d43f9472984f23112393c7890f020d72392c13310551c76319869b1d611c5e2c5860281b30364563471396021ff457f471195f21c1e4018b0088f3156c27487bb08f11c0e2e08b04837f07240df8086877f13b41df44d389a6021a380c4ed08360efa37bc99b003e2b12285c56b09a218ba24dc4d10ec90e6e24d83790735126e6e68a2a863f05dc016817886131e2c18f852683cf15b458185c3087a192c0f38de50fc2126c50484eb1e01079e2b685c31bca18bc31284eb09d2142a07ac3011e91013607c80f502de0584450804c82bb087402c81e7019604740d183b682b70c242be8141010d035606a84111f6e240a08ac15d02b6033c08a81a3076e0942202c4050af91b1e36387e28ddb07d467640518ace11b4267403980a200e2375c7990602010a374c6cb19091b962e187e08a7317dc2b185388daf1cec6c385fb0da51abe2fb853a8b7f16fc69a469388d615dc3424681811a0d92336c4d70ed5196e2f98590887f196c21f46398b221864301462d8b8e1f82313cc53187902f605e89f8895f04cc09a84ae8bd310dc25d44b3842617a213ac85904ea1da2181c46d0bd236b433440bd958e12cc5638113017a28dc4008acb03f23a8456487d310162034562834b13b20d3419e89911432) (ReplayFast.packedGroup 6 0xe5475087e50b6e0242126c4d10d821db2123c5f31e850916199802080fb01f4166424385fe3902120c8370a49085e5bb8020841b0e5401041e180423a841ca87e50e1e0782105c549085a1f7c6d38676802b0cf400a40fd81fa0082104c719004107862db85c71f0106ce640802082bb17dc2c84101842e140c60140d985a60082039c715004101765a2802080b31b0c104405181f238d4701403d85be0dec1f8402d968203e42a5811a802b1a4c2d3400d80b200b40868225001a14d401e8697002a009c0548801059601443548e2915390146054808b08da1cc200ac02d021a08940068535007a091c10d831b04761d3c35386ab011601440f0842b01b21ea44008a4d0bb2295407c805d14a613842a58d0d0a52032406888d51356209c440811d17a60684515839b05fa19847d7908f002a04f4635807306d2020c7e840d994c62a7402e82ca81532bf4400802681172bbc4008a5880bb15c4054402d80ba00340458801005a266c1a88026805b022c112800d06361a9c06c880306a2265c01685a681b3022c40087450019022e006803d1d850176006803d0e9e016401388011d8501661a3800c805b08ec23585770ada1a144c586a9132d00360458aeb0d4e2be401e8b011002297c01082df0d522a641238697044a086c18d823b07120364521800d068a26740168ad50a6e1b5421a84f1041a136456380770e5616742aa805907e20f6c0808eac80b31f541d8880114be1ea40d0842913820344662811f01de20fc2a1892f008100b60058b0114861f541d882f11002297c1c482df0f520c6c0868c3f10f624cc01684d90e561fb42f085e509a2077c03f83f10c5615ac4458e1100ba119a016c80114be0e2416f87a908560904563820b01ba13b457f844d1ea61ffc3b685c10b6a3e32006c03d1602089434b824701162bac3538af90d522a6406c8a4307620bc4010880114be0e2416f87a914fa0874110821b206600343cb879305fe366c36a84c5099e00741a28ad5085616744ce8e5301f230fc120806d005a00c443f8ac71382313442385450ad606cc0ae400da0662c0452183b11002297c006891b091207bc36a826300b22b52120c4e101f230fc2a58cc080b3290c580880114be0e2416f831b06320d14064899d01f233142a2854f09a21b4403f83f1033a0f6a006ca4305e20e2416f800d068a267402c8ad5086a136418c859d005a394a02ccc3f10fe211c00e800d14fa3f5418c89c10192420402c854b158d03660108b011002297c1a2899d01b21ffc1d28afe8427246c2448c6681b3197416f84d103be1db438c871b15fe308c06c89c104262b1c2da850a84272bac3ce84f700ee16bc068821315a908a62c38c22842703e42a58dbb190508362bf87950aba16b45d28db682ff16dc2e38c22811700f4045817f15f21f6438940d986f6071c2dc813f02f20c7c0338404811700f4580880114be2bfc126808b007a2c043888aff10021a2452f408b8d2e089410d808b041a11b47c58bcf01b10836045822515f21aac54c861704ad022e01e8b01011605fc100c7fd15f105fe112846d0d2e1cc2045c08b007a2c044008a5f0d2e089457f817f15f235946e286a5066105fe045803d0e0d022e01e8b01044a022c0bf86ab1532185c0db417f9002297c34b8af91f1605fc61184cb0c8a1db20bfc46d08f60e0c2688df681171a5c112821b01162be41068f8b01b319fc20f863d0b0e14dc21b84d881171aac1068a98807b05fc01e80d9044a1a5c2a0821b08da133c2c4859b0d3e2be43558a99011601a43528c2304de17cc2db8ac7003e26740df85790c51022e11280d9043600f40bf869f011507ae38f802083b71a1c01041b7896600820bfc22501b2150410d869708da13140bf803d0d3e169c15080bd0ad2007c0dac80f133505fe23585a682df0804010403d81b200f41a3816f044a1a5c2a0821b08da131401386ab149a1a34404846a82df089434b8541043611b42678589098a10ac123831b068e009c53086ab176a1a9452682a10a8a339c2ec80bd0e8a16fc7828a55135603e40688d0c81f70064007801707f900f652f803d068a267201ec21b01b2192c112869f15f21aac54587af1532297c53e86970a8211b4267859b0b1213142158247043a088401e823b01f203ec18e81b50da206dc563854b1a1a31bc06980cd01a2235440a89c102fe05bc1c5808f098609dc7c184b2836f095c2b5826f08c6129461141b58436036432582250d3e2be43558a8b01f21ebc54c86970a8211b42678589098a10ac2a781b50a0e31bc26f8ac7172606dc5ac8f52836f39ec4048afe836b086c06c864b044a1a7c57c86ab1516153c52f80fb063a03e454c8a7d0d2e11b4123821d044200f446a882702fe046c0d982291c6a2b1c5c981a78426008207dc0fb0436036432582250d3e2be43558a8b01f21ebc54c8a7d0d2e150423684cf0b1213142158247043a088401e85e1036a153c399852b107e23540d3811b0366220411480c9187e38d41778ac708fe14243cd41b58bc2148c23685410be6308c0da88d5110230fc17782f1041a1e6c5218fc3072d06d607c87af127614ac2968ac70a8a137c38140fb844a091c06c86970a82086c23684cf098a10ac34f8af90c961aac5458a9901f61fda0d4c721004103ee07c87af0a821fc41de8a4305e2)) (q (ReplayFast.packedGroup 6 0x245c42088451046043c0fa852f14860bc43e983750652086c11e81ef09e6096c395835f0eae04cc26082ba82cb0bc43e98375105e1f7426f8e22821f1bec3ce8aa90f5e3b8466a8d3d04aa103420387890f0e0b0c16483270a4e17ac0c488150e4a0592069c92d11e6296401383b9009e3b842018c4d0a3a033610883be809f009c52c86fb0f3a07c41b68319148634643e983751b51013619e8a0d069627345248745104e2154434811d07be046c0ab815502a2054c06480cf019604541b682bb148500ee1a3833d141a0d2c4e687450ada01bc3d8803b14b2303405f8a4d0702295201dc347067a28341a589cd0e8a01bc01d88e900732cb401c80cd14a900ee3198347004e1bec3ce834b139a01bc3f5856d190a1a5c19e87b11cfe19440f88403189a0c3c07580dd122e00ec28c85b50b82076201dc79d09be13ac2968a430fa60aa201cc0f9044a1ec45938b2d064634dc6144035869a0d2c19e834700de1ec401a801f004e29244a58a61139a28343cf804f0072295427080f91d8229342bb8c0d03ce00ec069815f135600cc18c81f11cfe23ac02640d38f622c74026403b85de0bf412c802880730d2c1a3801f139a0cf4506804f044a1eb45248027069a01bc05f81e7019a00e447f88f7165a0bbc440886911d6243401d8328817f158c03785f7069a0cf43d88c0d0b8e10e429c853b017e386201cc6a1044a1eb43a787b1019a23fc47b8b2d110221a4486885311d600e4376803b05760c8c33e8a42819b17dc3d88248809f1e7c1a3801f004e1d3c19e8a0d069627344a58a4909ee0d3403787b10e8200545268ee303ce155c02a86fb009e295436b85f70ac6031406689ab0b5e034433c8391097a21047dc807e819b0d2c1a389cd004e01bc3d8803307720c6427c81f1122e307427888f10a7222ac2158cb2818b1cb4375404f881201542ab879f003e138407c80ed1b7a233c4208861114e034406680d3127604742258181098206e41db8252806b13dc1a6834b067a0d1c0378985126a261c4be899f13020b2c0c785450ac615dc23587c913263dfc4c5803503ce013c05ac60f0bb1013e3548409044a3f9c2168b9b0cea23dc1408d090dfe02d458e88eb009e12c201ac34d133e0d1c4c2806f0f620974405831f00e61b2c20084c3018a136408780351c961e5c0158234831f0d344cf8347130a13dc03787eb031e265c7be85d8831f01bc3f58c8505960d344cf879f067a26041a5897d068e261427b87b10bca0c7c374868f0872262c112818f14860bc43e9839f087605ac1428992831f0bf41c9802b0192135c1708675132617dc18885d100fe1d640c745e5869a0d1c405898485970d344cf833d13020d2c4be8347130a13dc03781f1034e079c16583a90bb3202c18f43a98fd61ba4347898b0e3a23a45968fe71852264c3958310859707c41a6899f067a26041a5897d09ee158c2bb846b0f92264c4c5880b063e19247f38b2f0e3908d613d829883cf1d4c52c40a9803e295475189aa811703e4662406f867a0d2c1a6834700de200416589e90ada32142ec8a9d046a02a416383a90b4e022c77b81e6875320044d089e9153a015434b8a2903f20b2c21c857b1d8230ac0d38ad914861b141c94235934228a41d482351d822b622ecc06f10020d3416581f9068e38a40548ef71606173610686da80df0d1c531802700de1ff453045c7869a0cf42d3846308721baa037c20d0fca01bc1c387e288a71704673444d88a6199201bc56d0682171c2e280e9089a1e642768521006e0c622e3c5c501d215b428d44a18942129428c45bf8b7e266c57c801f196d16fe1a68af880433e6c01040918122008202cc059004100f601e80208427084c010459fa04e00822c8c6d30041161e7508020870b0e14010457391ca00822b8cf930041044e08980208ad31b1c01045658aca0082062c0c50041063e0c780208a8f397401040e381c6008229ac6bd004114be2ff80208a5b1734010452b8ce60082004c009004108ae1158020821f043c01045298cba0082292c64f00410ee61dc80208a1314bc010406b80d60082052c0a50041097612e802082930524010405b80b60082283cedb004113e67ea802087570eac01044e58d16008226cd01d0041130e59a802089672e1c010447f9e720082233c6610041118e619802088a73bac010444d8b3e008221fc835004110a6730802088232f2401044059ca60082200cdb100410f1e5d48020874b29bc010439b880200821cccca300410e5e508802083fb07f40104395990e00821c9cc5100410e2e5d6802087132e3c010406780ce0082032c0650041099e1338020850f0a1c010428385060082131c263004109f613e802085c30b84010426d84da0082135c26b00410a3e1478020870f1c3c010437d8e1a0082036c06d004109a6134802086f72ccc01042998532008214bc29700410d4e391802085270a4c010429b853600821a8c70900410d3e38d802083ff07fc01042db85b60082102c20500410b7616e802086830e4c0104333868e2be2198c37d00410c7e57c8ac5068e297400f904e863b169458e88eb09f23942188c7bb0db90b7e1cc8d0685a7033463142cd97660082151cd910fb90a8615e84f485230d3c57c428589be14e2132c265004109de148802084af294c52a84e90ab61eec2fb853c8123) (q (ReplayFast.packedGroup 6 0x23ac40980750cde24143708736806b1ec42b687eb1efa303421c847901a500ae3f5856d190a1a5c3d880bf06960cf427b80270e8a29844d58a0d139a0bc401580350cf608941948879006e2964606855f149a13a41584037924e23ac3ce86330df6386c0b2403589ee1d143d8833d141a00ac17887d3069627344a580270fd615b46428697017e18d42d38a4d14b201543ce86fb006e29547828551006a033c065803909be00ec3ee85a10b62055c23a811d104e20ca01dc925125a2c9c02640398d5a114c28d403789d20ed43568452806b009c37d879d0fa62834524856d023620fc4208b27119a23ac49387dd0b3216842d885210a36322c20184df14aa3c146c485270dfa1ca2015c0ef01f2095a00ac0250662290c1a0820d06de0d1c03787eb017a00ac013874514c226ac3e985af01a200d4642833d0d2e0d2c50689cd05e200dc3a08015149a29642ab8409076500de506879f004e1ec433d8037181a296437d87dd0072249201bc225087229342ab80551d8233bc52a80ef0d5d00d61a3802b0e8a02f4012834113560cc4521820d14c21f4c013836f0a8a158c2bb80a914aa293437a86fb02be29644638755034e179c1a588390d7601544e6402b80de0d341a38025041a0cc45218341017a007c1b7897b017a007c4cf87b1067a0d2c4c0809505e20e7c01585630aee11ac4c9898b016a1a8c105402b817a007c19e8981073e0bc41a58095133e16bc3e9879f130e24d43f58c850d2e00ac125880b10f20c7c4428b1d11d6249c35f835d0fba079c37f86f9075203540f984ae805702f400f899f0c161762012c347069a009436d81e10e9a0242012c03b069a00944cf806f006a02f401b89c3035a0cf4513834b012a1fac2b68c850f6200ac5218371018a182c57d82c7129e2b5c3a48575062103161cf824b164e223c1f282c715f62abc0c3806195ae3b0454d402b869a00944cf833d144e01bc01a80bd0ada02fc1a5803b012a1fac64287b105fa14d4030852d0292113c1df8aed0a3a0c6474a845103e21ba423c8afb1aa61a5442f402580de00d405e856d017e0d2c1a6803b012a1fac6428697067a1ec4015802514860bf429a814900c214b422783bf0902102c28e83191d2a170420181f10dd20e941ce848f018a354c42f8861164e23ac5e08e7f01f2265a062c99b15d203e40b38e39178102fe2f9814680c301bc3d8814905fa15b431a80c4804b00ac037834b069a00ec04a8035017a00dc2b6833d004a18d4305848f05e20e7c4058a97133626fc02a855101f230fc0d68c54804b00ec405803b069a0cf4037834b006a02f42b680370056013c4c089a7035a283c4a187ab06e61f4c04a87eb190a1a5c3d88a230d7e061c50f8a130e021e743198551085a02fc1ce83a10746018408184df02a60bdc08782f9004a0452081c10301920c3c08f81d3108a12fc41c8c3b0a31040e28d8c99097d018618b821103fe0efc7e5402585de1544081831911ba032440a811f00c210340fa80251089054e3d5882f048223dc2f082d90cdd040e2a882ef06b20c64064811f107e2104466884f099205642d085ee817f10b42a881ad0f56040c61e80bf043e088c177878b021e045416283e51126210c431811f162e095208ac42d0aa218cc1928627081a348a087cdf30239040e2a888ff11fa225441388ab07ca04742238449058a0b0407bc0f7080e12b205fc42d0aa218cc3d58c3d0cde087c111810306b60d740998135017d040e0d688871106210c431888f1bba04741f282c5020502fe37183d519ba07d4691404f86e61f4c29180950fd632143d882f1073e202c125887910fa221442c835b06ba013c05f8f7d181a079205fc7eb021e1ba44b589bf017e2ba2087cec112a226c454980bf8262253c61482c505821b8c09b404f93361afc0c3899703aa262a015c03b00de00d405e80370ada0d341a5833d0f621fac027802b148607440238f7d181a02fc069c80b03c9011e3e987eb0ada321434b834d06960cf402384390af611e4304874f207e264c536895d143626dc5478acf044a0bc41cf824b00aa11cc3198879185623fc3388885058a0b041ad835d0dc604c409b40478fd615b464287b10dd217d43a485f709d21154228807f16f60484023402b809e00ec03787eb006a02f42b68c85006e0d341a5833d0f620bf40a4802b0dd20cac1e683cb0bea17dc274831116f6334427a402b85fa1a5c21c857b08f2182481f802b132629b44ae8a1b151e2b3c11284d708e618cc1c288ff0ce21cac3f981b3048d013e0378035017a15b43d886350b4e013c17e80c58a6a14bc22783bf1d29013e0378035017a15b4305803b0fd632141a6833d068e1ec42fa87490bee15d424e80c50bee13a46b787f90d5a2dec0cc83d3020a0ad415780dd072e005a01dc06f0fd600d405e856d190a0d3419e83470f62298401d804f14aa1d242fb84e9093a03143cd404f868e1d141a589cd00de00ec31a8a4d00aa15b42d3803713560cf45068a490fd6321434b80f90aa2034c41f884d10be249408e83df0236055c0aa815102a60324065804f0229034e037803b0c6a148c21b8347149a1d142a8833d141a03e43d780270ada169c52c86fb0696273402a80371356252c52487eb190a1a5c3d88b271106233402688f31222034c0648317061e03ac06e811b0912) (ReplayFast.packedGroup 6 0x9ec055847b09063bfc2eb4031868a297c018879f15fe083439c84b3101e16fa018c031068a149452f8af9101608da018c64b068a059c09d8a5f16e20cec512896f14fa090452182f104960e7c43c887d164e221458e892710462164447803106de0d04185820d02462bfc40685af10161f4c3ee8f6917960d6c37a86df026a04c4099828d090e124406b80df07ca054427f85050a8a138456a844501fe308c48d86411add037e3d682bf05820b14254824d026e18ec7ef8b4681af08943d6864b12de29f4005801d1a82035c12782c1058a12a409b863b168d035e34b8b211fbd00c619d8a25068a297c5b882411486092c43c8885073e0bc40d3834901ae118c3cb8d9b01be2bfc40589230fa62be41ad807304b619a4018829881bf12cc1e381eb038e049206bc33b144a0d1452f8b710482290c1258879110a0e7c178834901be038406b812306e2085c12d835b0fa608de2b98afe842f069c10b8663046e020c1c44241834e0d2419d82fd06620e4c0718fa501ae1904134843f042e399c11b423d85e21c9c1af83ad19b9025e0b584b509be13842158096846b08345de415d900204ec32d8f8f0a8212e41ee815d0c32122c2c884cb184508ae5128a43073e200409d83dd15322794406815d0872075404bc09715a90576326815d0c3237ec397417d82fa048a111c80d14bd087e3ff80d315fd085e6cd8fcd195e246a10ac5610be201fa105c7dd17c23fba104c4190acd07ee19b8a2483f3069c2ef41e786fa15c20f2ca990d562be20f0c2b30de5076600a8a990d522baa0e9c5bd024507462e08bee838f107410a415386b60d74130813502a506e62da8b84836b00543b687690a2616720d8c5f106c504860c68121076a042a0c7c6d10c421cf20c4c0151845061e00a8a5e8307007c52f4181802a059e4008a5e81d303a4091416589d2157476a40cd883209bc06640ff8f760c0407f82eb0bfa005a0abc01513c9055632d813a82a70a2c436414b8b8a048a0a4c8eb163a169418e84fd03ea0e320a3c1c7024504ee00a8b00824700544e0411f8da200f208ac2ff1e7501d62758074821f167c115801b81ca0374075801b2081040e27485ac81e7122425d407985b601e206ac7970cd1024604883170a39034e1048586819f23ac58e8d8105a612c2066c16f04890316317862b0be2160204dc09b098d030e07585710f2e118a05fc30101ba118a054c2650525014e0298476812b32d449d40618dfe103c2d58dff0cb100d6152813680671a8c6fa402780320182012c64704d61bca011c1a703d619a200ac347002a00d401381fb006a00540138803006a00540138745004a02f404a87e3070e1f945318023006624242eb81f9194a162c3f982bd0e9e13d41a589cd0b1a085c52c834d067a0c3c0548dd70932030a01ac025006a02f2054ca0d1432007c4c04023868e008c01280bc8047008c01ac015101a00d400f8015069a267c25981b4806b007c10680351a7d008e012834d14a60d2c4e680a9067a07c40d38a0d03ce03145308023118e2c8c0128a530f4200540138745012a161c37a8d2f0185008e0128a53069a069c0f387a1141a00540138745012a03343d885870fca0e1c09d85d3018616344d58023017d0336013880314c503162378014815300540138745004a294c04a834b069a0e4c19e8a4306321e4c3cc80a903ce07ec50682f1139a02fc061c7a10fca1f8c2cc83870ba626ac0688d1f149a33840a540bf804e1a9c2aa87c90fca1f8c1c3813b0ba6162c4d580d1035e347c526850f0c66089414a8a5508ae1d2c077906e81530054013809508de085c5304095841a07ea012c015004a02a41068747012902a60548025002a0d1c013880914c2161c1c38bfc816b2624037851e81531f940128015068e02560fd8026804b005440080251da60094400820d0ad1013607582111cbd009602682ff06020d3401c8025041a161c3f289090b760e1c0074091842207fc1df4075866214d429683be80b7069c0c1404d900207e402d8025869a009400a834b067a025403a80c3030e013203ace6f002901be1dc80cd0631018600b800f0071016e10685870fca24242dd804f870e2402026c80d144e01844cf40478f3a195a01cc01b123900d64068014804b005440680248057097c28d4025869a00944cf86b500550096106834b004a016a015c9e7004b08ec40081f9002a048c4078afb041a1f943f183870361005603787b1068e00941b78331041a0d04521834d002a13dc2b6833d06960c2c18a80bf0056025401a86350c16169c01c8047144e267c57d82c7129e2b5c50b84e90b821ab40078e94808f123c178839f1016266c54b81ad00aa011c2fa80f90aa2315a023c4e9076a1ab42e08d5a80730d0439a880b1af100d6037801506960d341a3802506de08341a0833114860c2c18a802b067a15b43f58035134e1cd4027880b008e3df44df403580de00541a5834d068e00941b7820d06820cc4521830b062a00ac04a833d0ada00d4513899f035a031201ac06f0f6200541a5834d068e00941b7820d06820cc4521830b062a00ac04a87eb0ada321434b833d006a011c02789811286283c50f848f035a1e743a7818714261c0401c84030a4212fc01dcd870c260e1201cc42d0aa218cc3d5844707f2348c45288a701e607cc0fa8627165a))))) (q (q (q (ReplayFast.packedGroup 6 0x58c02b8287016100b600a80c7050e0324058804915fe2b5451280c1005a057a0b1c26907c103ce7d487930aa6129c159868105ce19b204bcaff15aa03043e681e881131dac0cd80890b16163404b84d10c42135c30e80f302071d1c1f840f3811a0ae41698233033215fc29e85e8812f066c00a821e81131dac0cd80d3064e08cc041808905720cb40798d75039a134418589010916025c34840f381a61dac196876707e218841a281cd09b6058c081810b07c60d4400780fb01e50cb62ee85d51aea18841f843278ece0d4400c42cf94fa25bc5758a9913ca0924060419b81a6095412f82cf064e325c3b582bf02760a342c586131e3a08cc0cd85d4865703ec25d432784be095405382a5057d0b3e12f82cf0c8a325a167c49504be095415982bf02760a342c5823300320d44379419b85fe081c28686b28327066c0c942078afe324a081c103059e081a182c4fb06090016274855b04a6016c00283a6864b019c0bc432380ce05f218ec4fb09350c562168551088d0c4e0e98b8486231544632430989d2128423442cf83360b3a183c13d0a0d0be63cd8fc306cd0bde24582af027613cc02d843685db06641d342a182760a8416141cf86a216420a7c14f039d07360a785da82e7053c0e64071829e01c2091c173024505e60bc812282f705ec091417782ee048a175c341024506f60de8122838b071409142e18b96048a16dc5c902450b662dc8122837706ec091406780ce048a036c06d0245039e073812282db05b409141c38386048a06dc0db02450b5e2e78122827f04fc091416382c6048a0b4c169024504e609c8122827b04f409142d38fd60f6a167c7eb0c090b2e3f5846485931fac303413b8fe604ea161c7f702750afe3fa813a856b1fe409d42b18bf604ea157c58902750aae1e5813a85530f3409d42a5878604ea146c3c102750a2e1e7813a850b0f4409d42838bfa04ea140c59b027509f61de813a84d71d0c09d42618e7604ea12fc4b9027509663f7813a84af1fc409d42558a8204ea129c7bb0275093e3de813a800b15745a740038006001201bc699006d01463d78050849b007c42b424b802a0d52124c7a10cf1091e3ce839081db1524076415d802a0572122c7af061109063d08bd0846f00542a34235802a1422009c79f002508ae3cf86b880c31e7c03042238f4a1b220f4c54b1d4505d60f4817482530dc40944045808a01da019c7ab006505c61f9817082df05bc22642178f261baa04cc801013107e6183852c820311b408041e7882a0e0a0f2c015203d078e31f81e683a300547c741c98d82105a03ac2fd00e901660398058838f005481a4031802a00c20cac0a3065905063858fc8825b005454c412b8b621b32094c3a3078903fe00a896e81cb170401340e38be604ea070c5b5004d03560d4837d004d030600a899c812f14fc21b406b80d62be40f286a103f101ae34b85250ace10647ef405b8bee04ea01dc47b09061752018c33b144a2dc41a2816714be04ec0188ac701ca025c035836f066208345218aff05e20e7c3e9805b15d608d43ce856f148a2be47c7803b0182308c2e0815d0a36137c0b540c1944a290c1cf82f10e7605743798bf904b61f5a01dc78f1772170401d8c2280b701ac1068aff0662290c3e9834514be0cec512839f06260c2c1b7809700622b1c0b3813b06922dc430b805b0f2a18fc4068c230ade074202dc6650ae219a402d841901820b3c2f1826b077d0306178812517f21cec43c86f3110a309a035c09700622b1c072856500d6069c23180c10c2e0352035c031158e0394035856f01be03842e18afe81c30d1452f8f69068a059c09d809700622b1c03580e50ade037c2e08c2315d601bc52f834906763e3c070879705de1e4c6cd82fd009a08aa070c73b0ade039403780e306323a542688385072a1e3c13e86f280df1e6403740df8a363464037406b868a297c5de803100d62b1a04bc031158e039404b834514be035e04e8bbc818302fc211891a813b0834035409789d615bc2da851a8063025c018820d014a078c1a28a5f006208340944031812e0d140b3813b0062290c17e833101822be47c7809d01ae0b5c208843f01c6051206bc5f305c2072426b807f0c5604ac2c780b1050e0daa060c0d715fd028609d8af90cb63e3a04ec34504462bfa018caff09ee00c47dd8aeb068a059c09d8a5f16e20cec51283570141025e27b80311f762bac1a281670276297c5b8833b144a0274198820d046a290c57f8a45012e057457c409d89ee00c47dd8aeb068a059c09d8a5f16e20cec512809d1486161c57f80a1812e291457c8aff101a057204ec0a1061a40d418b834502ce04ec07080ff05060dac1b280c105ae027c04e812d01be0d140b3803114be0d2406b880d0af204da07fc34502ce04ec050903501c20a5c13280ff06c22bfc0188a5f0692035c57c880d037e292c09bcaf9010204ec26b85910eda144c25c40ff85ae021c0a0841081c30284186827d06d60d940ca81fd15f2035c06fc36115fd035e1a2880b14bd02861a281670276035c0508fa507250286134843f059a0a6405082d681af13dc0188fbb15d60d140b3813b14be2dc419d8a251486035c04b858715fd025e1cf82f10fa6203404b40d7868a297c19d80d702ba12cc5de40d7868a297c2c3806881570a6c69c82ab05da) (ReplayFast.packedGroup 6 0x23f441388ab01ed03862b584d101ca038207bc0550aa210b418a811d01ee1122083c24f020e0afa013c01515f202b456a80c1035a009c1ce828505160f94043888f09ae2cb4083872b04c2095c0198a990ad6038622180e10c49041e1458285010e135c0de80e30215009e00a8af9015a2b5412780c1035a001c15f872b04c2009c47f882710d2041c54c82c301cb038c0728172820f01542a88c15024d009e3418ad5049e2be40608007006619c454c821b0ad6134419a802701ba346c08382b100fd009e2b581b9004e02dc2e0852083fb005457c824f0142097c18e82bf050a0a2c0fe8137010d092e18d803104950b860c380bd058f007c120c0310181073e25e807e832705743d081d9025a10247db804682e7142c268819102e6038c04f81bd04c2058c05b834f095502b602d800509d2156c22181c502c616d40c98629015a05ca0e2c261002d06f60e781b302c5060e0ab8031030e0b840c182c7017a052c060800701d20bac06f80c700de15ac31181bd038a07dc12042e185c20ba2163c15d030602f40a5818701d20bac00a80df1a9a02d44ce8af91dea15ac0f884030d4e0b1c32a882915310ba66a587e4859f095417b42b9860a046a15bc281037d0aae158839a855309c41f842a784e20b0a139c27d058509a61f8861b0ed1066e15a8365058609cc12a419985fa066a063c0e90332052c05a856b018d089e6ba82fd0336089c1cd808703860fc20cbc2b5057e094c0cb42598f360afc130848c80d30e740344241810e07f40da42278552089a0cdc2ab0335089e559813906cd00be14b8293005e01c2104c4d50ed1046e12a827103bd01a6198811a80731b04104400f80b60b0a003c1d5002a2bfc40682fd03aa005417d8801000e043417f830100720f7400f80bd0f261e5c2da85c1001e01a400882610de60afc09d82671f09075600f80bd013b005404e415d802a2baa003c2fd0482290c00a801f017a043417f83010072006c4c4841b08063b343cc8ee5003a0bec17e82ef15fe29f44b78a2515d62a644068f690fa60e7c3ce855b02ba2b5434d8633187e07541538a3110f2089c27388eb000e011a120c20d0fc9078612a82af03c213ca105c4bb002e10da0efc25f057d066e13283648237046c2cf419981d20bac0a580de823710fc00d40c788fa05f2044c00b20e5021628b8eaa805b1dec3be80bd0812090200bc05b04a604ea009c05b04a6104a008c1d1002a00440b38013007d00462c58011056a04ec00a85b5158e162c12c801700260d1414340178062060a009c0d3002a2bfc008802d0112005c05e82690f3e279419b8a2503a21bd42cc858b0b1e0b6415a84110f9a004a024c61503321b4200bc39d07d20fac1f38049054a09f4138828d01a6005457f804909a20d1419b8089002a02f425280d306a2005c16c82150182289456a8a4306ea061200bc5dd0032005c0338405029a0c5c091404981121344024821503a100fe1a2803f011202f201fc07302aa00b437a8599002a03045758a99183e102447888c909fe0344063402d86a2129400a8c23011202f408d8085082a034c1a281550b32005429986970b16163416c802d0a6e2bfc04b803f07ea10ac06089e515d62a642a180d1048e01540778d6a82ab005455580c0812f005457f8a7d12de03044f28aeb1532091c20480551eb900b6069834502aa022405e802d012d055608d80850a660044252825503be0cdc0cd8155001e03ec00c801707fe13ca0efc25502360214299801105ee0afc197819a8237004426884fb023502161a180890022129419b81df0e0a11b410f80490a6e12ec26780fb0b1a081c04241df868a0d0c04480bd0022166406980150c8a1dac25e8aff03130054167411b8c8a1daa044c351023502160428088823712942da81888023129400a86e70022040e2da8c2280231b9c2528015184602f417482b9068a0d0c3ad87590b3200542c5858d05b229f44b780c113ca0344008825f03be012403f82150a6e151454c805500e6076457582470812210445384471b06046a008c2b90686005405e89e5066e289416c858f0b160ba43cf875b0dea1664008854500fe0fb41f586d104d60adc3e683690027290c1ba820a80230b6405e82b9068a03040688343002a279419b8a250b1a163c2c582e90eb61d7437386f50b32004416582bd056e040c1f6836914860dd47f7801310f1004611287ad0182034400a826b0da201fc185821515aa03e40af88c1164e2f04194839d1bc20042185c2250f5a2a6421c858100aa094c161854304fa03bc52182f119dd0ba606982e3802a2bfa15cc0310dce129415c4013963a249c00942b982c616d405e8183802a060c0604287802a0ad409d828d04e2094c36884d70b0201fa138c2a5051a021a134c6cf09a20b8a10fc15504aa0caa0ccc26b0569058e0138ce68217093c09d4049817a042c1bc82fd005a120c1388b9905d21b441dd84d70592012403f410b868a034c06380978dea005457f8a4306ea025a063c4a5002a0b6446b4081802a2b542a580c080af020c04082d30b2901261a280150b02187430f84a501a60de417e802d09061b9c5cc82e90f4e17741f481690ed61184058402d894a0de41a282fd066e034c00a8c230b16163c2c685b505b232341b5857d017a0fa41f583bb09ae01fc0858581005a)) (q (ReplayFast.packedGroup 6 0x15642aa854f15322b1c56a8ebd01e203a40268253062614741dc8d9b03a202dc12c826101c103b63ce84090291032e03d815d03b21a7407840b99aea0b741cd82d10272056c05c81228177005457f810700f61d1c4848beb01fa0cdc0698b11002a00140ae809d184609040768af9144a044c7dd858b0d4e155468f8a9901960954161839d04e2023c05d883f10822c9c58e8d8105bd02ee0688555035e0b5408c8ad501de02ea065c22505420a54065410780f6040e1a1815681ff095424582af099d03de2c582a081e3097c32282b881db35d407e8f870fc9039624181cc81c30a9413880a70411037e12a857f0f35032e1298ad4817709542778283086a150a05cc06d123501ee120807b03aa061a050c25503bd01ee1718187101a0012013c01514490016002807b004d02463b08ad480f71a2400a8079814a2c42007c253001d014603383250097050c0be40498f3a03442d7855708120a8a002c0050686009a01bc1471aea0fc2016c255055e0afa014c39d04fa40a461f400580f6009c00281fa803b17040814005848201ec57f89e5005a0074013815d0e8e014452182f1000a00a437a86fb1dea012432287ad044a012c19484d104ea21f2014c005004e014452187d306ea0bc43a389e502ba1e7401b80490c661eb4112869d009600a4194856b09be21e447589270ca238943ee4049804e2be4322825f01420ae409b827104d20ad201bc005004e014452182f113ca057402487ad044a012c194856b006e21e2002c0ef01f2001456a404b953210e4760801315a901264f2815d0d4e009c0288a430fa60dd41788747063604343ce896f14fa13dc0248ad501f21ebc05c843d0ad601346cd80e1155202443ee85990b4216c424280df0ebe032418b804b03ea02ec072883f00f221e4442835d06be0e7412d81ef045e032a03cc7af01f230fc194839d047e045c0d0807881cb0bc4593888306520bd41af40bb826612bc44c8d88809703e4353879d1dc2335469e878704f205c444f804b086202ec41f885f022e22e40d1833e81771ebc07c8b27119a1bf43a840918f3a03846cd810d0636012456a87af01f2014452187d306ea0bc43a38a7d124a24b45938883104e30fc194839d043602440f881f5047e0c6406480dd2102045c24481ef0356096c69982ba81231d1c353805114861f4c3ce8ee119aa100c31880910632420405d81ef04b6098c1af86d1025e0fc41cd82b1033d03866cd810d0636012456a87af01f2014452187d306ea0bc43a388e911da2c9c4958c3f06521f741ce821b0b32121406f875f062e07bc13180cb8da201e205cc027021a0c6c0248ad50f5e03e412a874f00a2290c3e9837505e21d1c4f2815d0f3a29f454c86d900aa039405c81f103ea10dc06587dd01c220fc5938329043613143cb857f21020c62024c55b009217042da8c23055e005a065c92d104e2494593805501f21ebc188855107be032c15d40b98f3a1a9c554805505e225bc53e8ee119aa34f42018407081a1e1c25780b90b32168405a828907aa032456a80f11056210418840b9895e1e1c3bd87d306ea0bc43ce87dd05ca2494495887910c2220c602825102a608f419080cb0171039618d810d11e623b4413892b0fba16640708ad50ab60122070c0f9062215441bf407b868e009a024c05b000a0484314402d803a00544f28fbb15fe2b1c120810d0b5e009c0ae8747066e28940288a4305e200b437a86fb1dea191402484d10eda1da427d872b04d630a436888ff07e2220463c4049804e19140c48137097a09c40da86d107e100b63e98375158e034408685af03d21f7456a892b00b62314476802d15f203842b084d100f601fc3128271009103865638a9902aa36d2016cad500b6094c115802d153101463a3827d05fa0664368811f07e20aac0cd401d804e051c6ba80c7004e007400a81fa803b09040138d75028e005405e8aff015a290c17887d300a2016c04c801d15f219141f8827109ae04dc008862a8133016c129802d8ac201ec153401d802a27940ae8aff0482009c05e80ad14860bc43e9805100b6094c4b78a7d028e2a6404c82c30e9e009c05680bd1aea051c0ae839d054a09c41cd8067003a05f419280db062e05341e4829a803b023c2ab86a70df604342cc861d005a091c058887900be0074156409980fe18a425e8599049101464f28fbb004e35d40a3815d15aa03e4270802900a2026457c80a10c8a04dc154405189c203e4014825512de29f46ba8147087a01441ce83f107360ac4161405189c203e4014854b187e28c443f824d0c6e22b402840ad84fa089a04cc6a715aa152c4b7810d1532160402a840901da233c453893b089617840e7407987e20e6c158862880d30ce40724027804e08ec0348015204501a601882e1030e009c11d80690a4608e404c899c80d30c6c01882e1030e009c00a80ad133a2b5400380e510160a440298a9901c20d4403c4053835a0ddc07c801512de08ec2a880691486253c17887d3073e30fc43c887f110a211c094835b023a0a7402940698aa203e408780690b3e10b4064873320dd039617580e90469009e0ab802705c202b600a85cd15fd009e0c1818706ee202c1258183030e00c406081ad01fe0b840ae8015144a2be40568ad503fa18cc083872b04c2038434e8a99004e00cc16082c511fe) (q (ReplayFast.packedGroup 6 0x91c25e8841114e1db460583111966144c04d889708650036521804d06ea16bc01480010faa05743d08801030e0054120800d03d21f740248ad5124a2a640fd8b270002001440081871fde01dc017c7fd063d003612080d1002a25bc53e80011002061c3a38a43009a0dd42d787d90052057437a86fb0df21bfc77a8645066e015c51287a900be20fc426885f005e221c43d88f9180a2f4c53d803500de003410e81551172357c0b0402f802a09041ba8a7d000220040c38747066e289402f88c102be2b542d780d1109a366447482f1076219143ea86e506ba096c09a8293005e09fc0f884cb11be064c3b485ed008a1cac111405f85e200041d887a90faa2c9c4418c0514f608740a9404d800220040c38047802a1d1c57f80fd02fe1f9201fc21101ce0c6201ac4d10ed21db43958c2909f500160008005030100ae3af80eb005500161a280048033023401e4005809a0cdc00c8001006a00fc00a874715f2191400284d100ae16d42e080110ed200bc3778c22807f00d401380190ad6019c014815d0c06005403a8af90c8a001426885b50b82004462e876918460b3434b84fb0e561bbc840863318520a4c28e88f703e2100c4758046806b01ec03340198002019c3e68029047613dc00a82410e8e013454c8337144a01ec57c864500be290c02b837500c62b5475e855b003216d42e0803f184600bc0c7826707e20b4c01a82ec80c70ec417880550aa203e40458c3f10f221fc442884706ba054408e405f802a019c3a3804d00f62be432280290476017c2da85c1007e308c136852900c600ba02fc53505fa01d400a80670e8e0cdc512807b15f22a6412080290476017c00c80dd21020c5c56a8ec1042603cc103407b8ffa0002037cd9900fa06ac0494067802a2bfc1c786da80bf1d1c05a847d00de1914014823b05fa14d40fb805f084e0a5c24b82650da2047c058808c80c7135c289876c809b1d1c0a380c6800b1d1c2b5804d000a1914285875f0da2072c0ff826304ee0a4c1a7807080c3000408181668077006c48b40358002067430982d3057a1642014c0011002040c0c340198ab60c2423481110996070436880a7036900160a3814b0a15000e07482d7084202d2000c00501762024083824100f6005405d800502ba2be4065803b00022b1c01480a100f6005457c87470c8a057400280bb0482041c065803b00022b1c01483f1035e0cdc013896f047604341ee86330f5a0894001806f077200640a7808f0106027c01a8a4305fa10440cb853507260964395891b028a07c41298c2901660e9456a88ff11ee121c2a780f91d82209c44088eb1bba0ca402382f3113100d63ce835706ea1f4c01a8405075e0eb40f8807d045a2fdc627890b10be1be45968737185100660c6818b00c20f8c3c981c7046d000e00a9081062e000c21f8a4280070054840842903ae032411281af0b5225bc53e810d0f3a0dd43e9806718521cac15a85e10322053c04f806303660a6c00c86f500061f7456a89250a9e03e412240678fa60dd43ce88ff11ee2154434892702b204ac37687dd0df212ba014c1af0b52005457c8337004e19144b787470f3a1f641ce827d054a09c41468a43011e0dd43e9806300de00d412a825f00ce1bd40e887dd124a04ec593828300522b52033c1b3015e1644051829b06f6039422e403585e22fe443c887d110a21641ad835d18521b8c098803480c7023c00a896f14fa032484081d705fe07fc214806304be06cc61184eb01bd018e17887d306ea1e741128bf910f221f44278927104604ac3768062800300ec083824100f6005457c8337004e032c322896f14fa04343a380bb000a057468f821915322b54078825300020fc400181d100c2053c26a809f0ed20a6c13081c7092603d2030c1910585000e12982830585000611287ad0432347c2aa879d073a09f452183750fa60bc45fc816b096a03b443c887d09c610bc00081f311d6249c42c889f00c2000c13c403b80f6005457c83370c8a041c11d8241021a1d1c01d8ac701d201bc03383f10376070c043826b02261da43b380e10a26117c22d851c80cf03a403d87470112045c0e981d08077005457c80b700f60cdc01381070196191411d8241021a1d1c05d800502ba169401d83f10376070c043826b00ce044c3b480ad097a03c40c44113856a07442c58593057e05ec3c9828f046d02b603d801515f20cdc01387ad02ba001405d8241020e032c05b803b0e8e19141f881bb0386021c13582b50bc206842d280ad14861da43b384bd0c22238c466811312762b52033c015062e33940b6826304ed00ee27b80ad0c8a1d1c3ec827107d6019c090803b022e048c2c781d0824309c4033839d015a290c17887d30c8a00544b78a7d0e8e0c3c18b8ce5021e09dc0eb81d103da03b412a825f08e204ea076c79d044a2fe40b5887910fa03b46c0885907ed038603d800501e2048416b84da811301ec3a380e900de0ee405686450482043400a8005054a09c414683eb022e019c1bd812303a6101414b82610de2053418680e101121e6c1298582824301ec3a380e90142045e13883eb0645044e12982f101761f4c083823b002a05743ce8633044a144c22f891309be1d2a01dc271051a0fac033837b007605f2087c6450e8e0c5c14d806702da0aa205bc07b04821d1c00a80050a8a) (ReplayFast.packedGroup 6 0x13e2f0805b15aa02540af404b83961b441388281056900b600b800b002228944ce8aff04aa001456380970906038c6c9813b058640d4140839d04fa0a941388a43020a0dd40c28ad509de150c06f827b07fa01943a3839b04ed005e00580110686095400280970146013c02582db18460abc037802d002e05d414682328097002c0088d75010e051c03a80050162016c2c0862f032a012c0bc40b1812e002c00882550146051c056404f801600441a1804e814735d40a380e305b20b0c3158271014605e40be830f07ad02b6008800b04aa04ec161862b055e09c42668c228023059c010801080f31a2403c401180222bfa055c0b100de168c05040a784aa16dc0718629056e04ea050c2af01fe0acc072403586c20bf476385b7006902361a9862c810f0954002809705fa09f400782f881030c0406d80d8809f02446ba814704aa025c02782ff016e0f5c07182d9064a0a9a027c0a100c2024404b80c900da02040598255009e0fec6c980fa80eb025c12f808d00ea134404380a7043d01460a38629006f35d40a382b100a20e6c138803681271344322803d0ed901d612a809704be082a005c075012600840054093818e01d2042c2c714bd01d657f80932125008e0f28074801708340498005012e032c0648023019e1f94056849f010a109414c838b00ea002c055409b840a026a058c097070e0782037c2cf012203fa027c097098a370425d4005802a001201ac353009d00160028aff0192025c06580bb00ae032c10680bf0fce0fec28b838a800b1f64002400d806a0a42002c015000a03c419d82fb0302003419c8a5f15f20bec0068fa9012e0324407800901aa01bc03b403b81d600ea037c0b100dd01de03b816300c2015a01dc0dd007503c619b800480031ac4000403980720002076c1c90001039e0f1800081ab035400040e582820002035c06b0001030e0618000817f02fc00040e182ca0002066c0cd0001037e08a80008047008c00040d988c60002067c1db0001032e0f580008193069c00040c789ca0002010c0210001031630b800080b3016400040bb8ae2000205cc47f000102de0b78000816b036400040b382020002058c231000102be1378000815b0c0c00040a783ce0002050c1b70001027e35b800081370a7c000409788da0002049c525000102462818000811f20ec000408d882a0002045c203000102267aa8000810f077400040839ace0002040c25d000101fe25b800080fb0eac000407b979a000203bc41f000101d6233800080e7159c000406f94ce0002036c6670001019e360800080c7107400040618352000202fc42300010176332800080af19a4000404d8cd60002024c6410001011631f800080831cc4000403d80e6000201ac6c3000100be02e80008053106400040058482001457f400d80020954236841504be12ec29f879b086e13b40d2400981c616d4275873e800b04340028a5f000e00040c08255034e003411b908101d6002408a400d8002069c12a846d0a62083c295847f04ba058c2758d93022a0fea002c59700221d1c11d800d15f2202400081a7000a4204075800905fe037a008c0010a4a0802002c001048602fc231891b01863b342da8616800700040748243017e118c48d81e31d9a000c002400d800211b420a825504be046c26784bb0276020c17383051e3a10dc14185b2800b074c6114001802a0014006800115fe200c0698af8801b00143ff8000800b001405e8031002a00a40008801030e00340a38d7500220bf40f2802f05b60b64611826d03f20c1c28380b9038e05a413b402f82fa05dc036813d027e07e448d4011933a00044008187001a051c52183b105e200bc01a801103a200f4268862b042a024201ec02f006a07440088061009a00040028801030e00340a38155018a12f40204035948601840008801030e0574322803d09a200d43b688ff09f622047f7403d800220040c3800d028e35d432283f100c208ec18d804d02aa010425e87690eda00f428982db05b208a201ec00500020314315803d033a0b22020c99d153201540ae840903b208ec4b78a7d0312112c2d588af114e209c067403d800220040c386450c5606d42fc82d2805f0004017804c801b00540068029944a0424000400d802a2674068804d001a010400881d1005213440d8808115aa057c07c88c111962334413893b023217840d0862a805300340268029133a01040e88011000a03444b78a7d047616bc3ec815d031205540ec8a99012e12f42208247018a21042a6400d801a0134014899d007a000440081870c0605743d080410c8a011426880350ed21db447b869709f623ac319865303e20a4c132826d059501160008801030e19144ce80d112de29f4014823b009a16bc3ec800d02ba1e840c4815503b22a6404b84bd08821024123876d036a13fc43c88410a26047c4638d5f07b20c441ce8b23193619441108efa80830004017c005005d00f617e80d100021ea42d787cd0fb220040c3815d0dea3bd432280451532134401a876911fe23dc47c872b10aa2c74499815f15aa15840248057007a01fc1ce804080af191430186d107d6063c1328c8d0732308a024c0011002061c301862f03421b441f5826506d21f6c6f44045800220040c387d91dea19140ae86fb0dfe1bd44b78a7d047610f42ab80550492)))) (q (q (ReplayFast.packedGroup 5 0x3c460872b073a197a00cc015000a008408180030686000421c899d15323b0456a801304a600640928d750002032401680a300f9006600280011532040c0018ec115aa35d4129805b04e6032400c402180560082008c0050686055c0018001133a2bfc54c8ec101a62c445f58ad5014a094c0084021802a008457f402b800a00ac01780bd0f3e040c1128003000204b406080150d463b045c8858515aa20fc4208253163a341c26f878b0f0e1d2a015c809000a00ac01781030006000421c831f01820054760858515aa085c6ba803d021e0362017c809066600140608001025a040c76084f7002a2b5475e80050006094c00a8001087203243a3803d017e030c0218d9b1236036428a8082803300f4322829305360014000843900260714251808304f60a3400740038032000c40180468033000c17180d30665000e3fe81030ffe009c002801501921d1c57c803d0c8a0a4c14d825b000600645218fef06ea21e444286e4803300143a3803d01921914149803504ca09b400c82cb0c85000e3a380c9002a000401680030946015a015c00102590046002848301ed0006010834715fe00c40028001002200ac01b80bd133a00bc3a7803f148600e43418ad502be23041a18b2713ca0cdc5128225167100fe17e837904fa0cdc0cd804f144900e601b8001013100de3fe802e806b1b441f780a8805f00ac0008035063d00ae00080af005200ac2e0802e805700042b580cd005500be05a8c22800300540188aff00020044017899d158e2b5410c81fa805f202401c8af880471bd402e400195fe00440008809063e1d1c06480670c8a01cc01e80ed005e0a6c0318070800313a4070855d09a603740009035013e424a008c015068a004457f899d000a165c19b8b5b044a1eb401f8ac70f3e35d40648023005a00d45218af905e21ff404c803715aa166416c80f909c2152c062832900ae230c43c403f8ad6052c074808e806f051c01b80510c56117c22c806c806b019c04940119aea2bfc0408011212500b60408797009200fc1ff4011819200f4033807b009a00441fd40178f2e0114480400b8a3e1e4428f89890f2a13ac1df80bb01ce01844804005802a00145638085066e002a008c06304220132005c00500162b1c0088255002e023403c803514be007c4ce802d00960294611809b0155012e046807504aa16dc07182c302762c6414084dd037e18aa016c00b002e004404680910af2029c61180c70141005e00b8a5f000a0b1c56340178062002c0088aff144a00145638097133a005c016804f009601bc2ee84a5093e0192037c005158e002c5128011009e02b2032c0c900ad) (ReplayFast.packedGroup 3 0x90411d902120460064003874d00d2027457f801f0192000c57c800d00a601cc02c804101722b5475e801705062d0c2a18511210900660008186802315ac03f400f8002032401480af0ad6033405a803b1b9e01da001c18100030cdc018802700020d1c0084001802a001400c800300421eb40008439133a2a64007834302ae049411280551d822b54009805b04a602f413980d10aae16bc52182f10fa60dd467780ef0a861e5426f84f10116008c5ea400f800a000454c899d0032000c01087ad08720d0c0ab9031044a01547608ad50026016c12980bd04e61e7c06885570b5e290c1788cef01de150c26f8501050e)) (q (ReplayFast.packedGroup 2 0x5400d8011016a00740054011800a000c00a824100321d3400b800f153200340ab843900262b547608a25049e015403580070806017c18a83bf114a02243cd8b2d01c618c4019872b0215003600b8241002a0064003874d013a2bfc008880b0019005e00a82410032035c3a6400d8002001400a8a990872) (q (ReplayFast.packedGroup 1 0x140008003002a090400c874d002e003c54c800d02ae10e40098ad51d8228941278007019200f40058049001201dc13080248017005c00c82410e9a) (ReplayFast.packedGroup 0 0xc400c801504821d3404e8aff1ed2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478430 : (runProg 6 (evenMask 217) (s2478430,get4 s2478430 0) p2478430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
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
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h60 h64 h90 h92 h122 h125
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478430 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 Z3268 64),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z897,(R Z4012 u22 22),Z897,Z897⟩,(R u101 (R u65 Z1704 65) 101),Z2427⟩,⟨⟨(R u71 Z320 71),Z3579,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1106,Z4099,Z1106,Z1106⟩,(R u101 Z1899 101),Z2626⟩,⟨⟨Z532,Z3813,Z532,Z532⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z4166 u60 60),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2140,(R Z2776 u22 22)⟩,⟨⟨(R u7 Z714 7),Z3943,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u90 Z1533 90),Z2273,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3334,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z922,Z4045,Z922,Z922⟩,Z1756,Z2476⟩,⟨⟨(R u71 Z363 71),Z3645,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1139 7),Z4115,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u101 Z1937 101),Z2654⟩,⟨⟨Z573,Z3866,Z573,Z573⟩,Z1358,(R Z2169 u122 122),Z2798⟩,⟨⟨Z758,Z3959,Z758,Z758⟩,Z1555,Z2339,(R u57 Z2954 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3433,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z974,Z4061,Z974,Z974⟩,Z1825,(R u121 Z2523 121)⟩,⟨⟨(R u65 Z424 65),Z3707,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1187,Z4134,Z1187,Z1187⟩,Z2030,Z2685⟩,⟨⟨Z637,(R Z3902 u22 22),Z637,Z637⟩,(R u92 Z1430 92),Z2221,Z2839⟩,⟨⟨Z794,(R Z3977 u60 60),Z794,Z794⟩,Z1588,Z2366,(R u121 Z3040 121)⟩⟩,⟨⟨⟨Z258,Z3509,Z258,Z258⟩,⟨(R (R Z1046 u5 5) u22 22),Z4077,(R (R Z1046 u5 5) u22 22),(R (R Z1046 u5 5) u22 22)⟩,Z1864,Z2583⟩,⟨⟨(R u90 Z480 90),Z3756,(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z1224,(R Z4150 u60 60),Z1224,Z1224⟩,(R u57 Z2067 57),(R u37 Z2712 37)⟩,⟨⟨Z679,Z3925,Z679,Z679⟩,Z1476,Z2254,Z2892⟩,⟨⟨(R u65 Z840 65),Z3994,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u64 Z1616 64),Z2382,(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 Z3278 64),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z903,(R Z4016 u22 22),Z903,Z903⟩,Z1726,Z2435⟩,⟨⟨(R u71 Z330 71),Z3595,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1113,Z4103,Z1113,Z1113⟩,(R u37 Z1906 37),Z2638⟩,⟨⟨Z543,Z3824,Z543,Z543⟩,(R u121 Z1280 121),Z2145,Z2783⟩,⟨⟨(R u7 Z725 7),Z3947,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u90 Z1537 90),(R u37 Z2291 37),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3375,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z935,Z4049,Z935,Z935⟩,Z1763,(R Z2484 u128 128)⟩,⟨⟨(R u71 Z367 71),Z3654,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1149 7),Z4120,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u101 Z1941 101),Z2663⟩,⟨⟨(R u92 Z589 92),Z3875,(R u92 Z589 92),(R u92 Z589 92)⟩,(R Z1365 u28 28),Z2194,Z2804⟩,⟨⟨Z768,Z3964,Z768,Z768⟩,Z1559,Z2345,(R u57 Z3012 57)⟩⟩,⟨⟨⟨Z141,Z3439,Z141,Z141⟩,⟨Z982,Z4065,Z982,Z982⟩,Z1843,Z2537⟩,⟨⟨Z440,Z3713,Z440,Z440⟩,⟨Z1201,Z4138,Z1201,Z1201⟩,Z2049,Z2689⟩,⟨⟨(R Z647 u69 69),Z3908,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u92 (R u90 Z1434 90) 92),Z2225,Z2855⟩,⟨⟨Z802,Z3982,Z802,Z802⟩,Z1592,Z2370,(R u92 Z3098 92)⟩⟩,⟨⟨⟨Z288,Z3515,Z288,Z288⟩,⟨Z1054,Z4085,Z1054,Z1054⟩,Z1868,(R Z2592 u122 122)⟩,⟨⟨(R u90 Z485 90),Z3775,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1229,Z4154,Z1229,Z1229⟩,(R u121 Z2093 121),(R u101 Z2732 101)⟩,⟨⟨Z687,Z3930,Z687,Z687⟩,(R Z1497 u125 125),Z2259,(R Z2909 u128 128)⟩,⟨⟨(R u65 Z851 65),Z3998,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u92 Z1637 92),Z2394,(R (R Z3210 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z907 90),Z4037,(R u90 Z907 90),(R u90 Z907 90)⟩,Z1732,Z2457⟩,⟨⟨(R u7 Z335 7),Z3615,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1123,Z4107,Z1123,Z1123⟩,(R u37 Z1911 37),Z2644⟩,⟨⟨Z548,Z3832,Z548,Z548⟩,(R u90 Z1320 90),Z2154,Z2790⟩,⟨⟨(R u71 Z740 71),Z3951,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1542,(R u101 Z2313 101),(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3386,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z958,Z4053,Z958,Z958⟩,Z1788,Z2488⟩,⟨⟨Z386,Z3663,Z386,Z386⟩,⟨(R u71 Z1165 71),(R Z4126 u60 60),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u37 (R u7 Z1973 7) 37),Z2676⟩,⟨⟨Z602,Z3881,Z602,Z602⟩,(R u92 Z1373 92),Z2198,Z2813⟩,⟨⟨Z775,Z3968,Z775,Z775⟩,Z1566,Z2349,(R u121 Z3026 121)⟩⟩,⟨⟨⟨Z158,Z3454,Z158,Z158⟩,⟨(R Z994 u28 28),Z4069,(R Z994 u28 28),(R Z994 u28 28)⟩,Z1847,Z2562⟩,⟨⟨Z453,Z3721,Z453,Z453⟩,⟨Z1210,Z4142,Z1210,Z1210⟩,Z2054,Z2693⟩,⟨⟨Z653,Z3915,Z653,Z653⟩,(R u92 Z1439 92),Z2232,(R u64 Z2861 64)⟩,⟨⟨Z807,Z3986,Z807,Z807⟩,Z1598,Z2374,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3546,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1064,Z4089,Z1064,Z1064⟩,(R u37 Z1879 37),Z2616⟩,⟨⟨Z496,Z3782,Z496,Z496⟩,⟨(R u57 Z1248 57),Z4158,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u121 Z2106 121),(R u101 Z2745 101)⟩,⟨⟨Z696,(R Z3934 u60 60),Z696,Z696⟩,Z1503,Z2263,(R u57 Z2915 57)⟩,⟨⟨Z864,(R Z4004 u22 22),Z864,Z864⟩,(R Z1656 u128 128),Z2409,Z3257⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3324,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z913,Z4041,Z913,Z913⟩,Z1752,Z2468⟩,⟨⟨(R u7 Z342 7),Z3632,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1127,(R Z4111 u60 60),Z1127,Z1127⟩,(R u101 Z1933 101),Z2648⟩,⟨⟨(R Z569 u28 28),Z3840,(R Z569 u28 28),(R Z569 u28 28)⟩,(R (R u90 Z1339 90) u122 122),(R Z2164 u122 122),Z2794⟩,⟨⟨(R u71 Z748 71),Z3955,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1546,Z2329,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3405,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,Z4057,Z969,Z969⟩,Z1814,(R u57 Z2499 57)⟩,⟨⟨Z410,Z3670,Z410,Z410⟩,⟨(R u71 Z1172 71),Z4130,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u101 (R u71 Z1999 71) 101),Z2680⟩,⟨⟨Z628,Z3897,Z628,Z628⟩,(R u92 (R u90 Z1422 90) 92),Z2217,Z2833⟩,⟨⟨Z782,Z3973,Z782,Z782⟩,Z1581,Z2359,(R u121 Z3036 121)⟩⟩,⟨⟨⟨Z185,Z3483,Z185,Z185⟩,⟨Z1019,Z4073,Z1019,Z1019⟩,Z1855,Z2566⟩,⟨⟨Z470,Z3750,Z470,Z470⟩,⟨Z1220,Z4146,Z1220,Z1220⟩,Z2058,Z2699⟩,⟨⟨Z675,Z3921,Z675,Z675⟩,Z1459,Z2241,Z2886⟩,⟨⟨(R u1 Z814 1),Z3990,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1604,Z2378,Z3158⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3574,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1073 u69 69),Z4094,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u101 Z1891 101),Z2620⟩,⟨⟨Z503,Z3787,Z503,Z503⟩,⟨(R u57 Z1254 57),(R Z4162 u60 60),(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2126,Z2758⟩,⟨⟨Z702,Z3938,Z702,Z702⟩,(R u90 Z1527 90),Z2267,(R u57 Z2919 57)⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z4008 u22 22),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,(R u37 (R u1 Z1678 1) 37),Z2415,(R (R Z3261 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u64 Z3272 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u90 Z899 90),(R Z4013 u22 22),(R u90 Z899 90),(R u90 Z899 90)⟩,Z1712,Z2430⟩,⟨⟨(R u71 Z321 71),Z3589,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1108,Z4100,Z1108,Z1108⟩,(R u101 Z1901 101),Z2629⟩,⟨⟨Z535,Z3816,Z535,Z535⟩,⟨(R u121 Z1274 121),Z4167,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2141,(R Z2777 u22 22)⟩,⟨⟨(R u7 Z716 7),Z3944,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1534,Z2274,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3335,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z924,Z4046,Z924,Z924⟩,Z1758,Z2479⟩,⟨⟨(R u71 Z364 71),Z3651,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1141 7),Z4116,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u101 Z1938 101),Z2657⟩,⟨⟨Z583,Z3868,Z583,Z583⟩,(R Z1362 u28 28),Z2170,Z2799⟩,⟨⟨Z759,Z3960,Z759,Z759⟩,Z1556,Z2340,Z2999⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3434,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,(R Z4062 u60 60),Z976,Z976⟩,Z1828,(R u121 Z2525 121)⟩,⟨⟨(R u65 Z427 65),Z3708,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1189,Z4135,Z1189,Z1189⟩,Z2033,Z2686⟩,⟨⟨Z641,Z3905,Z641,Z641⟩,(R u92 (R u90 Z1431 90) 92),Z2222,Z2841⟩,⟨⟨Z798,Z3978,Z798,Z798⟩,Z1589,Z2367,(R u121 Z3041 121)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z3510,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,⟨Z1050,Z4078,Z1050,Z1050⟩,Z1865,(R Z2588 u122 122)⟩,⟨⟨Z481,Z3758,Z481,Z481⟩,⟨Z1226,Z4151,Z1226,Z1226⟩,(R u57 Z2070 57),(R u37 Z2716 37)⟩,⟨⟨Z682,Z3926,Z682,Z682⟩,Z1487,Z2255,Z2895⟩,⟨⟨(R u65 Z843 65),Z3995,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u64 Z1626 64),Z2383,(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 Z3279 64),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u90 Z904 90),Z4034,(R u90 Z904 90),(R u90 Z904 90)⟩,Z1727,(R u64 Z2438 64)⟩,⟨⟨(R u71 Z331 71),Z3610,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1115,Z4104,Z1115,Z1115⟩,(R u37 Z1908 37),Z2641⟩,⟨⟨Z544,Z3825,Z544,Z544⟩,(R u92 (R u90 Z1315 90) 92),Z2147,Z2784⟩,⟨⟨(R u71 Z733 71),Z3948,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u90 Z1538 90),(R u101 Z2304 101),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3382,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z947,Z4050,Z947,Z947⟩,Z1765,(R Z2485 u128 128)⟩,⟨⟨(R u71 Z368 71),Z3656,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1158 71),Z4123,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z1957,Z2666⟩,⟨⟨(R u92 Z592 92),Z3876,(R u92 Z592 92),(R u92 Z592 92)⟩,(R Z1366 u28 28),Z2195,Z2806⟩,⟨⟨Z769,Z3965,Z769,Z769⟩,Z1560,Z2346,(R u57 Z3013 57)⟩⟩,⟨⟨⟨Z155,Z3446,Z155,Z155⟩,⟨Z989,Z4066,Z989,Z989⟩,Z1844,Z2541⟩,⟨⟨Z441,Z3715,Z441,Z441⟩,⟨(R Z1205 u22 22),Z4139,(R Z1205 u22 22),(R Z1205 u22 22)⟩,Z2051,Z2690⟩,⟨⟨(R Z649 u69 69),Z3909,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u92 (R u90 Z1435 90) 92),Z2227,Z2856⟩,⟨⟨Z804,Z3983,Z804,Z804⟩,Z1594,Z2371,(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨⟨Z289,Z3519,Z289,Z289⟩,⟨Z1056,Z4086,Z1056,Z1056⟩,Z1869,(R Z2593 u122 122)⟩,⟨⟨(R u90 Z486 90),Z3776,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1231,(R Z4155 u60 60),Z1231,Z1231⟩,(R u121 Z2096 121),(R u101 Z2736 101)⟩,⟨⟨Z688,Z3931,Z688,Z688⟩,(R Z1498 u125 125),Z2260,(R Z2910 u128 128)⟩,⟨⟨(R u65 Z853 65),(R Z4000 u22 22),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u92 Z1638 92),Z2395,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z908 90),Z4038,(R u90 Z908 90),(R u90 Z908 90)⟩,Z1734,Z2463⟩,⟨⟨(R u7 Z337 7),Z3616,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1124,Z4108,Z1124,Z1124⟩,(R u37 Z1912 37),Z2645⟩,⟨⟨Z555,Z3833,Z555,Z555⟩,(R u92 (R u90 Z1325 90) 92),Z2156,Z2791⟩,⟨⟨(R u71 Z742 71),Z3952,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u90 Z1543 90),(R u101 Z2317 101),(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3388,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z964,Z4054,Z964,Z964⟩,Z1791,(R u57 Z2490 57)⟩,⟨⟨Z387,Z3665,Z387,Z387⟩,⟨(R u71 Z1167 71),(R Z4127 u60 60),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u37 (R u7 Z1974 7) 37),Z2677⟩,⟨⟨Z605,Z3883,Z605,Z605⟩,Z1379,Z2201,Z2819⟩,⟨⟨Z776,Z3969,Z776,Z776⟩,Z1571,Z2353,(R u121 Z3027 121)⟩⟩,⟨⟨⟨Z159,Z3456,Z159,Z159⟩,⟨(R Z995 u28 28),Z4070,(R Z995 u28 28),(R Z995 u28 28)⟩,Z1849,Z2563⟩,⟨⟨Z455,Z3722,Z455,Z455⟩,⟨Z1212,Z4143,Z1212,Z1212⟩,Z2055,Z2696⟩,⟨⟨Z663,Z3916,Z663,Z663⟩,(R u92 Z1440 92),Z2234,(R u64 Z2868 64)⟩,⟨⟨Z809,Z3987,Z809,Z809⟩,Z1600,Z2375,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3547,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1067,Z4090,Z1067,Z1067⟩,(R u37 Z1880 37),Z2617⟩,⟨⟨Z497,Z3783,Z497,Z497⟩,⟨(R u57 Z1250 57),(R Z4159 u60 60),(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u121 Z2109 121),(R Z2748 u125 125)⟩,⟨⟨Z699,Z3935,Z699,Z699⟩,Z1504,Z2264,(R u57 Z2916 57)⟩,⟨⟨Z868,(R Z4005 u22 22),Z868,Z868⟩,(R u37 (R u1 Z1666 1) 37),Z2411,(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3325,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z917,Z4042,Z917,Z917⟩,Z1753,Z2470⟩,⟨⟨(R u7 Z343 7),Z3635,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1128,Z4112,Z1128,Z1128⟩,(R u101 Z1934 101),Z2650⟩,⟨⟨(R Z570 u28 28),Z3841,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1341,(R Z2166 u122 122),Z2795⟩,⟨⟨(R u71 Z749 71),Z3956,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1550,Z2330,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3425,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z970,Z4058,Z970,Z970⟩,Z1817,(R u57 Z2503 57)⟩,⟨⟨(R u65 Z415 65),Z3689,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),Z4131,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u101 (R u71 Z2000 71) 101),Z2681⟩,⟨⟨Z629,Z3898,Z629,Z629⟩,(R u92 (R u90 Z1423 90) 92),Z2218,Z2834⟩,⟨⟨Z787,Z3974,Z787,Z787⟩,Z1582,Z2361,(R u121 Z3037 121)⟩⟩,⟨⟨⟨Z186,Z3488,Z186,Z186⟩,⟨Z1023,Z4074,Z1023,Z1023⟩,Z1856,Z2567⟩,⟨⟨(R u90 Z472 90),Z3752,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1221,Z4147,Z1221,Z1221⟩,Z2059,Z2700⟩,⟨⟨Z676,Z3922,Z676,Z676⟩,Z1469,Z2250,Z2888⟩,⟨⟨(R u1 Z817 1),Z3991,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1605,Z2379,(R u64 Z3173 64)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3575,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1075 u69 69),Z4096,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u101 Z1892 101),Z2621⟩,⟨⟨Z509,Z3789,Z509,Z509⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4163,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,Z2135,Z2764⟩,⟨⟨Z703,Z3939,Z703,Z703⟩,Z1528,Z2268,(R u57 Z2920 57)⟩,⟨⟨Z891,(R Z4009 u22 22),Z891,Z891⟩,(R u101 (R u65 Z1692 65) 101),Z2418,(R Z3263 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u64 Z3273 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u90 Z901 90),(R (R Z4014 u22 22) u60 60),(R u90 Z901 90),(R u90 Z901 90)⟩,Z1723,Z2432⟩,⟨⟨(R u71 Z327 71),Z3591,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1109,Z4101,Z1109,Z1109⟩,(R u101 (R Z1904 u69 69) 101),Z2630⟩,⟨⟨Z540,Z3820,Z540,Z540⟩,(R u121 Z1277 121),Z2142,Z2780⟩,⟨⟨(R u7 Z720 7),Z3945,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1535,Z2275,(R u57 Z2925 57)⟩⟩,⟨⟨⟨Z61,Z3337,Z61,Z61⟩,⟨Z926,(R Z4047 u60 60),Z926,Z926⟩,Z1760,(R Z2482 u128 128)⟩,⟨⟨(R u71 Z365 71),Z3652,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1145 7),Z4117,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u101 Z1939 101),Z2659⟩,⟨⟨(R u92 Z584 92),Z3873,(R u92 Z584 92),(R u92 Z584 92)⟩,(R Z1363 u28 28),Z2191,Z2800⟩,⟨⟨Z764,(R Z3961 u22 22),Z764,Z764⟩,Z1557,Z2341,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3436,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z977,Z4063,Z977,Z977⟩,Z1839,(R u121 Z2529 121)⟩,⟨⟨(R u65 Z431 65),Z3710,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1199,Z4136,Z1199,Z1199⟩,Z2034,Z2687⟩,⟨⟨Z644,Z3906,Z644,Z644⟩,(R u92 (R u90 Z1432 90) 92),Z2223,Z2843⟩,⟨⟨Z799,Z3979,Z799,Z799⟩,Z1590,Z2368,(R u92 Z3087 92)⟩⟩,⟨⟨⟨Z285,Z3512,Z285,Z285⟩,⟨Z1051,Z4080,Z1051,Z1051⟩,Z1866,(R Z2589 u122 122)⟩,⟨⟨(R u90 Z482 90),Z3760,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1227,Z4152,Z1227,Z1227⟩,(R u57 Z2074 57),(R u37 Z2719 37)⟩,⟨⟨Z683,Z3927,Z683,Z683⟩,(R Z1495 u125 125),Z2256,(R Z2906 u128 128)⟩,⟨⟨(R u65 Z847 65),(R Z3996 u60 60),(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z1627 u28 28),Z2388,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u64 Z3280 64),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 Z905 90),Z4035,(R u90 Z905 90),(R u90 Z905 90)⟩,Z1728,(R u64 Z2445 64)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3613,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1118,Z4105,Z1118,Z1118⟩,(R u37 Z1909 37),Z2642⟩,⟨⟨Z546,Z3826,Z546,Z546⟩,(R u92 (R u90 Z1316 90) 92),Z2150,Z2786⟩,⟨⟨(R u71 Z736 71),Z3949,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u90 Z1539 90),(R u101 Z2307 101),(R u57 Z2929 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3384,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z950,Z4051,Z950,Z950⟩,Z1773,(R Z2486 u128 128)⟩,⟨⟨(R u71 Z369 71),Z3658,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1161 71),Z4124,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u37 (R u7 Z1962 7) 37),Z2674⟩,⟨⟨Z594,Z3879,Z594,Z594⟩,Z1367,Z2196,Z2807⟩,⟨⟨Z770,Z3966,Z770,Z770⟩,Z1564,Z2347,(R u57 Z3014 57)⟩⟩,⟨⟨⟨Z156,Z3451,Z156,Z156⟩,⟨(R Z991 u28 28),Z4067,(R Z991 u28 28),(R Z991 u28 28)⟩,Z1845,Z2559⟩,⟨⟨Z444,Z3716,Z444,Z444⟩,⟨(R Z1206 u22 22),Z4140,(R Z1206 u22 22),(R Z1206 u22 22)⟩,Z2052,Z2691⟩,⟨⟨(R Z651 u69 69),Z3910,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u92 (R u90 Z1436 90) 92),Z2228,Z2858⟩,⟨⟨Z805,Z3984,Z805,Z805⟩,Z1595,Z2372,(R u57 Z3106 57)⟩⟩,⟨⟨⟨Z290,Z3524,Z290,Z290⟩,⟨Z1058,Z4087,Z1058,Z1058⟩,Z1870,Z2594⟩,⟨⟨Z488,Z3778,Z488,Z488⟩,⟨Z1233,Z4156,Z1233,Z1233⟩,(R u121 Z2100 121),(R u101 Z2738 101)⟩,⟨⟨Z689,Z3932,Z689,Z689⟩,(R Z1499 u125 125),Z2261,(R Z2911 u128 128)⟩,⟨⟨(R u65 Z856 65),(R Z4001 u22 22),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u92 Z1644 92),Z2404,Z3237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3321,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z909,Z4039,Z909,Z909⟩,Z1749,Z2465⟩,⟨⟨(R u7 Z340 7),Z3619,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1125,Z4109,Z1125,Z1125⟩,(R u37 Z1915 37),Z2646⟩,⟨⟨Z557,Z3835,Z557,Z557⟩,(R u92 (R u90 Z1326 90) 92),Z2158,Z2792⟩,⟨⟨(R u71 Z745 71),Z3953,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u90 Z1544 90),(R u101 Z2320 101),(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3390,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z966,Z4055,Z966,Z966⟩,Z1799,(R u57 Z2493 57)⟩,⟨⟨(R u1 Z389 1),Z3666,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),Z4128,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u101 (R u71 Z1988 71) 101),Z2678⟩,⟨⟨Z609,Z3895,Z609,Z609⟩,Z1393,Z2203,Z2824⟩,⟨⟨Z777,Z3970,Z777,Z777⟩,Z1572,Z2356,(R u121 Z3028 121)⟩⟩,⟨⟨⟨Z161,Z3458,Z161,Z161⟩,⟨(R Z996 u28 28),Z4071,(R Z996 u28 28),(R Z996 u28 28)⟩,Z1850,Z2564⟩,⟨⟨Z458,Z3724,Z458,Z458⟩,⟨Z1215,(R Z4144 u60 60),Z1215,Z1215⟩,Z2056,Z2697⟩,⟨⟨Z664,Z3919,Z664,Z664⟩,(R u92 Z1445 92),Z2236,(R u64 Z2873 64)⟩,⟨⟨Z810,Z3988,Z810,Z810⟩,Z1601,Z2376,(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3550,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1070 u69 69),Z4091,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u37 (R Z1888 u5 5) 37),Z2618⟩,⟨⟨Z499,Z3784,Z499,Z499⟩,⟨(R u57 Z1251 57),Z4160,(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z2112,Z2753⟩,⟨⟨Z700,Z3936,Z700,Z700⟩,Z1510,Z2265,(R u57 Z2917 57)⟩,⟨⟨Z880,(R Z4006 u22 22),Z880,Z880⟩,(R u37 (R u1 Z1672 1) 37),Z2412,(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3327,Z35,Z35⟩,⟨Z919,Z4043,Z919,Z919⟩,Z1754,Z2472⟩,⟨⟨(R u71 Z361 71),Z3642,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1132 7),Z4113,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u101 Z1935 101),Z2651⟩,⟨⟨(R Z571 u28 28),Z3854,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1352,(R Z2167 u122 122),Z2796⟩,⟨⟨(R u71 Z751 71),(R Z3957 u60 60),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1553,Z2335,(R u57 Z2951 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3427,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z971,Z4059,Z971,Z971⟩,Z1818,(R u121 Z2516 121)⟩,⟨⟨(R u65 Z418 65),Z3690,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1175 71),Z4132,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2011,Z2682⟩,⟨⟨Z631,Z3899,Z631,Z631⟩,(R u92 (R u90 Z1424 90) 92),Z2219,Z2836⟩,⟨⟨Z788,Z3975,Z788,Z788⟩,Z1583,Z2362,(R u121 Z3038 121)⟩⟩,⟨⟨⟨Z188,Z3495,Z188,Z188⟩,⟨Z1034,Z4075,Z1034,Z1034⟩,Z1858,Z2568⟩,⟨⟨(R u90 Z476 90),Z3753,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1222,Z4148,Z1222,Z1222⟩,Z2060,(R u37 Z2703 37)⟩,⟨⟨Z677,Z3923,Z677,Z677⟩,Z1470,Z2251,Z2889⟩,⟨⟨(R u1 Z830 1),Z3992,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1606,Z2380,Z3183⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3577,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1103,(R Z4097 u60 60),Z1103,Z1103⟩,(R u101 Z1895 101),Z2623⟩,⟨⟨Z519,Z3791,Z519,Z519⟩,⟨(R u121 (R u90 Z1268 90) 121),Z4164,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,Z2138,Z2765⟩,⟨⟨Z704,Z3940,Z704,Z704⟩,(R u90 Z1531 90),Z2269,(R u57 Z2921 57)⟩,⟨⟨(R u90 Z892 90),(R Z4010 u22 22),(R u90 Z892 90),(R u90 Z892 90)⟩,(R u101 (R u65 Z1698 65) 101),Z2420,(R u64 Z3266 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u64 Z3274 64),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z902,(R Z4015 u22 22),Z902,Z902⟩,Z1724,Z2434⟩,⟨⟨(R u71 Z328 71),Z3593,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1112,Z4102,Z1112,Z1112⟩,Z1905,Z2632⟩,⟨⟨Z541,Z3823,Z541,Z541⟩,(R u121 Z1279 121),Z2143,Z2781⟩,⟨⟨(R u7 Z722 7),Z3946,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1536,(R u37 Z2278 37),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3339,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z932,Z4048,Z932,Z932⟩,Z1761,Z2483⟩,⟨⟨(R u71 Z366 71),Z3653,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1148 7),Z4118,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u101 Z1940 101),Z2660⟩,⟨⟨(R u92 Z588 92),Z3874,(R u92 Z588 92),(R u92 Z588 92)⟩,(R Z1364 u28 28),Z2193,Z2802⟩,⟨⟨Z765,Z3963,Z765,Z765⟩,Z1558,Z2342,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3437,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z980,Z4064,Z980,Z980⟩,Z1842,(R u121 Z2532 121)⟩,⟨⟨Z436,Z3712,Z436,Z436⟩,⟨Z1200,(R Z4137 u60 60),Z1200,Z1200⟩,Z2035,Z2688⟩,⟨⟨(R Z646 u69 69),Z3907,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u92 (R u90 Z1433 90) 92),Z2224,Z2850⟩,⟨⟨Z800,(R Z3980 u22 22),Z800,Z800⟩,Z1591,Z2369,(R u92 Z3088 92)⟩⟩,⟨⟨⟨Z287,Z3514,Z287,Z287⟩,⟨Z1053,Z4083,Z1053,Z1053⟩,Z1867,(R Z2591 u122 122)⟩,⟨⟨(R u90 Z483 90),Z3763,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1228,Z4153,Z1228,Z1228⟩,(R u57 Z2080 57),(R u101 Z2729 101)⟩,⟨⟨Z685,Z3928,Z685,Z685⟩,(R Z1496 u125 125),Z2257,(R Z2907 u128 128)⟩,⟨⟨(R u65 Z849 65),Z3997,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u92 Z1633 92),Z2389,(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u64 Z3284 64),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z906,Z4036,Z906,Z906⟩,Z1729,(R u64 Z2455 64)⟩,⟨⟨Z334,Z3614,Z334,Z334⟩,⟨Z1121,Z4106,Z1121,Z1121⟩,(R u37 Z1910 37),Z2643⟩,⟨⟨Z547,Z3830,Z547,Z547⟩,(R u92 (R u90 Z1317 90) 92),Z2152,Z2788⟩,⟨⟨(R u71 Z739 71),Z3950,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1541,(R u101 Z2311 101),(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3385,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z956,Z4052,Z956,Z956⟩,Z1787,(R Z2487 u128 128)⟩,⟨⟨(R u71 Z370 71),Z3660,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1163 71),Z4125,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u37 (R u7 Z1971 7) 37),Z2675⟩,⟨⟨Z599,Z3880,Z599,Z599⟩,(R u92 Z1372 92),Z2197,Z2811⟩,⟨⟨Z771,Z3967,Z771,Z771⟩,Z1565,Z2348,(R u57 Z3015 57)⟩⟩,⟨⟨⟨Z157,Z3452,Z157,Z157⟩,⟨(R Z992 u28 28),Z4068,(R Z992 u28 28),(R Z992 u28 28)⟩,Z1846,Z2560⟩,⟨⟨Z451,Z3718,Z451,Z451⟩,⟨Z1209,Z4141,Z1209,Z1209⟩,Z2053,Z2692⟩,⟨⟨Z652,Z3914,Z652,Z652⟩,(R u92 Z1438 92),Z2230,Z2859⟩,⟨⟨Z806,Z3985,Z806,Z806⟩,Z1597,Z2373,(R u57 Z3110 57)⟩⟩,⟨⟨⟨Z293,Z3545,Z293,Z293⟩,⟨Z1060,Z4088,Z1060,Z1060⟩,(R u37 Z1873 37),Z2615⟩,⟨⟨Z493,Z3780,Z493,Z493⟩,⟨Z1235,Z4157,Z1235,Z1235⟩,(R u121 Z2102 121),(R u101 Z2742 101)⟩,⟨⟨Z691,(R Z3933 u60 60),Z691,Z691⟩,Z1500,Z2262,(R u57 Z2914 57)⟩,⟨⟨Z859,(R Z4002 u22 22),Z859,Z859⟩,(R u92 Z1649 92),Z2406,Z3255⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3322,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z910 90),Z4040,(R u90 Z910 90),(R u90 Z910 90)⟩,Z1750,Z2466⟩,⟨⟨(R u7 Z341 7),Z3620,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1126,Z4110,Z1126,Z1126⟩,(R u101 Z1932 101),Z2647⟩,⟨⟨(R Z567 u28 28),Z3839,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u92 (R u90 Z1328 90) 92),Z2161,Z2793⟩,⟨⟨(R u71 Z746 71),Z3954,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u90 Z1545 90),(R Z2325 u125 125),(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3403,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z968,Z4056,Z968,Z968⟩,Z1813,(R u57 Z2497 57)⟩,⟨⟨(R u1 Z398 1),Z3668,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1171 71),Z4129,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u101 (R u71 Z1997 71) 101),Z2679⟩,⟨⟨(R Z621 u5 5),Z3896,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u92 (R u90 Z1421 90) 92),Z2214,Z2830⟩,⟨⟨Z778,Z3972,Z778,Z778⟩,Z1577,Z2358,(R u121 Z3029 121)⟩⟩,⟨⟨⟨Z180,Z3469,Z180,Z180⟩,⟨(R u92 Z1005 92),Z4072,(R u92 Z1005 92),(R u92 Z1005 92)⟩,Z1852,Z2565⟩,⟨⟨(R u90 Z469 90),Z3746,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1217,Z4145,Z1217,Z1217⟩,Z2057,Z2698⟩,⟨⟨Z665,Z3920,Z665,Z665⟩,Z1447,Z2238,Z2882⟩,⟨⟨Z811,Z3989,Z811,Z811⟩,Z1602,Z2377,(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3572,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1072 u69 69),Z4092,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u101 Z1890 101),Z2619⟩,⟨⟨Z500,Z3786,Z500,Z500⟩,⟨(R u57 Z1253 57),Z4161,(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2117,Z2754⟩,⟨⟨Z701,Z3937,Z701,Z701⟩,Z1516,Z2266,(R u57 Z2918 57)⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z4007 u22 22),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,(R u37 (R u1 Z1677 1) 37),Z2414,(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3328,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z921,Z4044,Z921,Z921⟩,Z1755,Z2474⟩,⟨⟨(R u71 Z362 71),Z3644,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1135 7),Z4114,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u101 Z1936 101),Z2653⟩,⟨⟨(R Z572 u28 28),Z3861,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1353,(R Z2168 u122 122),Z2797⟩,⟨⟨Z754,Z3958,Z754,Z754⟩,Z1554,Z2336,(R u57 Z2952 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3432,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z973,Z4060,Z973,Z973⟩,Z1822,(R u121 Z2519 121)⟩,⟨⟨(R u65 Z422 65),Z3696,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1182,Z4133,Z1182,Z1182⟩,Z2028,Z2684⟩,⟨⟨Z635,Z3900,Z635,Z635⟩,(R u92 Z1429 92),Z2220,Z2837⟩,⟨⟨Z791,Z3976,Z791,Z791⟩,Z1586,Z2365,(R u121 Z3039 121)⟩⟩,⟨⟨⟨Z191,Z3508,Z191,Z191⟩,⟨Z1038,(R Z4076 u60 60),Z1038,Z1038⟩,Z1861,Z2573⟩,⟨⟨(R u90 Z478 90),Z3754,(R u90 Z478 90),(R u90 Z478 90)⟩,⟨Z1223,Z4149,Z1223,Z1223⟩,Z2064,(R u37 Z2710 37)⟩,⟨⟨Z678,Z3924,Z678,Z678⟩,Z1472,Z2252,Z2891⟩,⟨⟨Z833,Z3993,Z833,Z833⟩,(R u64 Z1610 64),Z2381,Z3204⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3578,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1105,(R Z4098 u60 60),Z1105,Z1105⟩,(R u101 Z1898 101),Z2624⟩,⟨⟨Z523,Z3792,Z523,Z523⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4165 u60 60),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2139,Z2770⟩,⟨⟨(R u7 Z713 7),(R Z3941 u22 22),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u90 Z1532 90),Z2271,(R u57 Z2922 57)⟩,⟨⟨(R u90 Z895 90),(R Z4011 u22 22),(R u90 Z895 90),(R u90 Z895 90)⟩,(R u101 (R u65 Z1703 65) 101),Z2424,(R u64 Z3267 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478430 ok2478430)
