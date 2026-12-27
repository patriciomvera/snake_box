import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2395781 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 581699) (lf 2023635) (lf 15034081376)) (node (lf 7748434236364146507923) (lf 15101206733) (lf 17249067233) (lf 7748434236364146507923)) (node (lf 10805780625) (lf 16846135515) (lf 3440993) (lf 10805780625)) (node (lf 16040583343) (lf 66527500738601) (lf 13087473688) (lf 16040583343))) (node (node (lf 11074183301) (lf 12027736546106338197510) (lf 16712130775) (lf 131955623329876)) (node (lf 30238650343447) (lf 119311307415701) (lf 3211535) (lf 30238650343447)) (node (lf 11342749829) (lf 53332690001951) (lf 3482023) (lf 11342749829)) (node (lf 12013838485) (lf 16712081641) (lf 117659019165736) (lf 12013838485))) (node (node (lf 10268778629) (lf 12175328519692063703106) (lf 140754200363224) (lf 139653010145376)) (node (lf 84628054252200188107210772) (lf 1777753) (lf 3375401) (lf 84628054252200188107210772)) (node (lf 6715398561535624495238) (lf 9445746396616225063072) (lf 3539325) (lf 6715398561535624495238)) (node (lf 1107989974220161174) (lf 68727060930661) (lf 131953610063926) (lf 1107989974220161174))) (node (node (lf 1433745) (lf 14832738501) (lf 9445881518900173848766) (lf 1433745)) (node (lf 6241345549) (lf 123709622509721) (lf 3211591) (lf 6241345549)) (node (lf 1044931881915957412) (lf 1612349146718330950) (lf 14227767303) (lf 1044931881915957412)) (node (lf 69823216672815) (lf 9372022478413690945710) (lf 14362894422) (lf 69823216672815)))) (node (node (node (lf 1335431) (lf 1859779) (lf 1859795) (lf 16107044943)) (node (lf 5704458261) (lf 15101206673) (lf 17248952545) (lf 5704458261)) (node (lf 1335331) (lf 16846119067) (lf 3359079) (lf 1335331)) (node (lf 62125695639569) (lf 15638257893) (lf 117657945423896) (lf 62125695639569))) (node (node (lf 188423) (lf 14564237449) (lf 17114783927) (lf 123159664394326)) (node (lf 100615582834835) (lf 990909030104334484) (lf 3326223) (lf 100615582834835)) (node (lf 1368103) (lf 140202699612319) (lf 3375481) (lf 1368103)) (node (lf 34638441930791) (lf 7449976939) (lf 131952670539816) (lf 34638441930791))) (node (node (lf 11342585993) (lf 1925325) (lf 1711438235534458972) (lf 15301836900)) (node (lf 84122774184073) (lf 53332287348761) (lf 3359031) (lf 84122774184073)) (node (lf 1384489) (lf 15772475619) (lf 3441023) (lf 1384489)) (node (lf 66524279136297) (lf 132507057873125) (lf 1597498) (lf 66524279136297))) (node (node (lf 1695919) (lf 647239) (lf 70927023841393) (lf 1695919)) (node (lf 86441664369572614550798358) (lf 15101272277) (lf 3195211) (lf 86441664369572614550798358)) (node (lf 3959775267) (lf 9076870068535266394310) (lf 15033491552) (lf 3959775267)) (node (lf 17114325175) (lf 111225898279995991999184944) (lf 15436636262) (lf 17114325175)))) (node (node (node (lf 873787397950718084) (lf 15369674949) (lf 1024121) (lf 1015887)) (node (lf 14295408787) (lf 14698586323) (lf 3195139) (lf 14295408787)) (node (lf 8338730055520019054755) (lf 6510321741) (lf 3539303) (lf 8338730055520019054755)) (node (lf 132503030800529) (lf 16712016103) (lf 131951596797976) (lf 132503030800529))) (node (node (lf 1237127) (lf 972891882010476680) (lf 2039929) (lf 136353804124246)) (node (lf 118209782145171) (lf 1540282755513507862) (lf 3408153) (lf 118209782145171)) (node (lf 56628540153895) (lf 106389051217826615441096736) (lf 3539321) (lf 56628540153895)) (node (lf 1396146674501730326) (lf 16040960235) (lf 13087719478) (lf 1396146674501730326))) (node (node (lf 139277) (lf 1925315) (lf 1720445434923302974) (lf 15436054630)) (node (lf 972865490711134356) (lf 66526426865689) (lf 3506487) (lf 972865490711134356)) (node (lf 89464347826477860678582308) (lf 130307497681061) (lf 10201653272) (lf 89464347826477860678582308)) (node (lf 172627486793754) (lf 1957999) (lf 15435874362) (lf 172627486793754))) (node (node (lf 82209907429036952849055752) (lf 1695943) (lf 70927023743073) (lf 82209907429036952849055752)) (node (lf 14966841503) (lf 14564368537) (lf 3359063) (lf 14966841503)) (node (lf 1351106279309082636) (lf 1908841) (lf 16107233392) (lf 1351106279309082636)) (node (lf 140200551833759) (lf 132507192107185) (lf 1015875) (lf 140200551833759)))) (node (node (node (lf 78582687194285503361908741) (lf 125908377182341) (lf 1024085) (lf 117661971955796)) (node (lf 14295408773) (lf 1744981) (lf 3375365) (lf 14295408773)) (node (lf 6778331173) (lf 123160135155916) (lf 3375473) (lf 6778331173)) (node (lf 1466531) (lf 16175145189) (lf 13087604776) (lf 1466531))) (node (node (lf 22541666164741) (lf 1044953874766004360) (lf 1153058410315186392) (lf 126458870415456)) (node (lf 7896026205551422750854) (lf 8191327264458147414166) (lf 3391773) (lf 7896026205551422750854)) (node (lf 127005875314855) (lf 123710025212113) (lf 3391869) (lf 127005875314855)) (node (lf 135802505322663) (lf 16846282987) (lf 117659958689846) (lf 135802505322663))) (node (node (lf 647215) (lf 7315529805) (lf 141304358756543) (lf 139654083887216)) (node (lf 3959676955) (lf 136903762043093) (lf 3522875) (lf 3959676955)) (node (lf 89464347826477860678565896) (lf 1044961022799544484) (lf 1105978) (lf 89464347826477860678565896)) (node (lf 34638576148511) (lf 110621361578709332567638062) (lf 1597519) (lf 34638576148511))) (node (node (lf 1204243) (lf 62128917192781) (lf 141304358969585) (lf 1204243)) (node (lf 6509830161) (lf 136904298930329) (lf 3539287) (lf 6509830161)) (node (lf 16040468655) (lf 62129454243881) (lf 1106044) (lf 16040468655)) (node (lf 2105521) (lf 9445818464106941382832) (lf 14227767375) (lf 2105521))))) (node (node (node (node (lf 1106053) (lf 1614019) (lf 2023603) (lf 15301640271)) (node (lf 1220629) (lf 16174948557) (lf 141303956250849) (lf 1220629)) (node (lf 15100813465) (lf 14832853147) (lf 3490145) (lf 15100813465)) (node (lf 1450033) (lf 66528037642281) (lf 10201194520) (lf 1450033))) (node (node (lf 13221666949) (lf 15503909063) (lf 16712130743) (lf 136353669906516)) (node (lf 47832447000599) (lf 990910679573217476) (lf 3244303) (lf 47832447000599)) (node (lf 15369314469) (lf 69825498701855) (lf 3506545) (lf 15369314469)) (node (lf 1351829) (lf 136905372803241) (lf 123156577386536) (lf 1351829))) (node (node (lf 11342520453) (lf 1695949) (lf 17114816747) (lf 126459138850916)) (node (lf 84628054252196339615170568) (lf 53332287348821) (lf 3522857) (lf 84628054252196339615170568)) (node (lf 8486285992611741450374) (lf 15504023779) (lf 3359103) (lf 8486285992611741450374)) (node (lf 1107986125593821334) (lf 7584194661) (lf 136351656640566) (lf 1107986125593821334))) (node (node (lf 1302663) (lf 15906480325) (lf 9408965512754617893054) (lf 1302663)) (node (lf 1279072873855795220) (lf 16711885015) (lf 3227975) (lf 1279072873855795220)) (node (lf 1044928033423917192) (lf 1612349146718330918) (lf 14228185172) (lf 1044928033423917192)) (node (lf 69823216672799) (lf 1974385) (lf 15033983072) (lf 69823216672799)))) (node (node (node (lf 1335443) (lf 11953940565911115702338) (lf 1859763) (lf 16107823216)) (node (lf 10182981044251920580612) (lf 16174948497) (lf 1157564758855909600) (lf 10182981044251920580612)) (node (lf 1306066984232058915) (lf 1810525) (lf 3424615) (lf 1306066984232058915)) (node (lf 11879702697) (lf 128108608659625) (lf 123155503644696) (lf 11879702697))) (node (node (lf 319495) (lf 15637979273) (lf 16577781975) (lf 125358687682646)) (node (lf 100615985504407) (lf 990910679573102740) (lf 3490065) (lf 100615985504407)) (node (lf 30239321546787) (lf 9371954918371161129118) (lf 3424633) (lf 30239321546787)) (node (lf 34638441930775) (lf 7315742763) (lf 136350717116456) (lf 34638441930775))) (node (node (lf 11342651529) (lf 1794255) (lf 2089087) (lf 139653278580836)) (node (lf 88520954929289) (lf 66526426882073) (lf 3408183) (lf 88520954929289)) (node (lf 57727112241189) (lf 15504007331) (lf 3473791) (lf 57727112241189)) (node (lf 66524279136281) (lf 132507057823949) (lf 1695802) (lf 66524279136281))) (node (node (lf 927837191354318982) (lf 778319) (lf 70927023841377) (lf 927837191354318982)) (node (lf 10805829783) (lf 136904298930389) (lf 3244363) (lf 10805829783)) (node (lf 7181131819) (lf 8781695141208057757862) (lf 15301640199) (lf 7181131819)) (node (lf 17114325167) (lf 111225898279995991730552880) (lf 16107724912) (lf 17114325167)))) (node (node (node (lf 1409359877) (lf 14295801989) (lf 991333) (lf 1695868)) (node (lf 10268876933) (lf 14295916691) (lf 3227907) (lf 10268876933)) (node (lf 1351717) (lf 8389402717) (lf 3441003) (lf 1351717)) (node (lf 16174686353) (lf 136904835915945) (lf 136349643374616) (lf 16174686353))) (node (node (lf 1368199) (lf 1044949476048404616) (lf 13872528070709319761976) (lf 14362312790)) (node (lf 118209782210711) (lf 12617996333166656798742) (lf 3424537) (lf 118209782210711)) (node (lf 100616656707747) (lf 106390194929471084095537184) (lf 3187075) (lf 100616656707747)) (node (lf 11437260579666835849238) (lf 15906726115) (lf 12214460470) (lf 11437260579666835849238))) (node (node (lf 106501) (lf 1925339) (lf 14093889002892771967038) (lf 139653412798566)) (node (lf 972861642219094152) (lf 66526963769369) (lf 3522871) (lf 972861642219094152)) (node (lf 89464347790445215167578120) (lf 128108474179749) (lf 11275395112) (lf 89464347790445215167578120)) (node (lf 172627285327898) (lf 62129856929895) (lf 16643981370) (lf 172627285327898))) (node (node (lf 10805715081) (lf 1827023) (lf 70926889590897) (lf 10805715081)) (node (lf 1318945) (lf 136903762026649) (lf 3424599) (lf 1318945)) (node (lf 1351139264657915916) (lf 62129454243941) (lf 16643981319) (lf 1351139264657915916)) (node (lf 1564849) (lf 132507192074417) (lf 1597564) (lf 1564849)))) (node (node (node (lf 10000343173) (lf 8412670172895966150788) (lf 827477) (lf 123159530176596)) (node (lf 954846693886673028) (lf 119311307530437) (lf 3449251) (lf 954846693886673028)) (node (lf 11342749859) (lf 1826911) (lf 3408241) (lf 11342749859)) (node (lf 1466515) (lf 16712016101) (lf 11274936360) (lf 1466515))) (node (node (lf 22541666230281) (lf 647245) (lf 140754200477928) (lf 131956428636256)) (node (lf 1253401) (lf 9076798002144061571222) (lf 3522845) (lf 1253401)) (node (lf 100617059360931) (lf 123709622460577) (lf 3416479) (lf 100617059360931)) (node (lf 135801968320663) (lf 16846250155) (lf 123157516910646) (lf 135801968320663))) (node (node (lf 9961593105864873607174) (lf 14027432133) (lf 9445881521099734106302) (lf 16644014200)) (node (lf 3959644179) (lf 119311441764505) (lf 3350935) (lf 3959644179)) (node (lf 97318121824393) (lf 1062975421309026468) (lf 1597575) (lf 97318121824393)) (node (lf 69823216705591) (lf 140203907735783) (lf 1695939) (lf 69823216705591))) (node (node (lf 1543675923) (lf 62128917192721) (lf 141304358969569) (lf 1543675923)) (node (lf 53328528744465) (lf 16711884953) (lf 3318163) (lf 53328528744465)) (node (lf 12819226795) (lf 66527500754985) (lf 17046683655) (lf 12819226795)) (node (lf 2105505) (lf 9445818463007429755056) (lf 14228774996) (lf 2105505))))) (node (node (node (node (lf 1597573) (lf 1630403) (lf 2056419) (lf 15302516836)) (node (lf 1677893651) (lf 132506252353741) (lf 17249018097) (lf 1677893651)) (node (lf 15100813457) (lf 14967070931) (lf 3514795) (lf 15100813457)) (node (lf 3288670225) (lf 132506789404901) (lf 13892780056) (lf 3288670225))) (node (node (lf 13221798021) (lf 8486466157489704943750) (lf 17114783975) (lf 14228095060)) (node (lf 47832446984211) (lf 990910679573217428) (lf 3260687) (lf 47832446984211)) (node (lf 125905424130181) (lf 140202833862871) (lf 3539313) (lf 125905424130181)) (node (lf 11946721428) (lf 16175145129) (lf 125355600674856) (lf 11946721428))) (node (node (lf 92919001391241) (lf 1679555) (lf 17114816731) (lf 131956697071716)) (node (lf 84628054252200188107210760) (lf 48934106603545) (lf 3195179) (lf 84628054252200188107210760)) (node (lf 8486322024707362447494) (lf 15772459235) (lf 3383707) (lf 8486322024707362447494)) (node (lf 1107989974220062870) (lf 8389533805) (lf 12214829110) (lf 1107989974220062870))) (node (node (lf 1433735) (lf 15906611405) (lf 2105473) (lf 1433735)) (node (lf 1279072873855746060) (lf 14564384921) (lf 3342663) (lf 1279072873855746060)) (node (lf 1044931881915957384) (lf 1612345848116068390) (lf 14362001415) (lf 1044931881915957384)) (node (lf 12819292335) (lf 62129856946257) (lf 15301640259) (lf 12819292335)))) (node (node (node (lf 1597587) (lf 14295867589) (lf 1728691) (lf 16643981391)) (node (lf 10268876947) (lf 8855446076609906966672) (lf 3162371) (lf 10268876947)) (node (lf 11208532131) (lf 6510321755) (lf 3457383) (lf 11208532131)) (node (lf 11879653521) (lf 136905372803303) (lf 125354526933016) (lf 11879653521))) (node (node (lf 581639) (lf 14564335753) (lf 16577781943) (lf 126458199326806)) (node (lf 118209782161559) (lf 1761367) (lf 3178773) (lf 118209782161559)) (node (lf 30239724216359) (lf 1843297) (lf 3449251) (lf 30239724216359)) (node (lf 1396149973103861798) (lf 7449960491) (lf 11275305000) (lf 1396149973103861798))) (node (node (lf 6198790635083801870468) (lf 1925327) (lf 1720445434923434078) (lf 131956831289446)) (node (lf 119307817394327) (lf 66526963769429) (lf 3424567) (lf 119307817394327)) (node (lf 57727649128487) (lf 15772442787) (lf 3506559) (lf 57727649128487)) (node (lf 66524279021593) (lf 131957302051020) (lf 14227767354) (lf 66524279021593))) (node (node (lf 5435957257) (lf 909391) (lf 70927023808625) (lf 5435957257)) (node (lf 12819112095) (lf 123709622493337) (lf 3178833) (lf 12819112095)) (node (lf 10994736881380318601250) (lf 9076843046387410583718) (lf 15301927012) (lf 10994736881380318601250)) (node (lf 17114325151) (lf 111225898279994892218925104) (lf 16643981379) (lf 17114325151)))) (node (node (node (lf 2483101701) (lf 15369543813) (lf 991317) (lf 17046683727)) (node (lf 117108257235077) (lf 14698569875) (lf 3252619) (lf 117108257235077)) (node (lf 2751766563) (lf 123709890978005) (lf 3285391) (lf 2751766563)) (node (lf 1080961229026295952) (lf 15638257833) (lf 10201563160) (lf 1080961229026295952))) (node (node (lf 1630343) (lf 1044953874094915720) (lf 141303956299993) (lf 139652339056726)) (node (lf 7895918115861830975622) (lf 119311441748119) (lf 3490073) (lf 7895918115861830975622)) (node (lf 127004935774371) (lf 106390194929471083827036192) (lf 3219847) (lf 127004935774371)) (node (lf 1396149973036613654) (lf 16846266603) (lf 13893025846) (lf 1396149973036613654))) (node (node (lf 647185) (lf 1053962173398220994) (lf 141304358985967) (lf 136355548954736)) (node (lf 972865490711134344) (lf 123709622509781) (lf 3277113) (lf 972865490711134344)) (node (lf 89464347826474012186542088) (lf 1062977070778040516) (lf 12214255623) (lf 89464347826474012186542088)) (node (lf 1564735) (lf 69826572574823) (lf 1015866) (lf 1564735))) (node (node (lf 14026940553) (lf 1958095) (lf 70926889525345) (lf 14026940553)) (node (lf 6509830175) (lf 16711950553) (lf 3473751) (lf 6509830175)) (node (lf 1351139265060569100) (lf 57731273498665) (lf 16644104312) (lf 1351139265060569100)) (node (lf 2105535) (lf 141303419347153) (lf 17046683715) (lf 2105535)))) (node (node (node (lf 11074084997) (lf 1630279) (lf 17114800375) (lf 125358553464916)) (node (lf 1237015) (lf 121510330785941) (lf 3547567) (lf 1237015)) (node (lf 125905424130211) (lf 53332690034775) (lf 3441009) (lf 125905424130211)) (node (lf 12282388643) (lf 136904835899561) (lf 13892911144) (lf 12282388643))) (node (node (lf 9739988966106397196292) (lf 745551) (lf 140754200477912) (lf 136354475212896)) (node (lf 48929945346057) (lf 9076770979996205891734) (lf 3440927) (lf 48929945346057)) (node (lf 127005875298467) (lf 9445746397716005191888) (lf 3473789) (lf 127005875298467)) (node (lf 855784546461073558) (lf 1941613) (lf 125356540198966) (lf 855784546461073558))) (node (node (lf 1187975) (lf 14832771277) (lf 9445881521099733975230) (lf 139654620758136)) (node (lf 14631026843) (lf 15101272279) (lf 3547567) (lf 14631026843)) (node (lf 128104447402121) (lf 1892455) (lf 1105999) (lf 128104447402121)) (node (lf 69823216705583) (lf 140203907735727) (lf 14228676692) (lf 69823216705583))) (node (node (lf 10134659219) (lf 12396644407632502292496) (lf 17249067257) (lf 10134659219)) (node (lf 10805829785) (lf 14967087323) (lf 3375457) (lf 10805829785)) (node (lf 12819226791) (lf 66528037642341) (lf 17046757502) (lf 12819226791)) (node (lf 140750240481440) (lf 2056439) (lf 14362001487) (lf 140750240481440))))) (node (node (node (node (lf 1204359) (lf 1728707) (lf 2056403) (lf 15436734566)) (node (lf 1677893637) (lf 16175079633) (lf 17249018081) (lf 1677893637)) (node (lf 1008894837821472912) (lf 14698569883) (lf 3539297) (lf 1008894837821472912)) (node (lf 7583703081) (lf 136904835916005) (lf 116558433779736) (lf 7583703081))) (node (node (lf 73735) (lf 14564253833) (lf 17114783959) (lf 139652204838996)) (node (lf 47832447049751) (lf 972894631594852500) (lf 3293455) (lf 47832447049751)) (node (lf 15369281669) (lf 140202699612375) (lf 3252619) (lf 15369281669)) (node (lf 1499191) (lf 16712016041) (lf 126455112319016) (lf 1499191))) (node (node (lf 10268844169) (lf 1794253) (lf 139654822969562) (lf 136354743648356)) (node (lf 84628054252200188107194376) (lf 66526963769431) (lf 3522861) (lf 84628054252200188107194376)) (node (lf 8486322024707295297670) (lf 15369789603) (lf 3408255) (lf 8486322024707295297670)) (node (lf 31339772715033) (lf 8389501029) (lf 139650191573046) (lf 31339772715033))) (node (node (lf 1433759) (lf 663631) (lf 70927023841401) (lf 1433759)) (node (lf 6375858207) (lf 136903762043033) (lf 3162443) (lf 6375858207)) (node (lf 1044931881915941000) (lf 13208364209916567142438) (lf 14362402902) (lf 1044931881915941000)) (node (lf 12819292319) (lf 111225898279995991999184976) (lf 15302418532) (lf 12819292319)))) (node (node (node (lf 1597603) (lf 15369609413) (lf 1126035161941164210) (lf 16644694136)) (node (lf 117108257235091) (lf 14430150867) (lf 3187075) (lf 117108257235091)) (node (lf 12013854883) (lf 6510321749) (lf 3506535) (lf 12013854883)) (node (lf 16174686377) (lf 16175145191) (lf 126454038577176) (lf 16174686377))) (node (node (lf 1122439) (lf 1044953874766020804) (lf 16577650871) (lf 131955757547606)) (node (lf 100615985488019) (lf 1540282755513507910) (lf 3375385) (lf 100615985488019)) (node (lf 56628003282983) (lf 106390194929471084095537232) (lf 3506553) (lf 56628003282983)) (node (lf 1396149973103861782) (lf 1630363545496281130) (lf 139649252048936) (lf 1396149973103861782))) (node (node (lf 1140957189) (lf 1794243) (lf 1720445434923434046) (lf 136354877866086)) (node (lf 720660063086346376) (lf 53332287332377) (lf 3473719) (lf 720660063086346376)) (node (lf 57727112241161) (lf 1876069) (lf 3539327) (lf 57727112241161)) (node (lf 1405189058262908968) (lf 130307833233612) (lf 15301640250) (lf 1405189058262908968))) (node (node (lf 5436088337) (lf 1712335) (lf 70927023808609) (lf 5436088337)) (node (lf 12819095703) (lf 16711885013) (lf 3342673) (lf 12819095703)) (node (lf 15704899755) (lf 9076870068535266164902) (lf 15436144742) (lf 15704899755)) (node (lf 140200551833775) (lf 132507192107217) (lf 16644595832) (lf 140200551833775)))) (node (node (node (lf 2483200005) (lf 125908377247941) (lf 1024101) (lf 17047347326)) (node (lf 14295441557) (lf 8043744303020015894674) (lf 3350935) (lf 14295441557)) (node (lf 2751766533) (lf 123709890928845) (lf 3309935) (lf 2751766533)) (node (lf 1499315) (lf 136905372803301) (lf 139648178307096) (lf 1499315))) (node (node (lf 1122313) (lf 1044953874766020744) (lf 141303956185305) (lf 125359358771296)) (node (lf 7896026205551489900678) (lf 9076798002144061571270) (lf 3522841) (lf 7896026205551489900678)) (node (lf 100617059377319) (lf 106390194929469984315408416) (lf 3375485) (lf 100617059377319)) (node (lf 105015642742935) (lf 15906726059) (lf 116560447045686) (lf 105015642742935))) (node (node (lf 647199) (lf 6241787981) (lf 141304358887615) (lf 16107143280)) (node (lf 972865490711117960) (lf 14564384981) (lf 3359035) (lf 972865490711117960)) (node (lf 89464347826477860678582280) (lf 1062977070778040484) (lf 12214919222) (lf 89464347826477860678582280)) (node (lf 34638576148527) (lf 62129856897071) (lf 17046683706) (lf 34638576148527))) (node (node (lf 14027071633) (lf 1712209) (lf 70926621089889) (lf 14027071633)) (node (lf 6509830169) (lf 15101272217) (lf 3490135) (lf 6509830169)) (node (lf 11879702695) (lf 66528037642343) (lf 1015815) (lf 11879702695)) (node (lf 17248542897) (lf 9445818464107210014928) (lf 17047249022) (lf 17248542897)))) (node (node (node (lf 13221568645) (lf 12027664488512300269574) (lf 16712130791) (lf 126458065109076)) (node (lf 30238247673875) (lf 121510599237781) (lf 3326217) (lf 30238247673875)) (node (lf 15369281699) (lf 69825498701911) (lf 3457393) (lf 15369281699)) (node (lf 12282388627) (lf 15638241449) (lf 116559507521576) (lf 12282388627))) (node (node (lf 92918464454789) (lf 876623) (lf 136905708339416) (lf 15033401440)) (node (lf 84628054144109948558278664) (lf 9076798002144061472918) (lf 3359011) (lf 84628054144109948558278664)) (node (lf 127005875364007) (lf 9445746397715736690848) (lf 3506557) (lf 127005875364007)) (node (lf 1107989974220161190) (lf 7584194667) (lf 126456051843126) (lf 1107989974220161190))) (node (node (lf 1302673) (lf 15906513101) (lf 9445881521099197104318) (lf 17046683772)) (node (lf 6241345557) (lf 136904298930391) (lf 3195205) (lf 6241345557)) (node (lf 792726454291169416) (lf 57731273252903) (lf 1695879) (lf 792726454291169416)) (node (lf 69823216705567) (lf 9372026984762365821102) (lf 14362001475) (lf 69823216705567))) (node (node (lf 14161207443) (lf 12396716465226540220432) (lf 17249067249) (lf 14161207443)) (node (lf 15100813471) (lf 14832853203) (lf 3408225) (lf 15100813471)) (node (lf 16040452263) (lf 62129454227497) (lf 100065759117336) (lf 16040452263)) (node (lf 565315) (lf 2023651) (lf 14362992726) (lf 565315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1622330c2110545 0xcca331c2c705a6 0xcda186c30d063a 0x13aa188c2790622) (w 0x412084930a4e 0x424a8492863b 0x124429a84a08927 0x36424ac00100b6)) (q (w 0x394071805301b6 0x36e1d1843a80a7 0x1422071c5450991 0xbcc21e44eb8a8a) (w 0x199e29d85388ccb 0x12a2334c3130665 0x125e272805b092e 0xfc40a8811306ad))) (q (q (w 0xada1f8c18307e6 0x4c41b143f3851e 0x139629684f28953 0x19b6158866b8a92) (w 0x1524266c52d0999 0x19c618f83328cdf 0x14aa339c3d507d1 0x65c0e0452b8a5a)) (q (w 0x142c29685488ceb 0x150e2a285428cef 0x142a269c49d09a5 0x150c28c450b8a5a) (w 0x19ee1f4844d0cf3 0xaf228dc6670a35 0x14ec27f467d851e 0xbcc21f45398a72)))) (q (q (q (w 0xd4e1a982a68cff 0x14142814681886e 0x107c1c3843a8a07 0x1a1620e843a8d07) (w 0xa6e204829b06b1 0x13a2343c4030349 0x16c12084a10a6a 0xf5e1eb83d30943)) (q (w 0x13262648545095d 0x1462274c1db08a1 0xb6421e46898a8a 0x38c260468b8842) (w 0x1a3e2a184fc8d1b 0xe742204691889a 0x107c1c384388d27 0x1a5e211843c8d2b))) (q (q (w 0x1a6617d82e50c61 0x1a6e04b82f101a5 0x10fa34ec18f02c9 0x1a7e323862b0842) (w 0x17262e485590021 0x42040c2930101 0x17ec03546a1811e 0x102415146a38ac6)) (q (w 0xbec17886228d4b 0x17762ee80108d4f 0x34a262c5350989 0x202354c2f1011e) (w 0x109c15d40818122 0xd1c35082a68d57 0x126c28046a18812 0x8d412d821a8937))))) (q (q (q (q (w 0x62c035425b846e 0x12ee24e84ba8d5b 0x1abe1378271046d 0x1ac60c5813702c9) (w 0x1aa359c1e50379 0x141429f40ed81da 0x1ade20181c48d6b 0x1ace09b86b303ca)) (q (w 0x1ae610182050469 0xbe406a46bb8022 0x83414646bd8206 0x70a35fc237046a) (w 0xd62360c133033a 0x1afc12d46c38422 0x107c21082248d7f 0x1b1e14982a68d8b))) (q (q (w 0x1b26111842b0579 0x8d411b820f0519 0x1b1421f46cb8d5e 0x12e629d84b88d9b) (w 0x110229dc11d02c5 0x108c21f46cf85f6 0x1b4e09b806a8da3 0x59a284c6890a11)) (q (w 0x1aa344c165021a 0x14da36ac1eb03da 0xe8421c46d78a86 0x5d41d5816c8db3) (w 0xe9c367416d82e2 0x5d618f845082e3 0xd5a1d5c4290381 0x8441aa46db868e)))) (q (q (q (w 0x1b7e0ed81ae8dbb 0x1b860bf817902c9 0x1b8e1ea831f08a5 0x90624784e70481) (w 0x8d2247c40508b5 0xa9a273c0410426 0xd141aa46e5812a 0xee420746e78792)) (q (w 0x1bae055806a8dd3 0x1bb6092821906b1 0xd0c108838906b1 0x1bc610b82a28ddf) (w 0x7f20b1c12502c5 0x13c2379c101031a 0x121421d44f18a8a 0xac0d846f5872e))) (q (q (w 0x4c40d646f78052 0x88c1c4836c8df3 0x70a37dc3430856 0x8541ac46fd815a) (w 0x1c0628284b48dff 0x1c0e21980c10a5e 0x101c10682d70545 0x4b40eb81ac8e0b)) (q (w 0x56608b81588e0f 0xfea384c133037d 0x32c0af470b874a 0x1c361cd84388197) (w 0x10fa387c0ad0381 0x2b415e471185f6 0x1c4e3468156857b 0x12da38ac3910871)))))) (q (q (q (q (q (w 0x14b4259449d893a 0x12d635a84b48967 0x6ba19bc0f7066d 0x27c24a44b78146) (w 0xbd4220452d8142 0x8d238bc3a10d6b 0x1c6617d83a70096 0x1c6e0d2840d054d)) (q (w 0x70c0e0817d01d9 0x1c7620082a281db 0x108c0e2815d0875 0xccc24d84f282bb) (w 0x126e05180f70562 0x13ce21283db06d1 0x1236299848d0001 0x644299c04902c9))) (q (q (w 0x1c7e217840e8323 0x58a390c55900d5 0xe641aa41638086 0x1c961a183688e47) (w 0xf1e1e383c50c89 0x117e23083fd08bd 0x1aa230c0ad01a9 0x1ab20f7c1ef03e2)) (q (w 0x79403541f1831a 0x97411741e583ce 0x274158425d84c2 0xbfc17e82b684c3) (w 0x6fc05586d285ff 0x9c41b746ad8382 0x4a40b046d384ea 0x1ca604e81b08e4f)))) (q (q (q (w 0x13ca10dc2030435 0x1292247c3db091e 0x100415f44a58a2a 0x9bc19f42b98572) (w 0x172c39042bf84e6 0x11cc23386588a2b 0xc0417e845c8e43 0x10bc05981c08e57)) (q (w 0x1cb618d82b68167 0x442397c0b10381 0x151426b4731868e 0x136626e84d889af) (w 0x16a000c4910001 0x28c1584491894a 0x10ac1118368894b 0x1cd61ea83628e67))) (q (q (w 0x8921f0c27507c1 0x9d41ef4225840a 0xa5e103829687bf 0x51a195c2730655) (w 0xcc0a041478066 0x50e01981428283 0x2da0a2c0330289 0xc405c40b78062)) (q (w 0x2d601880b48173 0x132146c26f0519 0x814362404d805e 0x19d621186748d8b) (w 0x9f2241c4830e2d 0xb410f427d84ce 0x8860168220843f 0x82a013c0270079))))) (q (q (q (q (w 0x99c13f403d83fe 0x82e13683d883ff 0x64213fc2f109cd 0x11c43714191874a) (w 0x129616284a487b3 0x1a8212dc6b904b5 0x81436644e78412 0xa6014852c8d43)) (q (w 0x62296c6b90d7d 0x128c02d40198932 0x16e253805a8933 0x3a2038c4ab00e1) (w 0x12fc08540e9897a 0xebe28983ae8217 0x1432085c5450215 0x148428f44a38a42))) (q (q (w 0x12ae28284f6894f 0x131a038c50500e1 0x137426144bd89ba 0x130e29a84de897f) (w 0x138a000c5350001 0x13ec02d44c78a4e 0x127e26d849e80b7 0x42104c2090021)) (q (w 0x91400842038406 0x81e1038010848b 0x42128c2510021 0x93c0084205840a) (w 0x136e2ec8010849f 0x4226ec5db0021 0x17dc00844df8b32 0x13de2f3801089c7)))) (q (q (q (w 0x4227dc5e90021 0x16c400845058bc2 0x144e2f780108a1b 0x4228fc5810021) (w 0x178c00845218be6 0x462f580108a4f 0x952006c00d04a9 0x3c12a4005800a)) (q (w 0x9562ad8254801f 0x88210fc201043d 0x9a410f42218402 0x8861348220843f) (w 0x89226ec55f09b9 0x9c4362422584e2 0x81601a82048a6b 0x95226dc55d09b5))) (q (q (w 0x154c26f42558abe 0x138e2be84e289bf 0x13ea27bc56d09ed 0x159c28244fb8ade) (w 0x15162b185dc8a0b 0x144a286c5570a19 0x154428f45138aea 0x14862bc85208a3f)) (q (w 0x42293c5690a4d 0x9c435040118ae2 0x14b6365852c8ab7 0xdae1b583ff06dd) (w 0x157613282630551 0x6522b1c345081d 0x1084316419580be 0x61c1f64569883e))))))) (q (q (q (q (q (q (w 0x3c00685128b03 0x16c61c6843a8b33 0x14822ecc41f0e29 0xb8c21c45db8332) (w 0x42e0b4810a8873 0x31c060803b0051 0x142cc4169838e 0x1776171843e8b33)) (q (w 0x1c322f0c3a10875 0x131c11045e385c6 0xf5422745e78932 0xdb40bf83de8bd3) (w 0x49c37f45eb86d2 0xd0c1c383568bdf 0x5f408681428be7 0x13c425745f78386))) (q (q (w 0x3bc03e80b48d43 0x2d609481bf0386 0x7fe0ff824109d9 0x90610e83d106d1) (w 0x13b620e84230b8d 0xfa22e3c4230875 0xf5433d46b98cf2 0x83c391467b86f2)) (q (w 0x1b161ea844c8d7f 0x1772365c39b0bb9 0x7d40df45dd8722 0xe6c32446cd832e) (w 0x9ec03846e38836 0x1132038c03b0312 0x1c238bc26d04d6 0x61c0ab407181f6)))) (q (q (q (w 0x81c104840e8e47 0x99c13683ea8e6f 0x54400a81568e73 0x140068010802b) (w 0x148239dc60b001e 0x184c0078005001a 0x1cfe0ec81ae8e7b 0xd6a3a0c4150c49)) (q (w 0x4ac0a84743868e 0xe40ac4745822a 0x124e3a2849302b3 0x180c2f2856b0941) (w 0x155637b85548943 0xeaa37bc19b0a19 0x76c22743ab83d2 0x1cfe050873e8e8f))) (q (q (w 0xa5614a819b081d 0x1d260ec81d70931 0x76c37c866f0bd1 0x1d3623e86848e97) (w 0x76c0ba866f096d 0x9ec13c83d68e9f 0x144a13cc3ed07d2 0x6921ebc19b0332)) (q (w 0x108436543ed832e 0x1a46348832e8d97 0x50235ac39b0d69 0xdb41b4875182fe) (w 0x71c3a74753883e 0xabc120844c8eab 0x1132120c4f10a86 0x12cc2804757863e))))) (q (q (q (q (w 0x140628d83e88967 0x19e6226867907cd 0xd643acc409054d 0x67c101475b8422) (w 0x4fc375475d833a 0x1bae0f281bf0382 0xe601c8087018d 0x19223afc4a3099d)) (q (w 0x17dc33a47618836 0x4bc24b821e8bef 0x10f2097c36306c2 0x6fa24bc42305ea) (w 0xb641f94763832e 0xe9c21f47658842 0x1da610c82028ecf 0xa9a3b5c4110ba9))) (q (q (w 0xbbc153476d8422 0xa4c3b8c2110edf 0x174c093811f0b92 0xd0c1b647738ed6) (w 0x1dac17785d28eeb 0x66c0cc87688eef 0x1ddc3b4c1a50e36 0x1d5a2acc7730ab2)) (q (w 0x105c2ea47738d72 0x17522acc5590b9e 0x1de62e687778832 0x3dc06045598ab2) (w 0x174e3b585d28ef7 0xd1c3b5c11f0d85 0x175420b85cf0efb 0x3023bbc7770b9a)))) (q (q (q (w 0x10f2350c2b10d42 0xe6c2e7477f85d6 0x174c3bb85d5082e 0x24404c85c88b9f) (w 0x15663bc85cf0ab2 0x30e0d884c90185 0xd8221cc4210871 0xbbc38a44c98a12)) (q (w 0xf0c1f445c9883e 0x107c1c9843a8b9f 0xfdc0bc83e08ba7 0x84c372417987f6) (w 0xa9c00f80d28dcb 0xdc06a401f812a 0xb8c112471582ae 0x27433684528eef))) (q (q (w 0x114e0df81c303aa 0x1344336c4ab0561 0x1e0623e843c8ef3 0xd8239ac3730e69) (w 0x7023c1c37307aa 0xaf415c840d08b2 0xb8c3b342bd815a 0x1e161c9836e88b3)) (q (w 0x140c3c3c0f70cd1 0xbbc21f47898a7e 0x10ea3c6c3a70f17 0xbbc36c478f873a) (w 0x1e4621186648db3 0x1e4e20e847d0cc9 0x1e5620f8387087d 0x36a3cbc401054d)))))) (q (q (q (q (q (w 0x11023ccc41d08f2 0x108422c479b890e 0x1e0620e87808f3b 0x1e7e2f483d50d71) (w 0xcca227c6b9089d 0x502228c4510d1e 0x13cc1b7834b02fa 0x10741c683db091e)) (q (w 0xe3620f85dc86df 0x123e096812b0929 0x1e6a24ac4210f19 0x13f43c344f385ea) (w 0x1ae61d384f28bbb 0x11f43d0c3a70875 0xb6421f47a3883a 0x1e9e09b87628f4b))) (q (q (w 0xd0c37d87510e65 0x1ea60c781608df7 0x1baa3d5c0ab01a9 0xb6c33e46eb885a) (w 0x7123d6c0ad085e 0x62c0f2806b0156 0x5f408841c5831a 0x1adc0de417b82f6)) (q (w 0x3dc18f8668837b 0x105c2c686370c56 0x174a334c54d0a06 0x1aa35bc1390d9a) (w 0x1cdc0778181007e 0x102c1a581c3037e 0x1b4c3c2836d080a 0xfe01781390726)))) (q (q (q (w 0xd240df845707bd 0x1ba41ef43498816 0x115c0e1807f0692 0x1fe0cf81bf0302) (w 0x190431f84690c75 0x115e0ce82048693 0xe9c369c04902cd 0x1e1602581668dd3)) (q (w 0x2bc0e047af874e 0x1e6c242828c815f 0xe9c160843e8f63 0x162c16185888f67) (w 0xb1431447b58b0e 0xb2430c4629859e 0x1e6c3da86290c36 0x10843d946298582))) (q (q (w 0xd8a3d9c3a70c52 0x1d5c33b87b586e6 0x162c2c8867787aa 0x163c2c6879b090a) (w 0x110423285970b12 0x1ee620b86328f6f 0xb243ddc4170c7d 0x76c0da47bd8f72)) (q (w 0x15a41648638836b 0x1e6c3de47bf883e 0x1ef6160843f0842 0x1a7c3cd82c90c6d) (w 0x108436187b70f7a 0x10fc1ff841d083e 0x4a421882c10f66 0x1ece0c183a702c2))))) (q (q (q (q (w 0x18dc1ea86690ead 0x1a7e324869f0c86 0xf543da866d0a1d 0x105c328466d863e) (w 0x1f0620f80a30cda 0x1eea3dcc4210f71 0x10c434f87b90f82 0x11042328421083e)) (q (w 0x16ec33b85bc8d3f 0x108c34f85bf0b72 0x11042328421083e 0x171420c85b68b73) (w 0x1d5c1ea861e8cef 0xc7c2788543094a 0x126a2eec31f0bba 0xc7c2ee8625061e))) (q (q (w 0x1a7e20c86188bbb 0x186a2eec5dd0c66 0x1f0631f87b98832 0x16e436186770bba) (w 0xe9c220879b08ca 0x108420f842307fe 0x1eee3dd86368bbb 0x5f43e1c10703f9)) (q (w 0x2c0a387c580ce 0x10d43e3c1a50136 0x1ba42ee82ef05ea 0x59c02181610252) (w 0x100c3d983a70306 0xf8221ac41f0846 0xfe40bf85dd8762 0xbd43e347c987f6)))) (q (q (q (w 0x100c3e5c44105de 0x11423e6c41f0846 0xc4c3e7c0f703b6 0x18bc31d831f0ab2) (w 0x121c24286570b82 0x1ba421a87cd08ca 0x60c0b3804302c2 0x108421187b3074e)) (q (w 0x196424287cc886b 0x12d405f47cd883a 0x190418980f70892 0xf143e58465090e) (w 0x694041865f0f9a 0x10d427686350146 0x1074211841f0842 0xdc0b086e90806))) (q (q (w 0xe9c0c181670086 0x2bc03540bf8f66 0x10d620c8626815f 0x1e8423e865f0f1a) (w 0x79405744b5817e 0x3ac0ae40af833e 0x4dc0f2806b03fa 0x19d42e240eb8066)) (q (w 0x26c187807d0936 0x18fc23281a503ea 0x14820aec625090e 0xc7c0ae810f0336) (w 0x116424386330c7e 0x5761d3878d0876 0x17ac051866d09f5 0x94428284f70a1a)))))))) (q (q (q (q (q (q (q (w 0x43c0cd83590a4e 0xcc094840b032e 0x5d2087c44b07c6 0x28c0ed81b50cde) (w 0x19dc34f87b9036b 0x7d404d807d0cea 0x89c2ac810f034a 0x10fc22c84870452)) (q (w 0x4a40ae84690876 0x60c0b3804302c2 0x2fc3c687b3074e 0xc4c228409b896a) (w 0x43e30d8625063e 0x18ea0aec4850c41 0x2bc008449b890a 0x6d42e08133026e))) (q (q (w 0x12142ac862f0c16 0xcc09486e90936 0x116404d804302c2 0x60c0b3843f05ea) (w 0xe9c05f843b08ca 0x11f42428658815f 0xe9c21d80af096b 0x1f2204dc09b017e)) (q (w 0x8b406d841d083e 0x58424283a70882 0x2be1d3818302ce 0xffc36184190b0d) (w 0x2fe1d387b7087e 0x165405f841f087d 0x58409483a708fa 0x26c3ce8183074e)))) (q (q (q (w 0x36e20c8594817f 0x2fc27dc2ef0b0e 0x15241ec40bf8136 0x1ed4336850b0356) (w 0x163c1ac83d50b1a 0x15fc21d85d307fe 0x1624342859701d6 0x8a417a82e30b16)) (q (w 0x2bc2c880bf0882 0x4a43d9809b0b0a 0xe9c374816102ce 0x13ec220409b8306) (w 0x48c2c640af874e 0x1ec205fc09b0836 0x8bc11a825f00ea 0x105c2c682110dba))) (q (q (w 0x15442ad80af0b2a 0x1e341ff82ef074e 0x116a057c0bf0b0e 0x1d8205fc1eb07ba) (w 0xbbc31280eb8246 0x6ae04d83a70882 0x1064114c4170c39 0x1104177812309f7)) (q (w 0x6ae0d5809b074e 0x1436017803302c9 0x3ae04d841901d5 0x80a31bc4170c6d) (w 0x19be15282a30122 0x17a233bc4850021 0x19142ac866903b6 0x105c2de8643090a))))) (q (q (q (q (w 0x192a342c2c908ca 0x1a163428761882e 0x18dc34284170c55 0x10fc20e841f0842) (w 0x1e8617782288d0b 0x1f3a342c4870d0a 0x18fc2ac82c9063e 0x18cc2e2865f090e)) (q (w 0x1004232866f0616 0xe9c21f8421083a 0x2bc342862505de 0x6ac1d381830a1a) (w 0x26c09181210236 0x1243d840af81d6 0x198411a822f04ca 0x3ae1d382110dba))) (q (q (w 0x1912286c4850c5d 0x121432b4685890a 0xdac03f803e8f63 0x10fc09c8165044e) (w 0xf6201fc3a70846 0x2742a481c103aa 0xf543da866d0a16 0x89e20c861c80ff)) (q (w 0x26c091878d09f5 0x1fa3d9c0af0846 0x192431986510252 0x11f4366863f0cbe) (w 0x114a366c1970846 0xc7c03f83d50252 0xfc3d986cc80ff 0x48c0d5818307c6)))) (q (q (q (w 0xb0421184590136 0xe9c05786d105ea 0x121420d8620807f 0x48c34284230f1a) (w 0x26c0d580af007e 0x26e3ce850c807f 0x1912057c4f104c1 0x1ec409181ab882e)) (q (w 0x6d40fc872684c3 0xe9c17786d10b82 0x1882229c55908ca 0x98422984598832) (w 0x12d43d8809b0b22 0x26e24284870936 0x1f1a114c1230451 0x1ea437481670086))) (q (q (w 0xbd417785d30b8e 0xe9c21d84030882 0xa2c3e24261831e 0x1f0a229c7c9028e) (w 0xec41f080670302 0x64411683f907f6 0x98408d845302ca 0xbbc22c4191831e)) (q (w 0x642116c3a70882 0x110417a85d30b8e 0x6461d3843b083a 0x195a116c09b045a) (w 0x26e04d822d0322 0x15240c8c1db02e9 0xc7c25284e50ab2 0x13cc31f422d8c66)))))) (q (q (q (q (q (w 0x17143ce83a7045a 0x152c25385ce84c3 0xdcc33681a907b2 0x3ac31f86490592) (w 0x14d41ea84410f36 0x15e432880a305de 0x1e741d386330c4a 0x98420f840107fe)) (q (w 0x98604d85c5007e 0x189417a822d0c7d 0x1714130878d0ece 0x98620c822d8f3a) (w 0x17a431582c90cd1 0x19a40ba43d9882e 0x18dc1ec87bf0ad2 0x76c3d081230f36))) (q (q (w 0x48c3ce83a70ab2 0xf643c6822887b3 0x186c07b810e8453 0xf663148619021f) (w 0x1eec16487bd0c55 0x7e40b081290b72 0x1e3422083ff0d86 0x76c35c83d905de)) (q (w 0xe9c13082290ab2 0x586116809b0f3a 0x100407584170b79 0x1e34220855b07fe) (w 0x155c20c85b705de 0x5861d3822d02c2 0x15f411280eb0ec1 0xffc200841d083e)))) (q (q (q (w 0xe9c177878d0882 0x1d3421a42298f3a 0x584114822d874e 0x8a43a6865e8453) (w 0x197a0b0c3a702c2 0xd22114c64108ea 0xbd420e822908e2 0x58423284410876)) (q (w 0x58604d83e3074e 0x1132114c4190c7d 0xc7c1ea82b10cd6 0x119420c86330ca2) (w 0x1a4413d849084c3 0xf5418981dd03be 0x158430f810f063e 0x98431286190bf2))) (q (q (w 0x15640e0809d0f82 0x26c3ce81f50d6e 0x1194211878d032e 0x1b4417a82c10b8e) (w 0x69c0e784d5074e 0x43e0a4843102c2 0x43c3a6822d0cbd 0xe9c0b084230f1a)) (q (w 0xf040d4844e821f 0x16341ea83730f6e 0x107c2bf80eb0b1e 0x1b442ad83ff0802) (w 0x161c177878d0882 0x26c01f83a70832 0x1e8c2cb879d0aa2 0xfe0878595021e))))) (q (q (q (q (w 0x10742c584710b2d 0x1194220843b05ea 0xe9c04d810f007e 0x10c0928166807f) (w 0xdcc1ea87728087 0x3ae28483e88137 0x1122092c19d0e11 0xcc0e141618a72)) (q (w 0x48410341a98062 0x13241f341c38236 0xf4c0b583ae839f 0x776235844c82d7) (w 0x4841f6801b02cd 0x77e21087a482cf 0x2ce0f280b300d5 0x58a116c38b0ee9))) (q (q (w 0x6343694163873e 0xd260cf851284c3 0x18c21abc3ff06ad 0x6921d7c623051e) (w 0x121c220809106a6 0x138c17584010806 0x105c32f4353883a 0xf6620e864b07a7)) (q (w 0x2e406a435386a6 0x1daa229c05f008a 0xd4c1ec839b07fe 0x14c0eb81ae86a7) (w 0x12e407280510bae 0x30425784b101c6 0xc4c30a857b0bea 0x43c2d740c181ee)))) (q (q (q (w 0x28c16480c1038e 0x25c27185970212 0x192a060c0830122 0x30420084170ee2) (w 0x108431a83530c82 0x107432f841d09da 0x28c164877a8183 0x42623a844881cb)) (q (w 0x1b0a087c0750099 0x1dba0d7c3ff0736 0x30420080250042 0x100c04c81a48043) (w 0x692010c0210182 0x10d2060c0930242 0x107432f841d0042 0x75e03e80d48043))) (q (q (w 0x14d2112c0350449 0xd43bb4353806a 0x10d6307859887b3 0x126a22cc4210bc5) (w 0xf2c35f4491890e 0x2fe23f80be8937 0xdba021c39f0085 0xe2437d436f88f2)) (q (w 0x3b60d480ec894b 0x123a258c6af0a59 0x11c404d448f8056 0x124e0e384928137) (w 0x1fa13cc73904f1 0x9d41b5407f88e2 0xb0c03f44b584e2 0x12e602280ce80ff))))))) (q (q (q (q (q (q (w 0x1b7410882f10eb1 0xf2c1e4873c89ab 0x13ce1d0878a89db 0x1cdc128824f088d) (w 0x14d617c84408a5b 0x145a29cc40508b9 0xec062405b80b6 0x66437b40fb81f6)) (q (w 0x156e0ed81ac8a2f 0x16942d483730b4d 0xdd41bf864c8ad3 0x190c1bc86448af7) (w 0x1cb22b4c5690af6 0x150c3c186c5043a 0xa3c312457b89d6 0x27e04f81b08aff))) (q (q (w 0x9c413a841f0e49 0x6641b481468b2f 0x1a413a840b032e 0x1044309414784e2) (w 0x1ec0d845998c1e 0x16be21783f280f7 0x171a2dcc1e908bd 0xd2c0a045d3890a)) (q (w 0x9d420f8369096a 0xf3a0a0c27100d2 0x9c61268243069e 0x69415082b5052d) (w 0xd1c0868359081e 0x19d40df81430016 0x92c03486d1032e 0x17ea005c4230b2e)))) (q (q (q (w 0x121422082ef0832 0x9c430284ed072e 0xafa034c60b0496 0x9d42dc42718206) (w 0x1a42cc427384e6 0xa5e139861680d3 0x1c3a150c1310365 0xe841fb42b5885e)) (q (w 0x9d41378069090a 0x9c2034c60b0b32 0x9c62c2826f85f2 0x181a13ac3870b2d) (w 0x10f215fc60500fe 0x552173c42105ce 0x17ea1a5c1b10d1a 0xbbc1cd8391057e))) (q (q (w 0x10f40cb85c700d2 0x17fa14bc2970846 0x108c21e829705c6 0x15240ee8612852f) (w 0x4c43da831f0a16 0x1814303802107aa 0x1b3c1cd8391087a 0x161417385ff05f6)) (q (w 0x1a414b85b5038e 0x16d40e38270852f 0x180417a843d0846 0xe6c3024271852e) (w 0x17fc2fd860700fe 0x1a417182ef0722 0x171c24b86010846 0x9cc30b8697032e))))) (q (q (q (q (w 0x11c43a5855884e7 0x10f41c880210c0e 0x9bc30082fb0d9e 0x9cc2da827100d2) (w 0x28c164866c84df 0x181c30285ff0262 0xe441cd80210842 0x16d40348441087a)) (q (w 0x9be137858504e6 0xbbc2fd84190c25 0x1d542ac426f84de 0x9be137860084e3) (w 0x184c20b86b50c09 0x1424254426f84de 0xde40c383c507d2 0x184c232806907aa))) (q (q (w 0x9ce137847d0c2e 0x9cc30383910281 0x19ca0a0c1a70292 0x9d4005860706e2) (w 0x105c302400b80d2 0x14f4253800b04e7 0x7d422383130892 0x92c1268187078a)) (q (w 0x1804232814900d2 0x11f430b8613090e 0x2e0a085b504de 0x47c0938293040d) (w 0x19fc3b486810283 0x6c2125c09705e6 0x2c2cc426f891e 0xa5e208860e8017)))) (q (q (q (w 0x66c0a3816309b9 0x48c1ce81a50332 0x16720a3c00b0b3a 0x59c296400b8016) (w 0x4940cb807d03f2 0x7540ed85b50cea 0x2c2e5844b0abe 0x496189844880fb)) (q (w 0x93412183cd06ad 0x2c091806907c6 0x199c1e2812482c7 0x18042f481258a8e) (w 0x51c3c7848700fa 0x181c30b846902c6 0x1a41ce82750e9a 0x184c14b82730016))) (q (q (w 0x1a603683ea8017 0x19fa036c31f0ef1 0xcd203ec393083e 0xaaa0a3c33304ae) (w 0x1cc02641638422 0x59e1d0844080e7 0x1aa121c2d70cc1 0x2c076406b8016)) (q (w 0x93600586ac81db 0x7ba12bc00b0da9 0x2c0f241ef8016 0x3e005800e83cb) (w 0x12006c00b0019 0x2c37540058016 0x2ce00580b284e7 0x7c20e2c00b0389)))))) (q (q (q (q (q (w 0xa3c121400b8016 0x90e1dd811083e3 0x103a0cec19d0691 0x3c1014275868e) (w 0x86410b8255001a 0x67e0cf8456842f 0x144a10cc4430ac5 0x1aa0cec19d0e5e)) (q (w 0x4cc29d4047808e 0x6a40f7824c852f 0x9361d782a683df 0xafe1e583c90869) (w 0x3f608080fd00d5 0xb9e222832708c5 0x59609c81c502c9 0x1cda0e2c19307f5))) (q (q (w 0x144a193c0910132 0x144a1a4c11b0242 0x7021a7c08d0126 0x123425640af815e) (w 0xebe13485e6872f 0x11a1ddc31f055d 0xeec2ef4047805e 0x106c32343bb8402)) (q (w 0xf3e04981a48793 0xfde20884130c91 0x135222bc5030a5d 0xe6411744638732) (w 0xa2c11b448d8422 0x35403b80ec892f 0x85435d875d0152 0xe7c14b8237046a)))) (q (q (q (w 0xe9424b40778096 0x8441cf8234842b 0x25410242978096 0x2a406944978d52) (w 0x13ac1b144ad811a 0x70c10182a6896b 0x69406080310236 0x12c256809701a6)) (q (w 0xf2431140c1832e 0xda408687508237 0x5401341c386da 0x47c0938512802b) (w 0x96c0128234804f 0x4c41bd8362804b 0x12b61c887108793 0x1b7225ac3d50969))) (q (q (w 0x2340d244dd8736 0x25427345098336 0x1bbc0a082a68a77 0xe9c36841418422) (w 0x127e24f84ee8abf 0x86c0268075045d 0x47c36d421b84b6 0xd261a485aa89df)) (q (w 0x10fa2b1c04501ad 0x1bf21c9c41f0726 0xe0c0ab4585885e 0x1666216864e8b2f) (w 0x14d228bc1970a2d 0xd4c3c54535890e 0xb9e21382e68b3b 0x5d225cc1010971))))) (q (q (q (q (w 0x12410a45b588d6 0x16e617886e4842b 0x12a21d7c02d075d 0x10bc15e45cb86ea) (w 0x676217819c857b 0x5aa0f7c42903dd 0x10b40b2416b877e 0xb4015836482cb)) (q (w 0x24c09381a4877f 0x166621185988baf 0x1d6a2efc0950021 0x19f229dc6c30a76) (w 0xf2c1aa45e38842 0x264048851286ab 0x179e03684b68797 0x6be3b38123035d))) (q (q (w 0x13400e801b0eb5 0x84411a822f00ea 0x76177839b0037 0x179e05182c90bcd) (w 0xffc2028347064d 0xe7c09183590eb6 0x24401343598422 0x17d616486708bd3)) (q (w 0x147a2fdc1970569 0x5422ffc0070006 0x10e2300c37f0232 0xca422e4605874e) (w 0x181e02482328653 0xf32305c28b0e15 0x85c1aa460f84ca 0xd560518632842f)))) (q (q (q (w 0x82a309c6ed0a41 0x35a02dc26d00b6 0x812105c09705da 0x185e377811f024e) (w 0x18a6093811f040d 0xeba300c1870c01 0x29e15882af014e 0xbbc00e83530e19)) (q (w 0x190604480e4875f 0x1122334c28b07f1 0x107c256466b878a 0x5e61418178895b) (w 0x190425780e30361 0x1cfc13744af8146 0xacc27280e884df 0x17da06cc32101b2))) (q (q (w 0x13241f440e9832e 0x6240ab44c987aa 0x80c10382a28bef 0x9540078005001a) (w 0x19c620e86d884ab 0xa9a339c1fb01ad 0x25c105822b8456 0x1dfc08185350802)) (q (w 0x82e179863b0922 0x19141de839b09a9 0x151c33384170892 0x195c23585b50626) (w 0x25c10587930cb2 0x6ac3d8420b8c5e 0x1884105868b0d96 0x82e1d086ce8357))))))))) (q (q (q (q (q (q (q (q (w 0x82a26ac41f0b61 0x6ae0d58535890a 0x16c618984750cd5 0x45608a81170639) (w 0x1eb4360849701a5 0x12c16d842f015a 0x45e20b864281a7 0x1944211878b0736)) (q (w 0x187c20c8650863b 0x1044328431d863a 0xc7618e864f092f 0x33a33ec4110c9d) (w 0x23402586b301fa 0x109c22d467f8152 0xbbc20c861e8d03 0x1a1624283a30882))) (q (q (w 0x1bd4010846b0ea9 0x1a2c31684170c86 0x169c24284190c3e 0x18e22d3c5bf0d0a) (w 0x194418e85a70906 0xffc29c45a78ba2 0x19442d3867c8a73 0x125c29a864e8b4f)) (q (w 0x190a24bc5a70b1e 0x194433e84170d96 0xbbc3c045a78c5a 0x106430f867d0c5b) (w 0x1ad432146858ca2 0x10443278487082e 0x3dc22846438ca2 0x190c31c8313063e)))) (q (q (q (w 0x16fc2e881db0b4e 0x1a143298469063a 0x125c32686510b1e 0x121c1d781168d0b) (w 0xb1431c86b90c3e 0x104432786850592 0x45e2d386510b1e 0x16d2115c4010455)) (q (w 0x190c31c85b10dae 0x174418e85bf03b6 0x169c24b864d0ca2 0x19443c0867c858b) (w 0x193a162c2c50ca6 0x1944162841105f6 0x61c0ac4117822e 0xb161e2858082b3))) (q (q (w 0x1b72040c19b0101 0x92c332431d8732 0x844178853a8497 0xfe42ee860a892f) (w 0x14ee1458061074a 0xa5a172c2e508c1 0x334359429785e2 0x1acc07e40cd81fa)) (q (w 0x118602580ad05ca 0x6a20c0c18107c1 0x6a62ab80030a2e 0x15d41f0c4110af1) (w 0x155c0d484230a2f 0x13a627485148353 0xac228ac74f0a29 0x6a40518557863e))))) (q (q (q (q (w 0x15e620c85788b03 0x163e1f084830ae9 0xd401783a1046d 0x1a722d3c3e10aea) (w 0x15d41d18033005e 0x1e642ba45bf87c2 0x12bc2b345d187c2 0x17fc2a282e3038e)) (q (w 0x82c36c82830b4e 0x10740048003000e 0xdbc08b813108f2 0xd41f08575034e) (w 0x149c2e885530352 0x2400180070b1e 0x9241d0817886df 0x24001867706ba))) (q (q (w 0x15d41b7800707c6 0x13542b7417987c2 0x24001867702f2 0xf8400383e30aea) (w 0xde41b5856e82f3 0xdbe01a803306e2 0x17fc28784ab0b01 0xbec1b185270ace)) (q (w 0x8d414082c105c6 0xc003820f0466 0xf842ba802f0012 0x15f42b883d506de) (w 0xcc1b581170262 0x5e412483df006a 0x18021b7c1a900ca 0x4c439a8511097e)))) (q (q (q (w 0x96a2c0c1a90a1f 0x71c2a8869b05f6 0xc41b7856d0b02 0x15d40d4802f0006) (w 0x45c2be857107c2 0xf7c01a803306d6 0xce03281790492 0x71c2c0839b0ad9)) (q (w 0x15f41f085750352 0xc7c2a484e884b7 0xae439a85670a16 0x11c41cd82fb0ada) (w 0x154435e85270656 0xc4003813104b6 0xd401780090006 0x15d4032806300ba))) (q (q (w 0x96e0d4857d07c2 0xcc12d83910add 0x15c412383e10aea 0x1e042ba403382f2) (w 0x18b4351425b87c2 0x194031805d0af2 0xce1f085750066 0xae61f086b90ae9)) (q (w 0x12c2195c0330aa6 0xbc00183a705c6 0xf842ba805d006a 0xcc2a9832b02f2) (w 0xf843a6857486d7 0x15f4238851486df 0xbec2ff803f06de 0xdac2b383a70962)))))) (q (q (q (q (q (w 0x18c02e8035005e 0xf842ba81a900ca 0xcc2a981790ae2 0xc003832b0a4e) (w 0xbec11840338012 0xf842ba8035005e 0x1544019825f04c6 0x71c09884ae82f3)) (q (w 0x15142b38553022e 0xbbc17183a70722 0x149c0bc82310466 0xbc0048003000e) (w 0xf842ba81a9006a 0x5e6019825f04c6 0xd401782f50461 0x97c13183e10aea))) (q (q (w 0x45a019c1790066 0xe1408b41798d06 0x8961ae822484bf 0x45a195c343022d) (w 0xda408b434387b6 0xdae1b6811686d3 0x5120a1c35d0285 0xe3c08b414586ba)) (q (w 0xe161c4811686db 0x45a1c4c391022d 0xe5408b438f885a 0xe2e1c581168723) (w 0x45a1cac41f022d 0x109408b43db8856 0xe1e1c3811687c3 0x45a09cc139022d)))) (q (q (q (w 0x4f408b42238446 0x4d609a8116827b 0x45a09fc13f022d 0x1b2408b441f8d2a) (w 0x10ae3778116884b 0x45a216c5f3022d 0x1d4c08b427384e6 0x906120811689d3)) (q (w 0x45a28ac795022d 0x129408b45518b92 0xe361c68116894b 0x45a2a9c5eb022d) (w 0xd741ec45678e66 0x8b6116811687b3 0x45a2b4c35d0ad1 0x59408b407d80fa))) (q (q (w 0x70e0e1811682cb 0x45a0a0c141022d 0x176408b43938726 0x15be30b81168adb) (w 0x3a2256c4ad022d 0x135408b40e986ba 0x13561ae853a822f 0x15c20c0c35d0301)) (q (w 0x71c2c0435d8b7e 0xc401786bd0a3e 0x2400380030a2e 0x121c35a453b8352) (w 0x154410d45718a2e 0x15c427b853b0712 0xcc01a825b09c6 0xc004800709be))))) (q (q (q (q (w 0x121c018802f0d7a 0x120c008421b8a2e 0xc00385170436 0x145c17a82b90012) (w 0x1a8c20c85208437 0x1c02e806500c6 0x178a12dc0090006 0x145c01a803105b2)) (q (w 0xc00386768573 0x138a16cc5170012 0x2400180070c5a 0x42241c25b0a2e) (w 0x28c16484f70cda 0x110428f801d0742 0xd401780310d36 0xae4282821b0a4e))) (q (q (w 0x120c12d851705de 0x1c26f81a90262 0x1cd2008c0030012 0xe6c2a584f70946) (w 0xf5429084b103ba 0x4c400882d9090a 0x137c02e8035005e 0xc7c28b82ef0352)) (q (w 0x149c12d82b90a0a 0x1c00184830436 0x121425840118012 0xbbc00883890aa2) (w 0xd4017800304b6 0x4610d851700ba 0x1743c684190d45 0x145c290806500c6)))) (q (q (q (w 0x2400380030022 0x18e3a785588063 0xc42108505007e 0x11c428b81a90a3e) (w 0x441ae836f09c6 0xc003821b0a4e 0xbec11b40038012 0xa3428b8035005e)) (q (w 0x86c02e80110b7e 0x441d380030066 0x7ac22f40038a2e 0xa2c303400787ba) (w 0x10dc2a94009874a 0x87c1b24011890a 0xc6001806a805f 0x95a019c00309cd))) (q (q (w 0xc0f240358006 0x196001824480bb 0x942035c003040d 0xc35d41a98006) (w 0x796001824e83bb 0x80a103c0030411 0xc3b442038006 0x86e00182728413)) (q (w 0x19ba059c0030165 0xc296421f8006 0x2e001800a848b 0x592127c003064d) (w 0xc07e41658006 0x1de001807681fb 0xd620a0c0030281 0xc31442518006))))))) (q (q (q (q (q (q (w 0x96e001867e84af 0x125a125c0030495 0xc06642738006 0xe0018460819b) (w 0xae632a81ab0b21 0xb6614783db081d 0x342193c4190f61 0x15ec1c64359812e)) (q (w 0xc21aec42105c6 0x2ac0de436f8156 0x7de0fb800b07bb 0x35221bc05d03f9) (w 0xca40184461808a 0xb5c2124329806a 0x120e0cb85d6884b 0x125e2b780910281))) (q (q (w 0x1b2c11281af0039 0xa6a258c0bb0a2a 0x12c214dc29304ae 0xe2421f44b185de) (w 0x138e17784df872a 0x1ee431f84b10c6d 0x7d433a44b18c7e 0x12c4256858a83eb)) (q (w 0x108c05480e889cf 0x12c417d858a81d3 0x147e1cd843e8a2f 0xbec28f45178a2e) (w 0xf54234844e8a3f 0x113e1bc83c5030e 0x113c31d84910415 0x145c010855903b6)))) (q (q (q (w 0x149c27380e90b76 0x18fc09181270b46 0x3a63dd84b10b16 0xbec02086730879) (w 0x149c1e780930806 0x12c42c580e90a12 0x69408f87ba8083 0x162c114861b012e)) (q (w 0x10602081990962 0x592074c347040d 0x18f20b2c3910096 0x10631f80410822) (w 0x7f2103c2f10281 0x1c22f80fd07e2 0x4042b140078a72 0x8a61cc86c28417))) (q (q (w 0x124c0ab803b0931 0xca62228328879f 0x3f409b80cb0d65 0x84417880328197) (w 0x9a413683608067 0x11e623c867087e3 0x12461b3875f0361 0x152438b847d0c29)) (q (w 0x19e2258c46509ca 0x9ac136826708d2 0xbd617a804089cb 0x139e1ed822306d5) (w 0x3c006800509b5 0xba6174804089b7 0x10223dc47b0081 0xb7c02042eb85d6))))) (q (q (q (q (w 0x1206240804085bf 0x102243c4870081 0xbb402042f985f2 0x1226244804085db) (w 0x102140c2810081 0xa140204317862e 0xc961928040850b 0x10219cc3390081)) (q (w 0xa240204287850e 0xcee19d80408513 0x10217bc2f70081 0xb8402042dd85ba) (w 0xb5616a804085c3 0x102081c1030081 0x3fc0204315862a 0x416082804081ff))) (q (q (w 0x1021a0c3410081 0xcfc020433d867a 0xa36196828c8083 0x41a18cc32d0631) (w 0xcb42454107865a 0xcfe03080fc865b 0x85a0d7c2ef035d 0x11f40084217848e)) (q (w 0x36607a80d88023 0x9ba07ac4690991 0xa1c1fd426f838e 0x108416f843c87f7) (w 0x122e1e2867885bf 0x9a413383c1039d 0x1b720e7c61104da 0x43a264c3850656)))) (q (q (q (w 0x8bc0918127012e 0x8442158141046a 0xdc4087c2e9092e 0x166c17586928283) (w 0x5041bb83790c1a 0xdcc2a8860c8283 0x5060a0860306fa 0x13941b9c7810c29)) (q (w 0xf04209860d05d6 0x18240a086110c06 0x184423483728783 0x125c38b8372892f) (w 0x4c41b3850b0a92 0x1a4c20f85b30b36 0x9b413482eb0d2e 0xf141f343678282))) (q (q (w 0x1824308826d04ce 0x146427583f086e7 0x1834239814106e6 0x184430483c106ce) (w 0x43e1c2810e8283 0xcf20a0c3c10282 0x180a142c285062e 0xf063088373882e)) (q (w 0xcf4373831509b5 0xa1414382110732 0x5061e0814105d2 0xa1617e83050545) (w 0x136c18b86a50935 0x8441cc86e7050a 0x18320a0c14105d2 0x5060a0860906ce)))))) (q (q (q (q (q (w 0x504182c4110c21 0x18320a0c61106e6 0x121c306433d8882 0xd9c1bb810e86cf) (w 0x1541be84a10282 0x8f411d805900ae 0x122c0a08367047e 0x120424486150c12)) (q (w 0x9b4133814108ca 0x6920a0c61104d6 0xe343064267849e 0x1b2c306426d860a) (w 0x13cc3044367860a 0xd9c3018375039e 0x10843b3859b04da 0x9b6182860d05de))) (q (q (w 0x13cc1b881cf0c11 0x183417784230da2 0xdc41f841cf860a 0x13d425884a3067a) (w 0x73c2d980a30566 0x1834177826b04d2 0x9b42fe82c9060a 0x183417784df0282)) (q (w 0x89400e41cf860a 0x73c2508515035e 0x15c02a80bb04da 0x8fc11e823b00b2) (w 0x156182860d05de 0xbbc10887970495 0x160c1b98057812e 0xc14306861100aa)))) (q (q (q (w 0x185423c860880ab 0x183402a846b08ea 0x1563088141060a 0x1542fc84190c21) (w 0x166091850880ab 0x10614481050081 0x506059805d0f4d 0x103a0d7c6670b61)) (q (w 0x1b120e7c3070612 0x150c0c8423b863e 0x47c04880648323 0x6560338194847b) (w 0xa2029c05500a5 0x1540b4402980aa 0x8fe02a849882d3 0x4ba125c0550e91))) (q (q (w 0x154247412f80aa 0x45602a811484d3 0x9ba0ffc05503fd 0x1541e7426b80aa) (w 0x65c1c7840e80ab 0x9be175843c84db 0xace14883150cc1 0xbae213832508b9)) (q (w 0x1782182c3a507f5 0x155a183c485083a 0xa8426882f50956 0xa8605182c1038e) (w 0xc1218ac46b0c49 0x16dc18386270bce 0x10ec21086190b8e 0xfc0c78587090a))))) (q (q (q (q (w 0xa842cf83e30356 0x6040d583b10b0e 0x189c08b83e303aa 0x171c2db8441060e) (w 0x121421d84210c32 0x41437080308303 0x3142da803701fe 0x134426687010a92)) (q (w 0x161c01f80a30dbe 0x18942e681db0356 0xf8c0c781fd01e6 0x171c2db83070c4e) (w 0xc1624284410582 0x76c0d582a10b0d 0x604182859f0b9a 0x45c183862707c6))) (q (q (w 0x18642e385b70882 0x606242843b0842 0x4c417a83150369 0x6ac2c38441022e) (w 0xf8c183862703b6 0x108430c85c70b6e 0xcea0dac4850876 0x7f41fc86df00da)) (q (w 0x6d42cf818f007e 0x76c0d585870146 0xc1c31383e30b9a 0x110416085c70b6e) (w 0x121421d84210c32 0x16d417a406d8302 0x1b7c26685490c4a 0x189c0da859f007e)))) (q (q (q (w 0x161c0518441060e 0xf8c03681d50356 0x108430c85c70b6e 0xe842e684850876) (w 0x606208862480db 0x3fe07f81050061 0x4161ed822305fd 0x1104010847105e9)) (q (w 0xbd422041b58876 0x1892150c3a70447 0x60431142ff89f6 0xe6c2e3430580da) (w 0x113a183c62305fe 0x1a9c3c0862703b6 0xfc3a743158c46 0x842e684710b0e))) (q (q (w 0x1e3c15086cf0c32 0x188417f839d0c0a 0x188c18385b7060a 0x189c3aa82f48677) (w 0x18643a68441036a 0x188417f84590736 0x188c18385b7060a 0x6d62e6833b0b3e)) (q (w 0x161c2e683150c49 0x5e419d859f036a 0x188c182862105fe 0x6060c083070b6e) (w 0x1e320dac4110cbd 0xcfc07642ff8042 0x197a076c2e5015a 0x10bc0a042e58e42)))))))) (q (q (q (q (q (q (q (w 0xc1e1cf86c28283 0xba01dc03b0bed 0x28c050823f098e 0x2862428116805f) (w 0x19208bc35d0a6d 0x51a18ac0910132 0x7440b640f981f2 0x66027801901be)) (q (w 0x13e228806f065d 0xf402784c50031 0x1384261800101f2 0x29405382af0442) (w 0x140c1dd82b1082a 0x150c26c84bd0956 0x53c0ba854f0a9a 0xab40a6814b0702))) (q (q (w 0xac237831f058e 0x6095812d0262 0x66237854302e9 0x8b404b81230d0d) (w 0x16b42ca86250c92 0x410e835f0057 0x12ac0d682af0252 0x5d42a7854d09a6)) (q (w 0x105420884330826 0x11bc2f380190a52 0x184a000c31f058e 0xcac1c58059026a) (w 0x165431286490056 0x12ac157821d0b5a 0x104c20a81750a9a 0xc7c163846f0822)))) (q (q (q (w 0x6600081c90396 0x18942d682970b29 0x89420a841107ee 0x40e481cb0032) (w 0x62c07e4001855a 0xae0ed85588033 0x23c2ef40018002 0xa4c109806a807b)) (q (w 0x166149806a809f 0x10da035c4110cad 0x1be0af80cb008a 0xcb2052c46d05c9) (w 0xe7c1fb40a78862 0x33a06fc1f90f0a 0x46a07cc133069e 0x2ac289800b0086))) (q (q (w 0x33409980f90152 0x37c17d82f10096 0x10c0fb815e8087 0x3240d240438096) (w 0x57c022805d037a 0x342066c19703ee 0x34607e820b06de 0x8c11880a70511)) (q (w 0xc41128505042a 0x3543d580a9015a 0x3f409981650096 0x10c066813701a2) (w 0x12c06a40238896 0x33409b80fd014f 0xb1c33640df8086 0x1cec03b828909ee))))) (q (q (q (q (w 0x79403280090462 0xab411282030352 0x4cc09481650126 0x6ec054809d0046) (w 0xc402180d10192 0x33409b80df0156 0x89403b83f68013 0x29c0dd8165055a)) (q (w 0x10c066813701fa 0x105404a86188047 0xeac15e80a90a0a 0x2b4230814080ef) (w 0x8c03b86348127 0x89406881330012 0x33409b80fd0126 0x260b281970086))) (q (q (w 0x12c3d787ab0015 0x4dc07e83e3065a 0x572011c043019a 0x121401e8077864e) (w 0x3440048023069e 0x10c0668133026e 0x8c243834e8047 0x4cc09b80d10012)) (q (w 0xd3a011c043019a 0x344004802308fa 0x10c06681370266 0x7bc0f486f28013) (w 0x1a9a011c009032e 0xe7c06a864700fe 0x9840af81b70372 0x65c080818d0de6)))) (q (q (q (w 0x8c32e804b0012 0x106432d403d82ca 0x32a03fc6a70087 0x1fc3d540198032) (w 0x2ac0f981bd02b6 0x1d0203fc0190016 0x1fc049c0970822 0x2ac0de815b019e)) (q (w 0x1fe00c800b03e6 0x6dc01e80930971 0x1fc03781fd00ba 0x240b880190012) (w 0x6dc3798030807b 0x7cc1ee407f8156 0x2403780938016 0x4dc004807e80df))) (q (q (w 0x1ac32a407f80de 0x1740f984d500d7 0x188420c8656814f 0x29c0fe818f0157) (w 0x12c0b880d505e2 0x2400c8023007a 0x352011c16500fe 0x10da01ec04b05ee)) (q (w 0x64004804502b6 0x8c01e400980de 0x1412011c01900fe 0x186201ec08f012a) (w 0x1bc099803d082a 0x6403f8009019e 0x8c34c80030046 0x6403f800901aa)))))) (q (q (q (q (q (w 0x19418c82548013 0x33a00cc1a903ca 0xd22011c6b301fa 0xf60a4800904b6) (w 0x147c17d82250049 0x12c00183a70f1a 0xf4211800902ca 0x2a404780228007)) (q (w 0x40c17680d68047 0xf60908008804b 0xe7c30e84130005 0x11417880c0808b) (w 0x7740058688808b 0x3f4178827f0f56 0x34c11280230d62 0x24c344402382ca))) (q (q (w 0x1512004c009021a 0x24011803d04b6 0x12c0018415008a 0xbe423d843c8013) (w 0x17400585328047 0x4e41c8876303ce 0x1064311400b871e 0x11620b865a807b)) (q (w 0x103a032c4170c8d 0x191a037c34d0486 0x3fc0fe407f808a 0x8e416b82248127) (w 0x24e2408092812b 0x3b40be80f1008d 0xaec0cf82b50b0a 0x1eb4217828f003e)))) (q (q (q (w 0x15b200fc0ad05b6 0xc7c120404785ea 0x89424640a78586 0x2b614382e9021e) (w 0xaaa060c347060d 0x5c0aa404f809e 0x48c21540138026 0x5600a8596802f)) (q (w 0xa9a064c2e90565 0x5a2065c2130132 0xc4c19b40398072 0xbac0208034819b) (w 0x30201ac2dd064a 0xb541f940c1823a 0x34e242816681a3 0x15206fc4710ead))) (q (q (w 0x149407184bf013e 0xfa40f081e30a32 0x4c41e28187089e 0x172a02ac3d506f2) (w 0x9a40d8409f81d6 0xec41b440eb83c6 0x40c24081fc81db 0x3e620c85ac81e3)) (q (w 0x6604c829f0031 0xf14162851b0891 0x1a8404e81f481fb 0xfc3c586250112) (w 0xb0432f80f7063e 0x171c368874d090e 0x10c400185950846 0x23c1054003874e))))) (q (q (q (q (w 0x8dc146810108a6 0xe9c38c804b041a 0x75c105408985de 0x8dc146810108a6) (w 0xbec38c804b041e 0x8421d408f874e 0x127432040ff874e 0x3fc18f82b109f2)) (q (w 0xb0417780a30c4a 0x5c42208595007e 0xe00185c5074e 0x4c400e866d0c91) (w 0x1ec416484df044a 0xbbc05d85ad090e 0x195a07fc6330146 0x1544324850f01a6))) (q (q (w 0x2ec2d680ff075e 0xf0c04d40ff85de 0x1ec41cd81870c92 0x1a5c21f84df090e) (w 0xbbc07f85c50846 0x27a07fc6330b5a 0x91c1e6409f86fe 0x1400682048203)) (q (w 0x10c3114005801e 0x10e0368620801b 0x9ec18f8323025d 0x1134086c37907aa) (w 0xf5423884eb0a86 0xe5416c8630823b 0x4861fe840307fe 0x1bfa095c2e90cc1)))) (q (q (q (w 0x173a096c127070a 0xe5c0454133830e 0x1652009c01300f6 0x28c0d8407b8822) (w 0x1cf2045c51109a6 0x3240f886e7062e 0x18cc32b83990422 0x4de1688625026b)) (q (w 0xdec26084eb0951 0xfdc09a87408273 0x50627583c8826b 0x105421984650301) (w 0x5060a08528828f 0x144435584d30e51 0x12a414782d5064a 0x5042198147014a))) (q (q (w 0x4c41bd81c90c66 0x1c8a052c13507c6 0x134c25f81b1017a 0x2f428884a8817b) (w 0x4d4098837b0392 0x296208807b014a 0xdec0e4808b06c5 0x13bc00c408b8262)) (q (w 0x1db4395809109da 0x7c421382d70732 0x18cc32b865f051e 0x144426986f903aa) (w 0x12a4232847708de 0x50420881470866 0xfdc04580a505a6 0x661bd81c900f6))))))) (q (q (q (q (q (q (w 0x13b203dc28f0ed9 0xbc41088463050a 0x189432f8097000e 0x72420a837b0cae) (w 0x1be40ea86490262 0x11dc237851109a6 0x10cc20984a908ca 0x641bd81c90822)) (q (w 0x1892003c1410272 0x12a2045c63303e2 0x2961bd84cf0946 0x18cc312809700f5) (w 0x1ee20984110c92 0xb1c16682c10032 0x95c1534007800e 0xc1205ec0970e36))) (q (q (w 0xfdc0038415015a 0x16e401941358cae 0x104409a40338812 0x1a60c48068826b) (w 0x5613e849f0029 0x520a0c1870269 0x1a41f483eb04b2 0x72425484eb0a32)) (q (w 0x6405d813106f6 0x4d40a08139000e 0xdec0e481390e46 0x24a00ac1350262) (w 0x1a603381ed032a 0x35401b813902ad 0x1c17b81030282 0x7241bd81310032)))) (q (q (q (w 0xdc38981b08127 0x27405c808d01ae 0x40c03482f70126 0x7240a481a70cbe) (w 0x1c00c813106f6 0x54236841107c6 0x124200ac141026a 0x1aac15b809d043a)) (q (w 0x1054208857f084e 0x4c41bd81c9064a 0x64003801505c2 0x15642ad81b4800f) (w 0x4c40e480a5000e 0x560c2805a800f 0x3c417b81830e29 0x14c425f837b0206))) (q (q (w 0x75409881b1013a 0x72429480e30df2 0x560c380148033 0x4c42ad80190cbd) (w 0x10440e4852901c6 0xc941aa85948033 0x7240d8848108be 0xf4420880190cbe)) (q (w 0x754098855b000e 0x72429480e30df2 0x4c401d802e8033 0x4c42ad865e805f) (w 0x724208852901c6 0xc3c38281808077 0x110c199873d0616 0x11fc22f86810636))))) (q (q (q (q (w 0x18cc173802f0cae 0x165405182d301ee 0x13ac00383d10076 0x14bc2818531097e) (w 0x155409881b10e0e 0x38c37c81d5034e 0xdec00c84110a52 0x8041b240198392)) (q (w 0x3cc0708052805f 0xea406781d302e6 0x61401b8013075a 0x5440aa810b002a) (w 0x15542ad870709ae 0x27437c81d9034e 0x13ac01780e30362 0x822009c0bb0262))) (q (q (w 0x44c08c864905e2 0x1c31280970026 0x12ec0e4837b0822 0x14a429884bf097a) (w 0x1ea009c4150032 0x561608415058e 0x27401b81130695 0x25c1ac80250412)) (q (w 0x4c41bd81c90c4a 0xfdc0818411082a 0xd200ac2c1002a 0xc5c240873d0886) (w 0x18cc045865f0192 0xb2c09b83d50c4a 0x1054219800705a6 0x16540e4837b0822)))) (q (q (q (w 0x10cc00a83f70822 0x4e0e4837b0026 0xa8200ac3d5000d 0x15242da8019890e) (w 0x76c24a862f099a 0xbc01f84b6805f 0x76c15c81ab0cae 0x10c24a862f0862)) (q (w 0x92c06c823e805f 0x10c01782fe806b 0x1704211878c805f 0x10642ac8043005e) (w 0x1054310402f8cae 0xbe017806a8077 0x3ec13480eb0365 0x98c13282a280a7))) (q (q (w 0x1a617a80d280b7 0x912027c04f0549 0x392035c0990122 0x1ee07b85f50966) (w 0x1962017c02f0b51 0xbbc23a846b0f02 0x34a046c4750156 0x1b8c2e9409385c6)) (q (w 0x71c2578632814b 0x1b405285c50262 0xbbc220406d8142 0x24c242806d0742) (w 0x18ca036c5350b2a 0x16b41d180030872 0x1064034806d090a 0xf8c06982ef0086)))))) (q (q (q (q (q (w 0x10e11386488007 0x10b202ac1c700a9 0x14540bc801101da 0x10fa008c3950656) (w 0x8a034c35307b2 0xa3c2124023883a 0x24e093823c80db 0xa9c050c29304ad)) (q (w 0x1b1c05e40a587da 0x2e610882f1012e 0xb7a05ec19904e9 0x1e2c31340cf890e) (w 0x192c32f839b0832 0x104432e802107a6 0x89404440d38cbe 0x1e7403e80090006))) (q (q (w 0x129c08683ea80fb 0xf5429b853d09d6 0x4341f3408986f2 0x14dc29e84eb094e) (w 0x2341e283130212 0xde41ea85650006 0x6bc2a340d58a2a 0x18ac28a80d50d8a)) (q (w 0xc046850d0b42 0x150c11d84e281ab 0xc04680d30a6e 0x36618983c50212) (w 0x8bc11a80750519 0x13741cd840100b6 0x844001851f0066 0x3643228515044a)))) (q (q (q (w 0xc03e80d301aa 0x16e01585c08067 0x2ec06982b9003e 0x113a03ac0030862) (w 0x7c2d285bd0056 0x77c03a83890a3e 0x1f406980330842 0x4943a3401f882e)) (q (w 0x241c985b707aa 0x16c2004c003011a 0x187428a867b0112 0x242cf8187082e) (w 0x1584001808d078a 0x1564069801f02ba 0x18aa00fc1810013 0x1104345839b01b2))) (q (q (w 0x16c15c402b882e 0x2400f87910056 0x34c21880030176 0x25c11580248013) (w 0x121c22081810cca 0x2617d8009003f 0x12c06b81fb02e1 0x2417980970b5a)) (q (w 0x1892012c0090c4a 0x17ec2e2402b8012 0x1e7c04f863303aa 0xdfc27183d50136) (w 0x195c23881870786 0x15c32440338006 0xac179801f0066 0x260698009004a))))) (q (q (w 0x1b3a00fc0030155 0xc322839b00ee 0x106432440258532 0xdc08981528057) (w 0x9dc1de823706ae 0x13f428c832f07d2 0x61c1bc84b50982 0x16b4161831f0262)) (q (w 0xf5423886330b8a 0xd4c047830f0832 0x147c1cd86cb0846 0x9400184ad0056) (w 0xaa012c0d30012 0x9424386cf0736 0x12c2fb0012 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,572023679639806007),(1,2040049),(2,128657491853511),(3,544996034964021289),(4,139654688088148),(5,12282306662),(6,16644735096),(7,128657491853475),(8,9187523509728276938854),(9,4722911475053365747753),(10,4686017992406457573417),(11,125908376952934),(12,16711491680),(13,70126147119328881896915096),(14,9187509990133301837976),(15,16711843952),(16,16712130686),(17,140204443902048),(18,139654688088164),(19,1117018612743422072),(20,163424709612943488351884935172),(23,16107044904),(24,11678236816),(26,539023387877282886077505797087695340699654),(28,381130873798182412903419017594761765920788),(29,131955623403632),(30,136353669947512),(31,136900540301369),(32,1153043564894232672),(33,15302557796),(34,16643981413),(35,140754199298144),(38,756688309946753156),(39,990910679572824212),(41,231995117572043566266264046078467130433773973635481604),(42,21270224108097483504680483263260860422),(44,117112149655684),(46,12819292304),(49,38690312137559852186001433),(50,136354743689336),(52,136904768544871),(53,9372053992062720426133),(54,118211795402854),(55,74357608821868127157780643),(56,129661463554701342867070988),(57,756693258285949060),(61,2596462895357238019263350184288276),(63,16644866168),(64,117108324352147),(69,1031445269269102676),(70,1121528257268654177),(73,1031441426414870677),(74,70125556787482029456425063),(77,314470926117851349313292787760),(80,125908377297061),(82,8449581680389629862036),(83,68626385329631267509746500716278243413),(85,16107864176),(86,1085493418640711776),(87,1022612828398217411365203279959),(89,968374537145401488),(90,74356833937019840477962279),(91,963870386419859607),(92,15369674905),(94,1126035162142490787),(95,1148555360443703471),(96,125908376952995),(97,217894373905014531829954412552),(100,125908779966560),(101,118761551708293),(102,106390195055573522660851737),(103,16711868512),(104,9076798001594171441248),(105,2080894),(109,10201243672),(111,14093884491596563226711),(113,3383607),(116,125909316288644),(122,314474553079800153585719230512),(124,11274985512),(125,693275741697817789794676293649),(126,38690238422650499650682921),(127,616558824954538409525588197401),(128,131957302051035),(130,995415928669397094),(131,725166411626971233),(135,125908376404064),(138,262470491963644306756775067654),(139,943385573500776558133381046373),(141,136354744402040),(142,1022576860013924956294701457414),(144,1112506214002770006),(149,1031445275242807392),(150,125909249073254),(151,7261375016351812522025246433345542),(153,111225898279995991730724905),(158,100616522457190),(159,100617059360870),(161,783718705347706983),(162,819750800968704103),(172,89464680084048367610699781),(176,1589841045595455580),(177,1031445275444158612),(181,1891573973084069947),(188,140754200338534),(189,8338788606713825362083),(192,17181605972),(200,124826313813703816762581047),(206,74961333771843249326030968),(212,129203489095812),(225,609136625364764877852272533606),(226,9445818463007429755025),(231,1108009767845380251),(242,120407396073604),(248,125908847091925),(255,33853834064321745101799440),(259,1031441422925070438),(267,72846414752968926645887181),(268,9408947492308190380210),(269,824256598612508774),(271,8117540287063797284996),(273,140754200363104),(274,14362927207),(275,125358553669732),(276,1085493419446018212),(288,68626385329631267509746500716076925015),(294,614083549339003568624547577940),(295,9224480039473044013205),(296,1031443076219289769),(299,125908242702482),(302,1044956624082018502),(303,132506789388390),(307,9224480039473044029602),(309,51508923621792879963710693824400588804),(310,1126024165750923366),(311,1153058410315030624),(312,38690312137559852118777881),(313,1044961021926867097),(316,4103511359879034376757658085426249045511487494),(320,14027432032),(323,16174948448),(326,1080978823225409633),(330,1126035161941237907),(333,1044961022195704019),(351,9150670558377631498360),(372,14564368480),(378,16711884896),(386,16174973012),(387,1031448573777354916),(390,106390194929469434559651872),(392,106390195001530327132381216),(394,117111747002517),(395,121510330736736),(396,121510666272865),(398,1085497267938148565),(402,140202699579488),(404,9445881518898898387088),(405,15369789542),(412,122610379268192),(416,9445723876418527690848),(417,140203907735654),(425,16712130759),(436,9076870068534930620518),(437,9076843043636752203878),(438,16175145062),(450,15638241382),(451,136904835899494),(452,16712015974),(454,16711868518),(455,16577388646),(458,16712130662),(479,196819561537543),(483,131956697178221),(485,1117009816449097848),(491,136351455412344),(495,1144046262788374702),(496,17114783846),(502,12282265748),(507,1867897),(533,125908376911974),(538,1117021365079736440),(552,316951037030921854098539528224),(555,3088737),(559,1153061708313116862),(576,17249067104),(577,125906363555973),(579,17249017952),(582,8892362086604223414470),(585,65968943141580608564037695745023950854),(590,3547417),(593,3481959),(594,8449577159745693040742),(595,3481969),(596,13208364209916567019561),(597,3514711),(598,16711360614),(607,3547433),(612,129757741752422),(625,16711852134),(627,1044959372793659494),(628,616564265600477159501667254374),(629,3383655),(630,1085497817693896828),(631,129757943210147),(632,3383639),(640,115154907193743536816980016),(641,3514721),(649,1116981777828708472),(656,89070240825468),(661,3449209),(673,3383679),(684,58),(686,1067470223769706644),(687,136903694672041),(691,1071984269831364710),(692,1080989266169634919),(695,1031441426012061798),(716,135801967935590),(718,136904768659655),(727,8191327264458348740791),(728,208915598811233),(739,140754200363191),(749,98416089661564),(755,38386973832962032150175769),(756,9150616501983667986552),(759,127558718603397),(762,871548477969045276132028710937),(775,131957302051037),(790,17114800341),(817,963853891261964377),(819,3416445),(820,9445818464106941120657),(821,1711438235534499932),(829,316951037621280720899744858153),(839,3137889),(843,140754200232119),(847,117661972275286),(851,119307280253012),(865,1044961022799683748),(866,14093889002892973367390),(869,16711983319),(872,136904768684215),(878,1062977070778040533),(881,136904835039317),(883,1085496718383685828),(888,8449599696438547857613),(896,3514649),(897,2596448042192239065448278172811284),(899,11437247068867953811497),(910,1112510068736827588),(911,9224389968582155886770),(920,8449410519962276364451),(926,128657491853436),(928,14228095097),(929,1062975419295498403),(930,89464347826481709439066147),(939,14093889002892771991639),(945,135252682399910),(946,1121518367436087494),(950,1031443076219551892),(958,127558718496931),(960,17114800344),(961,13208440776058035019846),(963,106390195055573523063570457),(964,115154907247779584580190233),(965,136905708339413),(966,136905708183721),(969,140204444393625),(974,16711868585),(975,316951037621280721450104766512)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2395781,get4 s2395781 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2395781 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x26012841b0011 0x9600482fb0f01 0x1db2011c0230011 0x9ca015c28f05ae) (w 0xce04b876d0142 0x1692025c4110b59 0xab4112801d082e 0x45c2d2405789c6)) (q (w 0x33c365828f0b62 0x34c23480570b42 0x167c2d680250c5a 0x16ac001802f01f2) (w 0xc5c378402f8096 0x15e18082a88097 0xe0c01d84150609 0x18cc00085c48077))) (q (q (w 0x1d6276865680b7 0x10ac08f81a100d5 0xc04136406b871e 0xcac03582910552) (w 0xb5c082406b8422 0x171400086330116 0x1b7403a80c900d6 0x104406982990656)) (q (w 0xdec1c183f70076 0x6442e1403b86e2 0x103c13685370242 0xaa418583010892) (w 0x47c1eb83cb0ab2 0x1ae148832b024e 0x90203ac0ff0b29 0x1e2a03bc31f0592)))) (q (q (q (w 0x742b4407d86e2 0x2403e8353072a 0x1e1a03ec1490006 0x18c418f831302c2) (w 0x32423582c105ae 0x17a43b6408981a6 0xef420085930112 0x2e41ff86c30dba)) (q (w 0x195436e82bf0cb6 0xdc41ba83790c8e 0x2261ff803b00fa 0x11ac05c82710b25) (w 0x196c2cc85c30242 0x14a045c10f01a6 0x13f428380e3093a 0x1e1c043808503c6))) (q (q (w 0x71c051807b0bce 0xc4c235831f0592 0x224045807e80a7 0xf5a03dc03b00fa) (w 0x103a043c32b025a 0x10ac19580870142 0x19541bf864700f6 0x1572043c07d0076)) (q (w 0xed408084350126 0x10ac2648087080e 0xec32a837f0c8e 0x1ac15f408780fa) (w 0x84421584c9077a 0x196c043806508d6 0x19603e803b01a6 0xec03e810f00fd))))) (q (q (q (q (w 0x65c057406580ca 0x11442e184fd03aa 0x17b407b80530f0e 0xc2c23582c9063e) (w 0x2b400d829b0552 0xf2c01582250c62 0x2e43be85930cb6 0x8ca035c2110292)) (q (w 0x1ac32a4087812a 0x1941ba83790c8e 0x34c1b8807d00f6 0xa2c0e240658076) (w 0x196c032803c80d7 0xde400f807b8076 0x19400f407d80ca 0x11e24380468113))) (q (q (w 0xccc045c0a709f9 0x18cc18f830f01ee 0xdc416786cb0832 0x11c23883950656) (w 0x36c069808900fa 0x1e242d8408f8012 0x161c18f82c90c4a 0x11c41c6808f0c32)) (q (w 0x1940698089008e 0x11e03d807d0012 0x144a03dc32b04d9 0x1f61eb80270e62) (w 0x19400f837f0085 0x19408d401f808e 0x7e01d8047003e 0x34a01dc4110c8d)))) (q (q (q (w 0x10240254047864a 0x12343738005042e 0xba410882870732 0x92410b40658192) (w 0xa6435380328113 0x157410c83cc8067 0x132402c83cb07ae 0x1df419583e1025a)) (q (w 0x7c1b8865506f2 0xfbc1fa845e811f 0x17c077804d010e 0x20421483e1016e) (w 0x8a40138127052a 0xbf4222802b063a 0x84414882a90606 0x21a04ac77d0796))) (q (q (w 0xca402684350506 0xcac093835100d6 0xffc05f8211068a 0x93c0d2847f080a) (w 0xffc202840b068e 0x23c00f83710292 0xc7404a82be80d7 0xdc40a4808f00d6)) (q (w 0x7e1b88033003e 0x22019c3150ab9 0xc04640098f26 0x23602c821e80d7) (w 0x4ca047c32b0259 0xe1c008409586fe 0x27e1df812e8023 0x34a050c42901a5)))))) (q (q (q (q (q (w 0x110c06940a7884e 0x2be22280d2815b 0x34a05bc3e101a5 0x115406940bb88fa) (w 0x35623f80d2817f 0x34a06bc34301a5 0x7ac06940d983d2 0x3860f680d281b7)) (q (w 0x34a072c48101a5 0x116c06940eb88be 0x34e22e80d281db 0x111a077c44b07bd) (w 0xec427740f18896 0xda4274817f01de 0xe1c1ca800306d6 0x17d401040f38656))) (q (q (w 0x8bc024828c81f3 0xdb43344049846a 0x40622b85f481ff 0x2bc056800506d1) (w 0x164a081c0b7080a 0x36c01841058822 0x1c2e2403181c2 0xfdc03f40078b5a)) (q (w 0x1c7a032c0650006 0x29c06840e1832e 0x5c31240d1808e 0x16b41be8649082a) (w 0x3b2084c3770706 0x372085c0d701aa 0x66c2ed410d839e 0x45e20585ef0227)))) (q (q (q (w 0x35c01881030215 0x404219410b816e 0x11bc16381cd01ee 0x36405080ec8203) (w 0x46e05680d28233 0x1e743c680f90c55 0xc4c07b853f0a06 0xc322806b0b62)) (q (w 0x10c004858d0032 0x8421e40438c92 0xde41f483d50176 0x129c11382ef09c6) (w 0x61c1e385b10a7a 0xc32280430b4a 0x16f207cc64900d6 0x108c1ca846900aa))) (q (q (w 0x19142f2856b0042 0x9bc11341218006 0x1694011858d0242 0x3e424386490086) (w 0x21401c40238076 0x12fc24e87450926 0xee0c980fe8073 0x159a011c0230c91)) (q (w 0x10d2021c3b30762 0x105c01140f9815a 0x48620d862481ff 0x112092c28b0061) (w 0xbbc0c040458176 0x8421d843d0dc6 0x11401184170cb6 0x18ca022c3f70046))))) (q (q (q (q (w 0x1b604e80a300da 0x4b632d80030cad 0x8a097c023082e 0x2bc07c41218242) (w 0xb04164824c815f 0x4c2ea40f98c46 0x4be1fb812e8027 0x10c273817f01dd)) (q (w 0x642d640438ace 0x8c20b81208033 0x165403185c48243 0xfc3ce855f0c66) (w 0x240978471005e 0x114090807f05de 0x162200cc07f0032 0x874028876500e2))) (q (q (w 0xc6c0738783013e 0x26c33d879f09d6 0xf5404a85190a46 0x8c1bf81870786) (w 0x8e022812f08e2 0xfe09084e300fd 0x33c2e281c700e9 0x8c24385950d2e)) (q (w 0x2400c8149007e 0x1fc09082ef008a 0x13a004c3f701fe 0x1d8a00cc08d0132) (w 0x65c02e80b30276 0xec0854023885e 0x16aa01dc0d701aa 0xfe0048411002e)))) (q (q (q (w 0xcac12f80890075 0x1df4252403b8012 0x14c3188045870a 0x43c00485c30292) (w 0xe401a404f8012 0x3e410e86310052 0x129438381590e8a 0x38c25f81a30386)) (q (w 0x84421583850efa 0x3f429b854104f6 0x3dc18984750b62 0x7c0a4832b0532) (w 0x61c2e181c70ae6 0x19542ac810f0012 0x104402780b70076 0x9aa014c009007e))) (q (q (w 0x1b429080fb00f2 0x127425f8159011e 0x10cc294853101c6 0xe0c0e582d308ee) (w 0x5c00440358012 0x18cc0228008802f 0x5c08785c50002 0xd42ea40018012)) (q (w 0x43c00483850efa 0x16b4000803b0cae 0x600485c5002e 0xda420782930add) (w 0x97c06b80890206 0x5e00480b70656 0x601480010cb5 0x414014c0b90011))))))) (q (q (q (q (q (q (w 0x25c10340358002 0x401a85950012 0x2040f3810c8003 0x49c013819d0162) (w 0x240cb83cb07da 0xe61cd8008806b 0x2201dc39f0011 0x48c004403f8422)) (q (w 0x13e1a28008808b 0x22028c35b0011 0x47c004405d8732 0x1b6365800880c7) (w 0x22038c6dd0011 0x7c4004407589da 0x1fe246800880f3 0x22013c0270011))) (q (q (w 0x6c004401d803a 0x22612880088037 0x22046c7430011 0x5e4004409584ae) (w 0x27e39880088137 0x22058c1630011 0xcac00440b3870a 0x24e0498008816f)) (q (w 0x2205cc2290011 0x120c00440cf863a 0x38e087800881af 0x22073c29b0011) (w 0x32400440f9860e 0x3f626480088193 0x22060c0c10011 0x1db4004408f811e)))) (q (q (q (w 0x40e095800881ff 0x2205ec0bd0011 0x294004402b8056 0x460088008814b) (w 0x22082c77d0011 0x1f4004401f803e 0x3ce079800880fb 0x22025c04b0011)) (q (w 0x45c004407b80f6 0x2607480088217 0x3dc03b84fd0be9 0x1de05b846b0626) (w 0x1bc011806102dd 0xd4031813d0222 0x65c1c780b7051e 0xd605980768047))) (q (q (w 0xda409f83b901dd 0x1be1c780b706d6 0x8c318803501c5 0x8e1c784110b26) (w 0x79401ac0a90101 0x6a2040c0d70612 0x20407880dd006a 0x17c031805900f6)) (q (w 0x25c06b821b07da 0x8e00081970046 0x1ec01980ad0799 0x5c07e808f00b2) (w 0x3643b1813d032e 0x41c78023002f 0x24402b82948047 0x23c03a852100b2))))) (q (q (q (q (w 0x2dc01f80fd020a 0x402019c38f06da 0x18cc04882a90616 0x1654021852100b2) (w 0x2cc0718105011e 0x2dc014803f01fa 0xbc01986570212 0xe3c00b400b8016)) (q (w 0x4011865b0016 0x4402280f28003 0xe2404d859d0176 0xda403780be8017) (w 0x171c073859d081e 0xe5400586d1032e 0x2dc00080030712 0x420885ec8003))) (q (q (w 0x2c2f880008017 0x1ac238812c8003 0x138c000400b8862 0x3420887410003) (w 0x1dc30c400d8002 0xbd400086250b0e 0xe5421d80bb087e 0x3403684ad0712)) (q (w 0x3dc04585f48003 0xc3c20c85950c66 0x2dc256806d0002 0x10ec05d82f508ca) (w 0x341c48395087e 0x8405d843a8003 0x461ff8070801b 0x183a00bc04501f1)))) (q (q (q (w 0x234132831904a6 0x10441e580270172 0xb5c06580910012 0xfc14780790056) (w 0x8e208803c8043 0x24c04640218042 0xc0418c831504ca 0x32c048800901c2)) (q (w 0xa3c03c802b05ae 0xb5c0444033807e 0xd601d810b0e82 0x5418080a70179) (w 0x2e413286570632 0x14840048063011a 0xcc04c80910b8a 0xfc14780790056))) (q (q (w 0xd42d687410002 0x195a00ac0210cb6 0x9dc08e808700ba 0xfc2bb831f066a) (w 0x102c13340218002 0x30400b83ff080a 0xd60118033808a 0x9641d483e503fd)) (q (w 0x12a407d80cd061a 0x128c38085030892 0x132c26784d10cce 0x3dc00f83130362) (w 0x28c09881c70592 0x33a01dc0010bda 0x34c07583ff07de 0xcc405780310636)))))) (q (q (q (q (q (w 0x21c13b82830516 0x1c0428180c5006e 0x195402e81b109a2 0x14c01d846508ea) (w 0xc4c0e381310146 0xb2407b85ed007e 0x174008403b8002 0x27432a83bd0382)) (q (w 0x75415886c50892 0x114427885430cce 0x17d418f84fd09fe 0x416480f70626) (w 0x5dc08381fc8023 0x4140a1806100ce 0x10e000805d01aa 0xc343c3832104f1))) (q (q (w 0x14f429f84a70a06 0x19542d883c5030e 0x28406c81bf0086 0x7c2f685730022) (w 0x170c0cb82c901ee 0x42c985ab0076 0x36402181be8023 0x11d423586550142)) (q (w 0xec2e181970022 0x10442c985ab0c62 0x460118035002a 0x4432d80330e81) (w 0x4e0098000803f 0xc6c043812501d5 0x12ac06282b1006e 0x1740d884d10e02)))) (q (q (q (w 0x4c23284770cae 0x16c09880a307a2 0xfc07b85c5000e 0x73431984150c4a) (w 0xaa2009c0010b5a 0x17403f808301ce 0x47401b8657018e 0x140c19a802104ee)) (q (w 0x14a4298852f093a 0xc7c08084330616 0xfc07b857708de 0x7341bd84150c4a) (w 0xc4408a40218002 0x140c0b58151061a 0x14bc2958085097e 0x61c21987030a62))) (q (q (w 0x27432b85d508ee 0x6fc0e081290086 0x65c01080a101b2 0xdec20a86250026) (w 0x3dc00f85ad039a 0x17c42ca86330cc6 0x89400885770cb6 0xf2008c001002a)) (q (w 0x4e20880110052 0xa431284150cb5 0x460098011002b 0x1243c6825d0e39) (w 0xbbc01f80390006 0x1d5c34f4013803a 0xf542d885370a86 0x1a400680130156))))) (q (q (q (q (w 0xe4001806b00da 0x4a001c0010022 0x4e00880390b3a 0xf5406f868f0be9) (w 0x1b400686330016 0x3dc0098625061e 0x10c4001812d0b2a 0x9400080110072)) (q (w 0xc408d40038022 0x11c0538041000a 0x12c06480e501a2 0x1952002c2e9051e) (w 0x1952005c46708d2 0x46032800d8822 0xf1433581870a01 0x441ea83790027))) (q (q (w 0x2440048017005e 0xc2c002800b0196 0x19414780790056 0x26000800305d2) (w 0xd8a00bc033005d 0x15427585c3016a 0xb410085190b26 0xf5407a83e90822)) (q (w 0x103400883c5030e 0xfc081871d0162 0xba4019801b06e2 0x2c00b8009044a) (w 0x46000800300ca 0xc2c00683d50025 0xdc4032800b0022 0xc17480330036)))) (q (q (q (w 0x400b8009044a 0x3b406d81448017 0xedc1d881110232 0x1cc1a0400d8002) (w 0xa0400740118462 0x264046800d0022 0x10342038293012a 0x1c7405880190812)) (q (w 0xba4064803f0206 0x692006c0e50066 0x3fc2068293012a 0x3ac19c8230801f) (w 0x1840bd804d0023 0xedc1d8807d028a 0x9c05e80510142 0x24414e83cb07ae))) (q (q (w 0x10d4027800f0132 0x3418b8411015e 0x894019800b01ca 0xfc06482e90012) (w 0x2601180010006 0x2600480290045 0xd84319821d0b5d 0x14ac18d84330596)) (q (w 0x146428e867b09d6 0x18c04683bd07d2 0x61c04c80910a42 0x11b40e68007014a) (w 0x195c2d683d506ee 0xfc03282e90066 0x242ca865b0006 0x2432d87410002)))))))) (q (q (q (w 0x36c01b8010800f 0x28c04f81450186 0x17141db83b10262 0x103c03180a100a2) (w 0x24414e81130a42 0x2b400780830132 0x73418b873d009e 0x18cc2d6800d0596)) (q (w 0xba40028033044a 0x165432d803f0192 0xc00380e50012 0x2432d87410002) (w 0x400480148003 0xe424382228003 0x30002 0x0))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  intro h14 h22 h58 h92 h93 h94 h100 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u94 Z1500 94)
  have u96 := (R (R u94 (R (R (R Z1550 u78 78) u86 86) u93 93) 94) u126 126)
  have u90 := (R (R u94 (R (R (R Z1551 u78 78) u86 86) u93 93) 94) u126 126)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have u26 := (R u90 Z1288 90)
  have good : Claims4 f s2395781 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u37 (R u1 Z1672 1) 37),(R u121 Z2937 121),Z4119⟩,⟨Z436,(R u100 Z2048 100),(R u96 Z3300 96),Z436⟩,⟨(R u96 Z801 96),(R u101 Z2310 101),Z3760,(R u96 Z801 96)⟩,⟨(R u71 Z1175 71),Z2662,Z3947,(R u71 Z1175 71)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1788 u36 36),(R u121 Z3028 121),Z4136⟩,⟨Z499,Z2158,Z3384,Z499⟩,⟨(R u90 Z904 90),Z2389,Z3830,(R u90 Z904 90)⟩,⟨(R u90 Z1322 90),(R u100 Z2690 100),Z3991,(R u90 Z1322 90)⟩⟩,⟨⟨(R u100 Z182 100),(R u37 (R Z1888 u5 5) 37),(R (R Z3104 u92 92) u122 122),Z4152⟩,⟨Z569,Z2223,Z3508,Z569⟩,⟨Z964,Z2487,Z3879,Z964⟩,⟨(R Z1390 u92 92),Z2764,Z4046,(R Z1390 u92 92)⟩⟩,⟨⟨(R u71 Z321 71),(R u101 Z1936 101),Z3262,(R u71 Z321 71)⟩,⟨(R u14 Z661 14),Z2256,Z3644,(R u14 Z661 14)⟩,⟨(R Z1018 u92 92),(R (R Z2615 u49 49) u59 59),Z3921,(R Z1018 u92 92)⟩,⟨Z1571,Z2858,Z4088,Z1571⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u101 (R u65 Z1704 65) 101),(R u121 Z2942 121),Z4124⟩,⟨(R u14 Z453 14),(R u100 Z2055 100),(R u96 Z3310 96),(R u14 Z453 14)⟩,⟨Z811,(R u101 Z2322 101),Z3784,Z811⟩,⟨Z1201,(R u100 Z2676 100),Z3952,Z1201⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u100 Z1859 100),(R u121 Z3038 121),Z4140⟩,⟨Z522,(R Z2168 u122 122),Z3390,Z522⟩,⟨Z917,Z2424,Z3858,Z917⟩,⟨Z1346,(R u37 Z2703 37),Z3995,Z1346⟩⟩,⟨⟨(R u100 Z186 100),(R u101 Z1892 101),(R (R Z3182 u30 30) u61 61),(R Z4156 u126 126)⟩,⟨Z574,Z2230,Z3572,Z574⟩,⟨Z970,(R u121 Z2525 121),Z3883,Z970⟩,⟨Z1403,Z2780,(R Z4052 u93 93),Z1403⟩⟩,⟨⟨(R u71 Z332 71),(R u37 (R u7 Z1971 7) 37),Z3266,(R u71 Z332 71)⟩,⟨Z728,(R u100 Z2260 100),Z3663,Z728⟩,⟨(R u22 Z1028 22),Z2641,Z3926,(R u22 Z1028 22)⟩,⟨(R u96 Z1586 96),Z2881,Z4094,(R u96 Z1586 96)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u100 Z1752 100),(R u58 (R u57 Z2947 57) 58),(R Z4128 u126 126)⟩,⟨(R u90 Z476 90),(R u121 Z2096 121),Z3319,(R u90 Z476 90)⟩,⟨Z859,(R u14 Z2344 14),Z3792,Z859⟩,⟨Z1227,(R u100 Z2681 100),Z3956,Z1227⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u100 Z1866 100),Z3052,Z4144⟩,⟨Z535,(R (R Z2193 u41 41) u59 59),Z3433,Z535⟩,⟨Z926,Z2457,Z3864,Z926⟩,⟨(R (R Z1365 u25 25) u59 59),(R u101 Z2729 101),Z4037,(R (R Z1365 u25 25) u59 59)⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),(R u101 Z1899 101),(R (R Z3234 u59 59) u61 61),(R Z4160 u126 126)⟩,⟨(R Z595 u92 92),Z2239,Z3578,(R Z595 u92 92)⟩,⟨Z992,Z2574,Z3896,Z992⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z2806,(R Z4060 u93 93),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩⟩,⟨⟨Z360,(R u101 (R u71 Z1997 71) 101),Z3272,Z360⟩,⟨(R u71 Z751 71),(R u100 Z2264 100),Z3716,(R u71 Z751 71)⟩,⟨(R (R u22 Z1097 22) u30 30),Z2647,Z3932,(R (R u22 Z1097 22) u30 30)⟩,⟨Z1598,Z2889,(R Z4099 u126 126),Z1598⟩⟩⟩,⟨⟨⟨Z61,Z1758,(R u58 (R u57 Z2952 57) 58),Z4132⟩,⟨(R u90 Z486 90),Z2117,Z3329,(R u90 Z486 90)⟩,⟨(R u22 Z877 22),(R (R Z2379 u78 78) u126 126),Z3826,(R u22 Z877 22)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R u100 Z2685 100),Z3986,(R u121 (R u90 Z1270 90) 121)⟩⟩,⟨⟨Z155,(R u100 Z1870 100),(R Z3099 u122 122),Z4148⟩,⟨Z545,Z2218,Z3452,Z545⟩,⟨Z952,Z2463,Z3874,Z952⟩,⟨Z1385,(R u101 Z2740 101),Z4042,Z1385⟩⟩,⟨⟨(R u7 Z316 7),(R u37 Z1908 37),Z3247,Z4164⟩,⟨(R u14 Z602 14),Z2252,Z3596,(R u14 Z602 14)⟩,⟨Z996,(R Z2591 u122 122),(R Z3908 u93 93),Z996⟩,⟨Z1565,Z2830,Z4083,Z1565⟩⟩,⟨⟨Z387,Z2025,Z3295,Z387⟩,⟨(R u14 Z773 14),Z2268,Z3724,(R u14 Z773 14)⟩,⟨(R u71 Z1165 71),Z2654,(R Z3936 u126 126),(R u71 Z1165 71)⟩,⟨(R u96 (R u94 Z1647 94) 96),Z2910,Z4114,(R u96 (R u94 Z1647 94) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u101 (R u65 Z1692 65) 101),(R u121 Z2938 121),Z4120⟩,⟨Z440,(R u100 Z2049 100),Z3307,Z440⟩,⟨(R u96 Z803 96),(R u101 Z2311 101),Z3762,(R u96 Z803 96)⟩,⟨Z1182,Z2665,Z3949,Z1182⟩⟩,⟨⟨(R u65 Z70 65),(R u100 Z1799 100),(R u121 Z3029 121),Z4137⟩,⟨Z503,(R Z2164 u122 122),Z3385,Z503⟩,⟨(R u90 Z905 90),Z2392,Z3831,(R u90 Z905 90)⟩,⟨(R u94 (R u90 Z1331 90) 94),Z2691,Z3992,(R u94 (R u90 Z1331 90) 94)⟩⟩,⟨⟨(R u100 Z183 100),(R u101 Z1889 101),(R u121 Z3142 121),Z4153⟩,⟨Z570,Z2224,Z3515,Z570⟩,⟨Z966,(R u121 Z2516 121),Z3880,Z966⟩,⟨(R Z1391 u92 92),(R u22 Z2766 22),Z4047,(R Z1391 u92 92)⟩⟩,⟨⟨(R u71 Z327 71),(R u101 Z1937 101),Z3263,(R u71 Z327 71)⟩,⟨(R (R u14 Z675 14) u30 30),(R u100 Z2257 100),Z3645,(R (R u14 Z675 14) u30 30)⟩,⟨(R Z1020 u92 92),(R (R Z2616 u49 49) u59 59),Z3922,(R Z1020 u92 92)⟩,⟨Z1572,Z2859,Z4090,Z1572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1733 u36 36),(R u121 Z2943 121),Z4125⟩,⟨(R Z464 u26 26),(R u100 Z2056 100),(R Z3311 u126 126),(R Z464 u26 26)⟩,⟨(R (R Z833 u25 25) u49 49),Z2329,Z3787,(R (R Z833 u25 25) u49 49)⟩,⟨(R u96 Z1213 96),Z2677,Z3953,(R u96 Z1213 96)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u100 Z1860 100),(R u121 Z3039 121),Z4141⟩,⟨Z525,(R Z2169 u122 122),Z3397,Z525⟩,⟨Z919,Z2432,Z3860,Z919⟩,⟨Z1347,(R u37 Z2710 37),Z3996,Z1347⟩⟩,⟨⟨(R u100 Z187 100),(R u101 Z1895 101),Z3211,Z4157⟩,⟨Z577,Z2233,Z3574,Z577⟩,⟨Z974,(R u121 Z2529 121),Z3884,Z974⟩,⟨Z1404,Z2791,(R Z4055 u93 93),Z1404⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u37 (R u7 Z1973 7) 37),Z3267,(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z736 71),Z2261,Z3665,(R u71 Z736 71)⟩,⟨(R u22 Z1032 22),Z2643,Z3927,(R u22 Z1032 22)⟩,⟨(R u96 Z1588 96),Z2884,Z4096,(R u96 Z1588 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u100 Z1753 100),(R u58 (R u57 Z2948 57) 58),(R Z4129 u126 126)⟩,⟨(R u90 Z480 90),(R u121 Z2100 121),Z3321,(R u90 Z480 90)⟩,⟨Z864,(R u14 Z2345 14),Z3805,Z864⟩,⟨(R u96 Z1228 96),Z2682,Z3957,(R u96 Z1228 96)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u100 Z1867 100),(R Z3077 u59 59),(R Z4145 u126 126)⟩,⟨Z538,(R Z2195 u59 59),Z3434,Z538⟩,⟨Z945,Z2458,Z3866,Z945⟩,⟨(R Z1366 u59 59),(R u101 Z2732 101),Z4039,(R Z1366 u59 59)⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),(R u101 Z1901 101),(R Z3236 u59 59),Z4161⟩,⟨(R Z596 u92 92),Z2242,Z3579,(R Z596 u92 92)⟩,⟨Z993,Z2583,Z3900,Z993⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),Z2807,(R Z4062 u93 93),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩⟩,⟨⟨(R u71 Z365 71),(R u101 (R u71 Z1999 71) 101),Z3275,(R u71 Z365 71)⟩,⟨Z758,Z2265,Z3719,Z758⟩,⟨(R (R u22 Z1101 22) u30 30),Z2648,Z3933,(R (R u22 Z1101 22) u30 30)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z2892,(R Z4100 u126 126),(R u96 (R u94 Z1634 94) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1763,(R u58 (R u57 Z2954 57) 58),Z4133⟩,⟨(R Z488 u78 78),Z2145,Z3333,(R Z488 u78 78)⟩,⟨(R u90 Z892 90),Z2382,Z3827,(R u90 Z892 90)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R u100 Z2687 100),Z3988,(R u121 (R u90 Z1271 90) 121)⟩⟩,⟨⟨Z158,(R u37 Z1873 37),(R (R Z3100 u92 92) u122 122),Z4149⟩,⟨Z546,Z2219,Z3458,Z546⟩,⟨Z954,Z2479,Z3875,Z954⟩,⟨Z1387,(R u101 Z2746 101),Z4043,Z1387⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 Z1932 101),Z3259,(R Z4165 u126 126)⟩,⟨(R u14 Z605 14),Z2253,Z3613,(R u14 Z605 14)⟩,⟨Z1002,(R Z2592 u122 122),Z3914,Z1002⟩,⟨Z1566,Z2837,Z4084,Z1566⟩⟩,⟨⟨(R u1 Z389 1),Z2031,Z3296,(R u1 Z389 1)⟩,⟨Z776,(R u100 Z2269 100),Z3756,Z776⟩,⟨(R u71 Z1169 71),Z2656,Z3937,(R u71 Z1169 71)⟩,⟨(R u96 (R u94 Z1648 94) 96),Z2911,Z4115,(R u96 (R u94 Z1648 94) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u101 (R u65 Z1698 65) 101),(R u121 Z2939 121),Z4121⟩,⟨(R u14 Z441 14),Z2051,(R u96 Z3308 96),(R u14 Z441 14)⟩,⟨(R u96 Z804 96),(R u101 Z2313 101),Z3763,(R u96 Z804 96)⟩,⟨(R u22 Z1194 22),Z2674,Z3950,(R u22 Z1194 22)⟩⟩,⟨⟨(R u65 Z71 65),Z1817,(R u121 Z3036 121),(R Z4138 u126 126)⟩,⟨Z509,(R Z2166 u122 122),Z3386,Z509⟩,⟨Z906,Z2414,Z3832,Z906⟩,⟨(R (R (R u90 Z1338 90) u92 92) u122 122),(R u100 Z2692 100),Z3993,(R (R (R u90 Z1338 90) u92 92) u122 122)⟩⟩,⟨⟨Z184,(R u101 Z1890 101),(R u121 Z3143 121),Z4154⟩,⟨Z571,Z2227,Z3519,Z571⟩,⟨Z968,(R u121 Z2519 121),Z3881,Z968⟩,⟨(R Z1392 u92 92),(R u22 Z2768 22),(R Z4048 u126 126),(R Z1392 u92 92)⟩⟩,⟨⟨(R u71 Z328 71),(R u101 Z1939 101),Z3264,(R u71 Z328 71)⟩,⟨(R (R u14 Z678 14) u30 30),(R u100 Z2258 100),Z3651,(R (R u14 Z678 14) u30 30)⟩,⟨(R Z1021 u92 92),(R (R Z2618 u49 49) u59 59),Z3923,(R Z1021 u92 92)⟩,⟨(R u96 Z1584 96),Z2862,Z4091,(R u96 Z1584 96)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u100 Z1749 100),(R u121 Z2944 121),Z4126⟩,⟨(R u90 Z469 90),Z2061,Z3317,(R u90 Z469 90)⟩,⟨(R u65 Z840 65),(R u14 Z2333 14),Z3789,(R u65 Z840 65)⟩,⟨(R u96 Z1225 96),Z2678,Z3954,(R u96 Z1225 96)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u100 Z1862 100),(R u121 Z3040 121),Z4142⟩,⟨Z529,Z2170,Z3412,Z529⟩,⟨Z922,Z2435,Z3861,Z922⟩,⟨(R (R Z1363 u25 25) u59 59),(R u37 Z2716 37),(R Z3997 u126 126),(R (R Z1363 u25 25) u59 59)⟩⟩,⟨⟨Z188,(R u101 Z1896 101),(R (R Z3232 u59 59) u61 61),Z4158⟩,⟨Z579,Z2235,Z3575,Z579⟩,⟨Z977,(R u121 Z2532 121),Z3885,Z977⟩,⟨Z1414,(R (R Z2803 u86 86) u126 126),(R Z4056 u93 93),Z1414⟩⟩,⟨⟨(R u7 Z341 7),(R u37 (R u7 Z1974 7) 37),Z3269,(R u7 Z341 7)⟩,⟨(R u71 Z739 71),Z2262,Z3689,(R u71 Z739 71)⟩,⟨(R Z1049 u5 5),Z2644,Z3928,(R Z1049 u5 5)⟩,⟨(R u96 Z1589 96),Z2885,Z4097,(R u96 Z1589 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u100 Z1754 100),(R u58 (R u57 Z2949 57) 58),Z4130⟩,⟨Z481,(R u121 Z2109 121),Z3322,Z481⟩,⟨(R u22 Z865 22),Z2356,Z3823,(R u22 Z865 22)⟩,⟨(R Z1231 u86 86),(R u100 Z2683 100),(R Z3958 u126 126),(R Z1231 u86 86)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u100 Z1868 100),Z3084,Z4146⟩,⟨Z541,Z2200,Z3437,Z541⟩,⟨Z947,Z2460,Z3868,Z947⟩,⟨(R (R Z1367 u25 25) u59 59),(R u101 Z2734 101),Z4040,(R (R Z1367 u25 25) u59 59)⟩⟩,⟨⟨(R u7 Z306 7),(R u101 (R Z1904 u69 69) 101),Z3239,Z4162⟩,⟨(R Z597 u92 92),Z2250,Z3585,(R Z597 u92 92)⟩,⟨Z994,(R Z2588 u122 122),Z3905,Z994⟩,⟨Z1553,Z2811,(R (R Z4063 u93 93) u126 126),Z1553⟩⟩,⟨⟨(R u71 Z367 71),(R u101 (R u71 Z2000 71) 101),Z3278,(R u71 Z367 71)⟩,⟨(R u14 Z762 14),(R u100 Z2266 100),Z3721,(R u14 Z762 14)⟩,⟨(R (R u22 Z1102 22) u30 30),Z2651,Z3934,(R (R u22 Z1102 22) u30 30)⟩,⟨(R u96 (R u94 Z1636 94) 96),Z2899,Z4101,(R u96 (R u94 Z1636 94) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1765,(R u121 Z3026 121),Z4134⟩,⟨Z493,Z2150,Z3339,Z493⟩,⟨Z894,Z2383,Z3828,Z894⟩,⟨(R u121 Z1276 121),Z2688,Z3989,(R u121 Z1276 121)⟩⟩,⟨⟨(R Z163 u36 36),(R u37 Z1879 37),(R (R Z3101 u92 92) u122 122),Z4150⟩,⟨Z555,Z2220,Z3463,Z555⟩,⟨Z958,Z2482,Z3877,Z958⟩,⟨(R Z1388 u92 92),Z2753,Z4044,(R Z1388 u92 92)⟩⟩,⟨⟨(R u71 Z319 71),(R u101 Z1933 101),Z3260,Z4166⟩,⟨(R (R (R Z649 u69 69) u78 78) u93 93),(R u100 Z2254 100),Z3620,(R (R (R Z649 u69 69) u78 78) u93 93)⟩,⟨Z1006,Z2594,Z3919,Z1006⟩,⟨Z1568,Z2841,Z4086,Z1568⟩⟩,⟨⟨(R u65 Z415 65),(R Z2033 u36 36),(R u96 Z3297 96),(R u65 Z415 65)⟩,⟨(R u96 Z790 96),(R u101 Z2304 101),Z3758,(R u96 Z790 96)⟩,⟨(R u71 Z1172 71),Z2658,Z3938,(R u71 Z1172 71)⟩,⟨(R u96 (R Z1657 u92 92) 96),(R u121 Z2935 121),Z4116,(R u96 (R Z1657 u92 92) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u101 (R u65 Z1703 65) 101),(R u121 Z2940 121),Z4123⟩,⟨(R u14 Z451 14),(R u100 Z2054 100),(R u96 Z3309 96),(R u14 Z451 14)⟩,⟨(R Z806 u78 78),(R u101 Z2320 101),Z3764,(R Z806 u78 78)⟩,⟨(R u22 Z1195 22),Z2675,Z3951,(R u22 Z1195 22)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u100 Z1853 100),(R u121 Z3037 121),Z4139⟩,⟨Z512,(R Z2167 u122 122),Z3388,Z512⟩,⟨(R u90 Z910 90),Z2420,Z3854,(R u90 Z910 90)⟩,⟨Z1341,(R u100 Z2693 100),Z3994,Z1341⟩⟩,⟨⟨(R u100 Z185 100),(R u101 Z1891 101),(R (R Z3155 u93 93) u126 126),Z4155⟩,⟨Z572,Z2229,Z3534,Z572⟩,⟨Z969,(R u121 Z2523 121),Z3882,Z969⟩,⟨Z1402,(R u22 Z2771 22),Z4049,Z1402⟩⟩,⟨⟨(R u71 Z330 71),(R u37 (R u7 Z1962 7) 37),Z3265,(R u71 Z330 71)⟩,⟨(R u7 Z725 7),Z2259,Z3661,(R u7 Z725 7)⟩,⟨(R Z1022 u92 92),(R Z2619 u59 59),Z3924,(R Z1022 u92 92)⟩,⟨(R u96 Z1585 96),Z2880,Z4092,(R u96 Z1585 96)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u100 Z1750 100),(R (R u121 Z2945 121) u122 122),Z4127⟩,⟨Z470,(R u121 Z2093 121),Z3318,Z470⟩,⟨(R u65 Z851 65),(R u14 Z2342 14),Z3791,(R u65 Z851 65)⟩,⟨(R u96 Z1226 96),(R u100 Z2679 100),Z3955,(R u96 Z1226 96)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u100 Z1865 100),(R u121 Z3041 121),Z4143⟩,⟨Z531,(R (R Z2191 u41 41) u59 59),Z3432,Z531⟩,⟨Z924,Z2456,Z3863,Z924⟩,⟨(R (R Z1364 u25 25) u59 59),(R (R Z2722 u49 49) u61 61),Z3998,(R (R Z1364 u25 25) u59 59)⟩⟩,⟨⟨(R u14 Z258 14),(R u101 Z1898 101),(R (R Z3233 u59 59) u61 61),Z4159⟩,⟨(R Z593 u92 92),Z2236,Z3577,(R Z593 u92 92)⟩,⟨Z980,Z2541,Z3886,Z980⟩,⟨(R (R Z1416 u26 26) u32 32),(R (R Z2804 u86 86) u126 126),(R Z4059 u93 93),(R (R Z1416 u26 26) u32 32)⟩⟩,⟨⟨(R u7 Z343 7),(R u101 (R u71 Z1988 71) 101),Z3270,(R u7 Z343 7)⟩,⟨(R u71 Z748 71),(R u100 Z2263 100),Z3696,(R u71 Z748 71)⟩,⟨(R (R (R Z1073 u69 69) u86 86) u93 93),Z2645,Z3930,(R (R (R Z1073 u69 69) u86 86) u93 93)⟩,⟨Z1597,Z2888,Z4098,Z1597⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1755,(R u58 (R u57 Z2951 57) 58),Z4131⟩,⟨(R u90 Z482 90),Z2112,Z3328,(R u90 Z482 90)⟩,⟨(R u22 Z876 22),Z2366,Z3824,(R u22 Z876 22)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z2684,Z3959,(R u121 (R u90 Z1265 90) 121)⟩⟩,⟨⟨Z141,(R u100 Z1869 100),Z3095,Z4147⟩,⟨Z544,Z2217,Z3439,Z544⟩,⟨Z948,Z2461,Z3873,Z948⟩,⟨Z1384,(R u101 Z2736 101),Z4041,Z1384⟩⟩,⟨⟨(R u7 Z315 7),(R u37 Z1907 37),Z3246,(R Z4163 u126 126)⟩,⟨(R Z598 u92 92),(R u100 Z2251 100),Z3589,(R Z598 u92 92)⟩,⟨Z995,(R Z2589 u122 122),Z3906,Z995⟩,⟨Z1564,Z2813,(R Z4064 u93 93),Z1564⟩⟩,⟨⟨(R u71 Z369 71),Z2011,Z3281,(R u71 Z369 71)⟩,⟨(R u14 Z771 14),(R u100 Z2267 100),Z3722,(R u14 Z771 14)⟩,⟨(R u71 Z1161 71),Z2652,(R Z3935 u126 126),(R u71 Z1161 71)⟩,⟨(R u96 Z1641 96),Z2906,Z4102,(R u96 Z1641 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1787 u36 36),(R u121 Z3027 121),Z4135⟩,⟨Z496,Z2156,Z3359,Z496⟩,⟨(R u90 Z899 90),Z2388,Z3829,(R u90 Z899 90)⟩,⟨(R u121 Z1277 121),(R u100 Z2689 100),Z3990,(R u121 Z1277 121)⟩⟩,⟨⟨Z179,(R u37 Z1880 37),(R (R Z3102 u92 92) u122 122),(R Z4151 u126 126)⟩,⟨Z568,Z2221,Z3477,Z568⟩,⟨Z961,Z2486,Z3878,Z961⟩,⟨(R Z1389 u92 92),(R u22 Z2757 22),Z4045,(R Z1389 u92 92)⟩⟩,⟨⟨(R u71 Z320 71),(R u101 Z1934 101),Z3261,(R Z4167 u126 126)⟩,⟨(R u14 Z659 14),Z2255,Z3633,(R u14 Z659 14)⟩,⟨(R Z1017 u92 92),Z2604,Z3920,(R Z1017 u92 92)⟩,⟨Z1569,Z2856,Z4087,Z1569⟩⟩,⟨⟨(R u65 Z428 65),(R Z2034 u36 36),(R u96 Z3299 96),(R u65 Z428 65)⟩,⟨(R u96 Z794 96),(R u101 Z2307 101),Z3759,(R u96 Z794 96)⟩,⟨(R u71 Z1174 71),Z2660,Z3943,(R u71 Z1174 71)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R u121 Z2936 121),Z4117,(R u37 (R u1 Z1666 1) 37)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
