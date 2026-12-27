import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2462517 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 13087604776) (lf 548883) (lf 548883)) (lf 62125695672361) (lf 15101272265) (lf 141303956185305)) (node (node (lf 82209907429036952849055752) (lf 16913031292) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 137451504222362) (lf 106389051217826615441096736) (lf 141303419248833)) (node (lf 53330676293663) (lf 112713432342661) (lf 62129454227497) (lf 3547567)) (node (lf 89464347826477860678582280) (lf 909391) (lf 132507057823917) (lf 3187075))) (node (node (node (lf 13221601413) (lf 109962706092076) (lf 13221601413) (lf 13221601413)) (lf 132503030833321) (lf 16846151899) (lf 16846119099)) (node (node (lf 10537312389) (lf 15034081376) (lf 10537312389) (lf 10537312389)) (lf 69823350956079) (lf 15772475619) (lf 3178761)) (node (lf 123158188531868) (lf 99135754527523827993837576) (lf 136904835915945) (lf 3457357)) (node (lf 102816082665643) (lf 123709085556881) (lf 62129856897071) (lf 11543085063))) (node (node (node (lf 110512261177481) (lf 123157785346106) (lf 110512261177481) (lf 110512261177481)) (lf 1507476) (lf 105181121517887267174711324) (lf 210015244632126)) (node (node (lf 10404368998033204142098) (lf 136353669906516) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35738356260913) (lf 1062977070778040516) (lf 3473689)) (node (lf 11342749859) (lf 876635) (lf 7315742763) (lf 3440993)) (node (lf 90671650296583557193433100) (lf 117112149942421) (lf 62129856716849) (lf 13422362648))) (node (node (node (lf 918828891648401540) (lf 136352327729216) (lf 918828891648401540) (lf 918828891648401540)) (lf 2039993) (lf 8265136760400524181660) (lf 141304359002305)) (node (node (lf 121506572230805) (lf 138553901154406) (lf 121506572230805) (lf 121506572230805)) (lf 581699) (lf 1071984270166999206) (lf 3522861)) (node (lf 56628003282983) (lf 5167947789) (lf 68727060930661) (lf 3285391)) (node (lf 91277957943850287122169894) (lf 1827027) (lf 8892402629997261095088) (lf 13087506460)))) (node (node (node (node (lf 1597573) (lf 116559507521576) (lf 1597573) (lf 1597573)) (lf 35737416572945) (lf 136904298930389) (lf 140754200363192)) (node (node (lf 11879456905) (lf 13893173320) (lf 11879456905) (lf 11879456905)) (lf 33539064438813) (lf 141302345490653) (lf 3162371)) (node (lf 35736342732817) (lf 125908377247941) (lf 66528037642313) (lf 3342663)) (node (lf 8560118009301034123428) (lf 1958095) (lf 139104127590605) (lf 3473789))) (node (node (node (lf 73735) (lf 123156845821996) (lf 73735) (lf 73735)) (lf 106114751733905) (lf 9224371956933029675162) (lf 141304224768237)) (node (node (lf 116558702747780) (lf 16107044943) (lf 116558702747780) (lf 116558702747780)) (lf 11732696719070832476190) (lf 1876069) (lf 3178765)) (node (lf 2886000675) (lf 128106595147973) (lf 132506789388457) (lf 3342673)) (node (lf 102816082649251) (lf 132506252353681) (lf 69826438291503) (lf 15301640199))) (node (node (node (lf 1155085) (lf 136351925076026) (lf 1155085) (lf 1155085)) (lf 12819308711) (lf 121510733455517) (lf 141304358985919)) (node (node (lf 14631256219) (lf 126458870415456) (lf 14631256219) (lf 14631256219)) (lf 11806208975238779568160) (lf 1062977070777794724) (lf 3391773)) (node (lf 15369281699) (lf 1794253) (lf 15906726115) (lf 3539297)) (node (lf 130303739125925) (lf 121510330671253) (lf 13577312604388730732592) (lf 15033171992))) (node (node (node (lf 9961593105864873607174) (lf 1597519) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12953526441) (lf 1826911) (lf 141304358904033)) (node (node (lf 990879889489084564) (lf 139654083887216) (lf 990879889489084564) (lf 990879889489084564)) (lf 1859779) (lf 1908841) (lf 3359035)) (node (lf 11745435815) (lf 15906513101) (lf 62129722466349) (lf 3457393)) (node (lf 11745452199) (lf 66526963769429) (lf 2056419) (lf 116558702215196)))) (node (node (node (node (lf 4630585349) (lf 131952670539816) (lf 4630585349) (lf 4630585349)) (lf 97318524526761) (lf 1794139) (lf 17114833147)) (node (node (lf 14027202705) (lf 126457259802696) (lf 14027202705) (lf 14027202705)) (lf 68723839311917) (lf 8302034753247350751392) (lf 3252619)) (node (lf 53330676293657) (lf 1630279) (lf 132506789404901) (lf 3457353)) (node (lf 1400875) (lf 62128917192781) (lf 9298240007368016167116) (lf 3383707))) (node (node (node (lf 22541666164741) (lf 136350985551916) (lf 22541666164741) (lf 22541666164741)) (lf 7084346957107568115856) (lf 53332555816989) (lf 1153060609606910172)) (node (node (lf 10330573028832560971784) (lf 16912449615) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 12953575599) (lf 128108474425541) (lf 3244303)) (node (lf 11476983971) (lf 8560226109437932765320) (lf 136905372803273) (lf 3178845)) (node (lf 1053937981860438178) (lf 1794259) (lf 140203907735783) (lf 17046683655))) (node (node (node (lf 42334217805837) (lf 109964048269376) (lf 42334217805837) (lf 42334217805837)) (lf 12752191654) (lf 123709890928797) (lf 1153061709118554334)) (node (node (lf 51129237020685) (lf 139653010145376) (lf 51129237020685) (lf 51129237020685)) (lf 141300197695665) (lf 1612345848116068390) (lf 3408169)) (node (lf 15369314469) (lf 1794243) (lf 16846282987) (lf 3506533)) (node (lf 1062946280693907596) (lf 990909030104334484) (lf 132507192074449) (lf 16643981336))) (node (node (node (lf 13825851536) (lf 15033983072) (lf 13825851536) (lf 13825851536)) (lf 1531963) (lf 12913288357382577569822) (lf 141304224751841)) (node (lf 4228128799) (lf 55531042054213) (lf 66528037642343) (lf 3277119)) (node (lf 15503581351) (lf 15906611405) (lf 132507057873125) (lf 3252619)) (node (lf 16040583343) (lf 66526426865689) (lf 1024121) (lf 131951865233436)))) (node (node (node (node (lf 11074084997) (lf 102266124582956) (lf 11074084997) (lf 11074084997)) (lf 132503030849705) (lf 14832853203) (lf 17114816747)) (node (node (lf 46730922074131) (lf 139651399532616) (lf 46730922074131) (lf 46730922074131)) (lf 1564735) (lf 9445746396616225063072) (lf 3449251)) (node (lf 123708011454621) (lf 1035941177416278210) (lf 136905372803303) (lf 3195211)) (node (lf 58827831877675) (lf 101553310987325458780586000) (lf 62129856929895) (lf 3539327))) (node (node (node (lf 79791760605864921497911300) (lf 13087752250) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8855301943827497287824) (lf 68725987057741) (lf 140754468831452)) (node (node (lf 32437673631771) (lf 123159530176596) (lf 32437673631771) (lf 32437673631771)) (lf 17114325179) (lf 125909316706469) (lf 3490065)) (node (lf 24741763391523) (lf 647245) (lf 8855486620552901755048) (lf 3277151)) (node (lf 33538393350181) (lf 121510599237843) (lf 140203773485231) (lf 12482723864))) (node (node (node (lf 95118293082253) (lf 123158187999296) (lf 95118293082253) (lf 95118293082253)) (lf 66524816023577) (lf 121510330736797) (lf 1148555359906676926)) (node (node (lf 85837127663781805736280076) (lf 138553766936676) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1153027620231119008) (lf 131407277777095) (lf 3522857)) (node (lf 125905692565637) (lf 1679437) (lf 1941613) (lf 3457383)) (node (lf 7449468971) (lf 14967054535) (lf 141303419314385) (lf 94568469331996))) (node (node (node (lf 2214731785) (lf 16107724912) (lf 2214731785) (lf 2214731785)) (lf 1414164371814563866) (lf 17114587355) (lf 141304224555201)) (node (lf 1318945) (lf 97926681079912863791333380) (lf 66527500754985) (lf 3440961)) (node (lf 57727649128457) (lf 1695823) (lf 130307900350637) (lf 3449251)) (node (lf 35737416622121) (lf 66526426767385) (lf 1024085) (lf 94569274638376))))) (node (node (node (node (node (lf 548899) (lf 109962437656616) (lf 548899) (lf 548899)) (lf 35737416605713) (lf 16711950553) (lf 141303956185273)) (node (node (lf 10805715085) (lf 17046683715) (lf 10805715085) (lf 10805715085)) (lf 35738222026797) (lf 12986944728738600517664) (lf 9482770506746634698944)) (node (lf 18143888220177) (lf 125908377215173) (lf 66527500738633) (lf 3178821)) (node (lf 89464347826477860678565896) (lf 1712335) (lf 139104396091597) (lf 3219847))) (node (node (node (lf 11074183301) (lf 11543371820) (lf 11074183301) (lf 11074183301)) (lf 106114751766673) (lf 14967070875) (lf 9372081034554964132026)) (node (node (lf 117108525670533) (lf 15301640271) (lf 117108525670533) (lf 117108525670533)) (lf 69823350956063) (lf 15504007331) (lf 3211529)) (node (lf 123158188531856) (lf 99135754527527676485877768) (lf 128108608430249) (lf 3178833)) (node (lf 102815948431523) (lf 132506252353737) (lf 69826572574767) (lf 1597447))) (node (node (node (lf 92368641532036) (lf 125356808634426) (lf 92368641532036) (lf 92368641532036)) (lf 12349374612) (lf 123709890978005) (lf 210015244501054)) (node (node (lf 120409073885339) (lf 138552693194836) (lf 120409073885339) (lf 120409073885339)) (lf 35738356260897) (lf 1062977070778040484) (lf 3490073)) (node (lf 125905424130211) (lf 12175328519692063703106) (lf 7449960491) (lf 3473761)) (node (lf 90673421238059478307651620) (lf 121510599237829) (lf 13577312605488510992464) (lf 647192))) (node (node (node (lf 647185) (lf 138551351017536) (lf 647185) (lf 647185)) (lf 12953526441) (lf 9298167940976811344028) (lf 141304358969585)) (node (node (lf 88521223348365) (lf 139653412798566) (lf 88521223348365) (lf 88521223348365)) (lf 1614019) (lf 1044962122311188646) (lf 3457327)) (node (lf 56628003266595) (lf 100344827939109294114897932) (lf 62129722662957) (lf 3375473)) (node (lf 11879702695) (lf 122060287918278) (lf 9445818464107209818288) (lf 109961632350236)))) (node (node (node (node (lf 1597603) (lf 123156577386536) (lf 1597603) (lf 1597603)) (lf 62126769446953) (lf 136903762026697) (lf 140754200232120)) (node (node (lf 14026940553) (lf 116561655005256) (lf 14026940553) (lf 14026940553)) (lf 68723570860077) (lf 123709890961569) (lf 3187075)) (node (lf 53330676293661) (lf 125908377182341) (lf 66528037642281) (lf 3375433)) (node (lf 8560118005452542083208) (lf 1712209) (lf 139104127590573) (lf 3506557))) (node (node (node (lf 319495) (lf 125355869110316) (lf 319495) (lf 319495)) (lf 132504104607913) (lf 1810525) (lf 141304224768221)) (node (node (lf 10330428900450345582600) (lf 16107823216) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12953575611) (lf 59930162274341) (lf 3195149)) (node (lf 11208532131) (lf 110514274869385) (lf 136904835899593) (lf 3391829)) (node (lf 129205167055019) (lf 8265082710607389065360) (lf 110621361574202983892762670) (lf 16107044871))) (node (node (node (lf 24740152582149) (lf 138550948364346) (lf 24740152582149) (lf 24740152582149)) (lf 1564857) (lf 139103053766813) (lf 141304358887615)) (node (node (lf 1286173) (lf 131956428636256) (lf 1286173) (lf 1286173)) (lf 11806208975238779502624) (lf 1892455) (lf 3440925)) (node (lf 11611218085) (lf 1925325) (lf 16846266603) (lf 3391845)) (node (lf 130303739125901) (lf 990910679573217476) (lf 132507192107241) (lf 15301640216))) (node (node (node (lf 1433745) (lf 1695939) (lf 1433745) (lf 1433745)) (lf 16711688377) (lf 69825498701915) (lf 141304358904001)) (node (node (lf 990879889489084556) (lf 138555109113976) (lf 990879889489084556) (lf 990879889489084556)) (lf 1613893) (lf 62129454243941) (lf 3522875)) (node (lf 15503532199) (lf 14832738501) (lf 68726792429613) (lf 3482023)) (node (lf 12819226795) (lf 53332287332377) (lf 2056403) (lf 123155772080156)))) (node (node (node (node (lf 2483134469) (lf 136350717116456) (lf 2483134469) (lf 2483134469)) (lf 106114751783085) (lf 6376104027) (lf 16980599019)) (node (node (lf 7674638256168252833928) (lf 131954818023496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 68723839311901) (lf 9445746397716005191840) (lf 3285391)) (node (lf 53330676293649) (lf 12027628456416746422278) (lf 136904835916005) (lf 3490121)) (node (lf 32438747504683) (lf 62128917192777) (lf 8855504637150434525356) (lf 3408255))) (node (node (node (lf 22541666230281) (lf 138550008840236) (lf 22541666230281) (lf 22541666230281)) (lf 8855301943827497320616) (lf 53332555767885) (lf 140754468946156)) (node (node (lf 10330573028833030774792) (lf 16913129596) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 17114341567) (lf 128108474425509) (lf 3260687)) (node (lf 15235113123) (lf 8560262138234951729288) (lf 136905372803241) (lf 3195229)) (node (lf 1053944579064430763) (lf 1744981) (lf 132507192058031) (lf 10469212184))) (node (node (node (lf 9887797112474236461060) (lf 12885549120) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1515577) (lf 139103322218701) (lf 1153061709118554302)) (node (node (lf 51131384569877) (lf 126459138850916) (lf 51131384569877) (lf 51131384569877)) (lf 141300197695649) (lf 131407277777123) (lf 3424553)) (node (lf 125905424130181) (lf 1925315) (lf 16040943787) (lf 3539301)) (node (lf 1062944631225090188) (lf 990910679573102740) (lf 141303419363505) (lf 16912449560))) (node (node (node (lf 1187857) (lf 15301640259) (lf 1187857) (lf 1187857)) (lf 1414164371881812010) (lf 15101321435) (lf 141304224751809)) (node (lf 4228112411) (lf 55530236715013) (lf 62129454243913) (lf 3350935)) (node (lf 1035923583082487970) (lf 14832738445) (lf 139104396091627) (lf 3375481)) (node (lf 1450033) (lf 66526963769417) (lf 991333) (lf 136349911810076)))) (node (node (node (node (lf 13221568645) (lf 105564659515436) (lf 13221568645) (lf 13221568645)) (lf 132504104607919) (lf 16846135515) (lf 17114816731)) (node (node (lf 15944596496389) (lf 14227767375) (lf 15944596496389) (lf 15944596496389)) (lf 35738356244527) (lf 15504023779) (lf 3482023)) (node (lf 123708011454609) (lf 1646665) (lf 132506789404873) (lf 3244363)) (node (lf 10994736874783114616866) (lf 101553901283135817486237712) (lf 69826572574827) (lf 196615))) (node (node (node (lf 92918464454789) (lf 109963645616186) (lf 92918464454789) (lf 92918464454789)) (lf 8855301943827363070096) (lf 53332555702301) (lf 2089087)) (node (node (lf 32437539397651) (lf 125358553464916) (lf 32437539397651) (lf 32437539397651)) (lf 17114325167) (lf 130307766132933) (lf 3375385)) (node (lf 24741763391493) (lf 745549) (lf 9150666052578913616040) (lf 3318163)) (node (lf 33538393350157) (lf 119311307530437) (lf 8855513644349823500462) (lf 12885426200))) (node (node (node (lf 95118293049477) (lf 125357211287616) (lf 95118293049477) (lf 95118293049477)) (lf 66524279021593) (lf 139103053717661) (lf 141304359002361)) (node (node (lf 85837127663781805736230924) (lf 139653278580836) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1153027619828400288) (lf 131407277777063) (lf 3162411)) (node (lf 15369281669) (lf 5436448837) (lf 68727060930667) (lf 3359083)) (node (lf 4228243495) (lf 1827033) (lf 141303419314353) (lf 102265050841116))) (node (node (node (lf 3288473609) (lf 16643981379) (lf 3288473609) (lf 3288473609)) (lf 104466155389082) (lf 1144037465621479630) (lf 141303956250849)) (node (lf 18144022470681) (lf 97926681115943859833552900) (lf 57731273269289) (lf 3473729)) (node (lf 89462576903014139050622984) (lf 663631) (lf 139104127639725) (lf 3473785)) (node (lf 62126769446959) (lf 15101272277) (lf 827477) (lf 102265856147496))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 11274936360) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 62126769446957) (lf 16711885001) (lf 141303956054201)) (node (node (lf 11879456909) (lf 17047249022) (lf 11879456909) (lf 11879456909)) (lf 35738222026781) (lf 12986944728738332016672) (lf 9482770504547611443392)) (node (lf 35736342732825) (lf 117111478853765) (lf 66527500738601) (lf 3195205)) (node (lf 128105521225897) (lf 1695943) (lf 139104396091565) (lf 3391869))) (node (node (node (lf 13221666949) (lf 13892943916) (lf 13221666949) (lf 13221666949)) (lf 132504104607917) (lf 14698569883) (lf 2072701)) (node (node (lf 14295474325) (lf 15302516836) (lf 14295474325) (lf 14295474325)) (lf 69823216705583) (lf 15772442787) (lf 3227913)) (node (lf 1335331) (lf 99135754527527676485861384) (lf 136905372803301) (lf 3211601)) (node (lf 129204227498147) (lf 123709085524113) (lf 69826438324327) (lf 1695751))) (node (node (node (lf 109960827576452) (lf 126456320278586) (lf 109960827576452) (lf 109960827576452)) (lf 1343636) (lf 139103322218715) (lf 1720444884026638398)) (node (node (lf 12483526811) (lf 139652204838996) (lf 12483526811) (lf 12483526811)) (lf 96716463925156082222497824) (lf 1044961022799544484) (lf 3522841)) (node (lf 11611185315) (lf 1695949) (lf 1630363545496281130) (lf 3490145)) (node (lf 90673421238059478307651596) (lf 121510599237781) (lf 13577312605488510992432) (lf 1695768))) (node (node (node (lf 647199) (lf 139650862661696) (lf 647199) (lf 647199)) (lf 16711688377) (lf 9298167940976811278492) (lf 141304358969569)) (node (node (lf 121506840682645) (lf 136355548954736) (lf 121506840682645) (lf 121506840682645)) (lf 1630403) (lf 1071984270166769830) (lf 3178801)) (node (lf 10847144907794593103878) (lf 14027432133) (lf 68727060930637) (lf 3408241)) (node (lf 12819243183) (lf 1777753) (lf 9445818464106941382832) (lf 10469629980)))) (node (node (node (node (lf 13020446852) (lf 125355600674856) (lf 13020446852) (lf 13020446852)) (lf 62126769446929) (lf 136904298930377) (lf 136904768684216)) (node (node (lf 11879587985) (lf 123158724870216) (lf 11879587985) (lf 11879587985)) (lf 68723570860061) (lf 141302345441441) (lf 3195139)) (node (lf 35736342700049) (lf 7822338331541218279556) (lf 62129453998121) (lf 3408201)) (node (lf 8560118009301034123400) (lf 53331750395977) (lf 130307497500845) (lf 3539325))) (node (node (node (lf 581639) (lf 126455380754476) (lf 581639) (lf 581639)) (lf 132503030800529) (lf 53332555817045) (lf 139105067180253)) (node (node (lf 10330573015638421438472) (lf 16643981391) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 106115691405487) (lf 13134568226422339960868) (lf 3162383)) (node (lf 11476967587) (lf 8560262142083443769540) (lf 136904835899561) (lf 3473749)) (node (lf 129205167022243) (lf 1745107) (lf 132507192090855) (lf 16643981319))) (node (node (node (lf 24740957921293) (lf 139650460008506) (lf 24740957921293) (lf 24740957921293)) (lf 1515687) (lf 123709890928845) (lf 141304358756543)) (node (node (lf 15944730714125) (lf 136354475212896) (lf 15944730714125) (lf 15944730714125)) (lf 11806208975238511067168) (lf 1612349146718330950) (lf 3522845)) (node (lf 125905692598437) (lf 1794255) (lf 15906726059) (lf 3424613)) (node (lf 130304007577765) (lf 990910679573217428) (lf 141303419363565) (lf 15435874328))) (node (node (node (lf 1695889) (lf 14227767363) (lf 1695889) (lf 1695889)) (lf 16711622825) (lf 69825498701855) (lf 141304358772929)) (node (node (lf 990878240020267148) (lf 139654620758136) (lf 990878240020267148) (lf 990878240020267148)) (lf 46734412161093) (lf 66527500755045) (lf 3195197)) (node (lf 127005338427555) (lf 15906480325) (lf 59930162339885) (lf 3506545)) (node (lf 16040452267) (lf 66526426865737) (lf 1859795) (lf 125354795368476)))) (node (node (node (node (lf 4630618117) (lf 138549740404776) (lf 4630618117) (lf 4630618117)) (lf 132503030849709) (lf 6376087579) (lf 16980599003)) (node (node (lf 1220629) (lf 136352864600136) (lf 1220629) (lf 1220629)) (lf 68723570745373) (lf 9445746397716005126304) (lf 3350935)) (node (lf 106113677893777) (lf 12027736546106338197510) (lf 128108608659657) (lf 3539273)) (node (lf 58827026571307) (lf 53331750363153) (lf 9298240007368015970476) (lf 3473791))) (node (node (node (lf 40133852274697) (lf 139649520484396) (lf 40133852274697) (lf 40133852274697)) (lf 8855234388183685070992) (lf 68725987057749) (lf 140754468946140)) (node (node (lf 84628054252200188107194376) (lf 17046683727) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 140200686117039) (lf 130307497681093) (lf 3293455)) (node (lf 1017906985415508131) (lf 8560262142083443769480) (lf 132506789159081) (lf 3211615)) (node (lf 1053944579064422562) (lf 51132995510293) (lf 140203907735727) (lf 11274616856))) (node (node (node (lf 9887797121270329483268) (lf 13893107776) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35737953443865) (lf 139103322218653) (lf 1153061709118423230)) (node (node (lf 85837127537679366701088780) (lf 131956697071716) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 869299194036617376) (lf 128108608643271) (lf 3457321)) (node (lf 11611185285) (lf 1925339) (lf 15772442795) (lf 3359079)) (node (lf 1062946280693858444) (lf 14967054547) (lf 132507057856689) (lf 17046683672))) (node (node (node (lf 1140957193) (lf 15302418532) (lf 1140957193) (lf 1140957193)) (lf 1414164371881811994) (lf 140202833862875) (lf 141304224686305)) (node (lf 6375596059) (lf 55531042086981) (lf 62129454243881) (lf 3375425)) (node (lf 1384489) (lf 15906480269) (lf 132507057873069) (lf 3408249)) (node (lf 35737416622125) (lf 53332287234073) (lf 991317) (lf 138548935098396)))) (node (node (node (node (lf 10000375941) (lf 11543273516) (lf 10000375941) (lf 10000375941)) (lf 106114751766697) (lf 14832853147) (lf 17114816699)) (node (node (lf 46731190542357) (lf 14228774996) (lf 46731190542357) (lf 46731190542357)) (lf 35738356244511) (lf 15772459235) (lf 3547567)) (node (lf 105563922071696) (lf 44535120437257) (lf 132506789404841) (lf 3260747)) (node (lf 10994736881380318601250) (lf 123709085556937) (lf 62129856929839) (lf 10469212167))) (node (node (node (lf 110510650499205) (lf 13893058618) (lf 110510650499205) (lf 110510650499205)) (lf 12416491669) (lf 68725987057693) (lf 69826438225983)) (node (node (lf 50031738724379) (lf 126458065109076) (lf 50031738724379) (lf 50031738724379)) (lf 1144019871287689390) (lf 130307766132901) (lf 3408153)) (node (lf 55528357437477) (lf 745551) (lf 1925227) (lf 3375457)) (node (lf 59927477755949) (lf 121510330785989) (lf 9372026984762365821102) (lf 548888))) (node (node (node (lf 112711552966797) (lf 126456722931776) (lf 112711552966797) (lf 112711552966797)) (lf 1581241) (lf 139103053652125) (lf 141304359002353)) (node (node (lf 88521223397525) (lf 131956831289446) (lf 88521223397525) (lf 88521223397525)) (lf 1597507) (lf 128108608413863) (lf 3309867)) (node (lf 8412490009117514285188) (lf 6241787981) (lf 62129722712109) (lf 3309933)) (node (lf 7449468967) (lf 1777863) (lf 9445818464107210014928) (lf 105563585773596))) (node (node (node (lf 5435957257) (lf 16644595832) (lf 5435957257) (lf 5435957257)) (lf 137451705688234) (lf 1843297) (lf 141303956250817)) (node (lf 35736342749213) (lf 117111747322053) (lf 66528037642341) (lf 3506497)) (node (lf 89464347826477860678582308) (lf 647239) (lf 139104396091621) (lf 3506553)) (node (lf 35737416605737) (lf 14564368585) (lf 2039929) (lf 105564391079976))))) (node (node (node (node (node (lf 1335429) (lf 13892911144) (lf 1335429) (lf 1335429)) (lf 62125695672337) (lf 123709622493385) (lf 140754200363224)) (node (node (lf 10805715081) (lf 13422420040) (lf 10805715081) (lf 10805715081)) (lf 68723839311931) (lf 12986944727638820388896) (lf 9482761497348356702400)) (node (lf 53328528777241) (lf 125907571875973) (lf 57731139051561) (lf 3227973)) (node (lf 6789194545579406164104) (lf 1827023) (lf 132507057627309) (lf 3416479))) (node (node (node (lf 13221798021) (lf 116559775957036) (lf 13221798021) (lf 13221798021)) (lf 132503030833297) (lf 16846119067) (lf 1711436585126035516)) (node (node (lf 14295408773) (lf 15436734566) (lf 14295408773) (lf 14295408773)) (lf 69823216705567) (lf 8634112179769926238370) (lf 3326217)) (node (lf 2617548835) (lf 114912455614661) (lf 132506789388489) (lf 3244369)) (node (lf 129205167038635) (lf 132505178546321) (lf 69826438324271) (lf 14227767303))) (node (node (node (lf 109962438189188) (lf 131953878499386) (lf 109962438189188) (lf 109962438189188)) (lf 12349374612) (lf 139103053766869) (lf 141304358985951)) (node (node (lf 14631010459) (lf 125359358771296) (lf 14631010459) (lf 14631010459)) (lf 11806208975238779568176) (lf 1062975421309026468) (lf 3277083)) (node (lf 125905692565667) (lf 1679555) (lf 16040960235) (lf 3514795)) (node (lf 90673421238059478307602444) (lf 119311307415701) (lf 13577312605488242360368) (lf 14227767320))) (node (node (node (lf 647215) (lf 13423370312) (lf 647215) (lf 647215)) (lf 16711622825) (lf 9298167940976408625308) (lf 141304358969537)) (node (node (lf 121506572181645) (lf 138554572243056) (lf 121506572181645) (lf 121506572181645)) (lf 1728707) (lf 1071983720075411622) (lf 3309873)) (node (lf 11342766243) (lf 14832771277) (lf 68727060930605) (lf 3441009)) (node (lf 16040468655) (lf 53332287332425) (lf 9445818463007429755056) (lf 13892812828)))) (node (node (node (node (lf 872488965) (lf 126455112319016) (lf 872488965) (lf 872488965)) (lf 91882494582086001678942224) (lf 1117015867454554312) (lf 1153058409375531192)) (node (node (lf 14027071633) (lf 125357748158536) (lf 14027071633) (lf 14027071633)) (lf 35738221912093) (lf 9445746397716005191888) (lf 3227907)) (node (lf 53328528744465) (lf 8412634141899923931268) (lf 66527500509225) (lf 3424585)) (node (lf 8560118009301034107016) (lf 44535388905489) (lf 139104127393965) (lf 3359103))) (node (node (node (lf 1122313) (lf 131952938975276) (lf 1122313) (lf 1122313)) (lf 132504104607889) (lf 68725987057755) (lf 141304224653533)) (node (node (lf 10330573028833030774804) (lf 16644694136) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 140200686117051) (lf 130307766132963) (lf 3211535)) (node (lf 15235063971) (lf 7969930299079227113608) (lf 128108474212521) (lf 3539285)) (node (lf 837765199746654370) (lf 14698586323) (lf 140203907735787) (lf 16912449543))) (node (node (node (lf 24740957888517) (lf 13087801408) (lf 24740957888517) (lf 24740957888517)) (lf 1564839) (lf 139103322218709) (lf 140203773386943)) (node (node (lf 33537319477269) (lf 138553498501216) (lf 33537319477269) (lf 33537319477269)) (lf 11806208974138999439392) (lf 1612349146718330918) (lf 3227943)) (node (lf 11342749829) (lf 1925327) (lf 16040943843) (lf 3457381)) (node (lf 1062946280693907620) (lf 972894631594852500) (lf 132507192107217) (lf 16107044888))) (node (node (node (lf 1695919) (lf 14228676692) (lf 1695919) (lf 1695919)) (lf 136902151184553) (lf 12913153249393756454942) (lf 141304224751857)) (node (node (lf 990879889489035404) (lf 139654889193596) (lf 990879889489035404) (lf 990879889489035404)) (lf 55530505183301) (lf 57731273498665) (lf 3277117)) (node (lf 15503515811) (lf 13758931085) (lf 110016382146554406048989228) (lf 3539313)) (node (lf 16040452263) (lf 48933972287513) (lf 16779067602) (lf 126454307012636)))) (node (node (node (node (lf 10000343173) (lf 139649252048936) (lf 10000343173) (lf 10000343173)) (lf 106114751783081) (lf 14967087323) (lf 16980598971)) (node (node (lf 15944596496403) (lf 138551887888456) (lf 15944596496403) (lf 15944596496403)) (lf 11658900734477227884572) (lf 9445746397715736690848) (lf 3416479)) (node (lf 123705863938193) (lf 15503794375) (lf 128108608659625) (lf 3162443)) (node (lf 32438613270563) (lf 62128917192721) (lf 1957999) (lf 3506559))) (node (node (node (lf 40134926082057) (lf 105565599039546) (lf 40134926082057) (lf 40134926082057)) (lf 8855301943827497320592) (lf 53332555767837) (lf 139105000063196)) (node (node (lf 1269787) (lf 17047347326) (lf 1269787) (lf 1269787)) (lf 12819325103) (lf 130307497681061) (lf 3326223)) (node (lf 1351717) (lf 8560262142083443753096) (lf 136904835670185) (lf 3244383)) (node (lf 1417261) (lf 12544200349672429617172) (lf 140203773485287) (lf 11543085080))) (node (node (node (lf 95117487743109) (lf 116561118134336) (lf 95117487743109) (lf 95117487743109)) (lf 66524816023593) (lf 139103053717709) (lf 1153061708313116862)) (node (node (lf 85837127663781805736280084) (lf 136354743648356) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1153027620231119024) (lf 128108608643239) (lf 3506473)) (node (lf 15369347237) (lf 1053962173398220994) (lf 9224444023324234498218) (lf 3424615)) (node (lf 7449485359) (lf 1777875) (lf 141303419347153) (lf 92369446043676))) (node (node (node (lf 5435957261) (lf 15436636262) (lf 5435957261) (lf 5435957261)) (lf 11584834534455803985946) (lf 17114603743) (lf 141304224686273)) (node (lf 6375858207) (lf 97926090784102505085681668) (lf 66527500755017) (lf 3408193)) (node (lf 26940786647049) (lf 8707854109071898083468) (lf 139104127639781) (lf 3424633)) (node (lf 62125695688749) (lf 66526963769369) (lf 1024101) (lf 139648446742556)))) (node (node (node (node (lf 11074117765) (lf 13087637548) (lf 11074117765) (lf 11074117765)) (lf 97318390276241) (lf 14967070931) (lf 16846250171)) (node (node (lf 46730922074117) (lf 15033172047) (lf 46730922074117) (lf 46730922074117)) (lf 69823350956091) (lf 15369789603) (lf 3383707)) (node (lf 123156108116112) (lf 99135754527527676485877828) (lf 136904835915977) (lf 3391821)) (node (lf 96218878664867) (lf 132505178579145) (lf 69826572574823) (lf 11274616839))) (node (node (node (lf 110512261111941) (lf 116560715481146) (lf 110512261111941) (lf 110512261111941)) (lf 1507492) (lf 68725718556701) (lf 210015244632158)) (node (node (lf 50029859659795) (lf 131955623329876) (lf 50029859659795) (lf 50029859659795)) (lf 1581121) (lf 130307497435301) (lf 3424537)) (node (lf 55528088969221) (lf 876623) (lf 7449976939) (lf 3408225)) (node (lf 59927477723173) (lf 121510330785941) (lf 1974385) (lf 1597464))) (node (node (node (lf 918820095555379332) (lf 131954281152576) (lf 918820095555379332) (lf 918820095555379332)) (lf 1515689) (lf 9298167940976811344076) (lf 141304359002337)) (node (node (lf 121506840682651) (lf 136354877866086) (lf 121506840682651) (lf 121506840682651)) (lf 565315) (lf 1071984270166999238) (lf 3391789)) (node (lf 1368103) (lf 7315529805) (lf 59930565189677) (lf 3162479)) (node (lf 7449600047) (lf 14967005383) (lf 9445818464107210014896) (lf 10469531676))) (node (node (node (lf 5436219409) (lf 16912449603) (lf 5436219409) (lf 5436219409)) (lf 137451705688218) (lf 12986944728738600517712) (lf 141303956119745)) (node (lf 35736342749209) (lf 125907840344261) (lf 62129454227529) (lf 3522881)) (node (lf 89464347790445215167578120) (lf 778319) (lf 132507057823949) (lf 3539321)) (node (lf 26941055115281) (lf 16711885013) (lf 1693419987324829752) (lf 11274838056))))))
set_option maxRecDepth 524288 in
private def p2462517 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x54c0c584c3098a0db400d830c944f0fcc2ff4a258a1a0e4c1914a2387f217fa510c49b062e14542714a1f8a2e062250ec27d04f6188406349c5938a18cc1b589c69437149433e86088e2f0e441cb834300a61c5c3c086a8942f111c50b4a19855609fa378c41d018d0aa603482a90d661d843784a1382a6062a500c08d00e1251e18483ca92771f842f987ed127e24ec2fa87e90be61fb450987ef06061f8c27b8a010bfd24ee2fa87e90be61fb42f887f50fce1f8450c84c70bd217b424f894712760f4250cca130fde17d43f485f30fda17c43fa87e70fc215f42bb85890fe20d5c48384f1075e0f2c1f285fe942f0ebc1e84a138be61fb43f0893f0be61fb424d8a17142617fa50ac49b060614542624a138be61fb424d85f50fd217c43fa87e70fc2284c22789070fd615dc1f98a15098d285e2fa87e90be61fb42f887f509d2131426183030afa1f8c28487f0942b0c0c3f14a138fc217d43f485f30fda17c43fa87e707ca126c1d685ef0796184c30a830906ad28460a9830b0989283e23b8650941b11cc1d883e294170ebc1e54219843201c2504c571140f12742604a058b6205ac2704a038bd2194a4d6c611135928061fc87b293ff0bf41e549fd845e086c03849fb811a079c038468b8d161c5c1a149f9841a0e5c2e449f784fe108c32c49f58a8e16f40f881ed04f9271631c86350ae6160c4e249f387060e242f0407980f601e416649f1917e19d445c49ef83de079c0c649ed8cea267a4f5c07113bb06844ee49e9860613024f3c59f0b8527962f4863693c719844b349e1893e130a38cc7190685277e2f987ca93bb0adc13e49db8cb618d24ecc2831095275e308865493ab197c4e9c4770ca927460d18280939f116c1d683cc939b185c30e88ee855b0ab403849cb8a62181a4e4c2990595271e30989c58c2a0d5a4bcc2b500e11d564bc87549387196c30349c18346073a4dbc563136d26fe24d84c0937b051412249bb82ae26e62c584c2936f1fe44dac145047d1b263c386c8936715f426149b186da0dac31849af8c2218c24d6c5b10ca526ae34d877a9353242c16749a7860613124d2c2b30ca51e2e3a3878a8d9b1a7436649a3842e01c23a5c7870e9526860a0823e855f0abc13f499f8b0a18ca34cc4870d321d024cec6330c72184c483499b92160b324ccc31709c5265e37b895f8f0e1b7a395c48712be1caa48dc91b0e9526562c586329327246c364486f90de00323a6c7790e9920e641c800c9323197c42c498f9172231433288c0925b24b4163498d84c2182a4c5c5130c0d262637c86990d7e02ba4c3c3b10bdd25ce1308972930b0dac260497392e6219c44585fb126a223a4c1c63f13031a7c39e497f897a08fa4bec49f098925ee25285ee92f31e443b1497780d20d0c35787830e3125d61aa846492e707944b8c26112df0ffc30543bb8bda0eec262496d88a20f324b5c5250c0d25a622d863492cf18443194965889e0f324aec5130c11079643381e5112e17dc447893f12b9258e24189618dfa1d163a387448f0b1e144afc7870e7d25760f288970be222544adc261047d25661e3860c92af189c4aac9170ec9254e2e2863f12a31a7c3b1494f82ae08fa498c151047d07960f28867127e24c411f494d8b3e0b2c496c6410f1f24b43c747578ef21d5a4a5c4370216120a49ac93f047d079644785fb11160eb40f2469f8f221e3a34bc255059907963e081e51262219c26bc8f9047d079644785f3112a19cc4288671111a044432d88990cde224c49888671006082c12a81e5059a0a6414f883b0c2e09f411f82410bde04cc011800c83cb223c2f988950bf6222c1ff86f70d2e1d2c37a869f0f1e223c2f988950ce6214432d88990cde24c4306853903ca190c14c829f04a220ec26b84dd8c2e17ba0f2c9310be6225430689350cb619bc44986730bf6222c444886708d20f8c26e84d504a217bc30986150c2e18a4315823f06ae0af41e5813706de07940f582eb03a212b42b18820926324c444785f304c222524a4c7790eed251e483893d893a24f426349438936145c27049319112219c13088950bea222c4a18930928b167c2e249438bd217ac30986150c5218ac1ab8309098e08f41e8493184c222542fa888b1112219c4988943093a241c31b49438bea24e44454941820a0b3a49fc14902b6003249ec3bd0bdd24c62fa888b10ce15dc498849f096e091449dc0a7001924e61d685ee926f116c31b493589d217dc2fd8897111619bc4498501100609b4499c3ff0c1924c644488670be2225c2c48357125f0ebc2f7492d8f221bd2495c3ad07c51a8603480390d5a1e043504929814a091235bc7090d2b01a434a86b6924f10f42414925822a01c2491c58102ae130a490c0950481247e2998912923b07540e8812d0369246e3c386f692331bdc48bc7870f0924561308608922709b430449118f221d52487c12f094d2436164890b8eee24263bc86f88d23036c06b804f017602e400280690d1a1e0c357468f800a1a44347474f8ed61d3a37fc69d0dfd241e223845706ad24163c3872a9207111422983569203025412248ff800a0d0c34787710e3523f606182808dcb1ab43c086e491f7045c03848f98282053c00648f7825a06c41a9c353001923d61c8843b090d23ce18183ca91e323c446984f111a923c627e84ed11b9) (ReplayFast.packedGroup 6 0xc52189c2e10625002e0058356801300241ab400d90f200323c1c87100191e06440800c8ef31efc006477190fa00323b5c84f00191da643b800c8ebf1f84006475b90ea00323acc88500191d1e400800c8e77207c006473390ce0032390c86b00191c7e434800c8de71e8c006435186a20032172c2e500190b7616e800c85cf0b9c0064347868e0032171c2e300190ba6174800c8d4f1bcc35340698e7601a2367c7710d9d1c663c18718800b1e0c00247138f061cca382c7830e091bb63c186ec8d571e0c35546ad8f021ab2380c7810ebd1b6e3c086da8db31c0436c46e18e021b82387c7790e1d1ac63c386b081031d1c04047118e8e1c4a1b1c76b06c507863b581e08dc71dac3b446b98ed61d6235ac76b0e2115163c8875b0a890d8e39083628d631c7c1b141e18dc60782040c6b9010101a635a80688d5b1ab403446918d6201a2144c2890d21179e56e85e694cf1434533471786f61c5a508c009142129e61f38a788d33142434c4ab3851e2aca4e2c2e3138927d61c489f49463096c51849f78c4227da350c0290d41240e174890295830ebc5604165805605921cdc37b07350be616f82f88b570e042d5447186fe11c2237c37f08dd0bee16f82fa85ef0b7c17b4039805200e218ac02d06290c4e016831287330dec1cc468d85721a32307c67b0c1d27ee1c489fa961f0e1c500430d85c60c321d5c383075516ee1c485ba88f70e1c23d430f85c60c3a2dec3890b79243e174890e894f0ba4253431985ca0c6256cc1ed15b1135e30884d68de303843784b0d8b3e133a585c31709bd1ace35980688d1b187432c40058d1a0012190c2f106412c26282850b11a92c1e0d281ce960b11a432c46eb8e021baa374c7910dd12c0e0d1827c9603187c13e4aff834a04d257ec63f15f711a41f14af98836105c32a41d186e20dcc0e84af795de154257ac5b50bc50d9e30f81a704f9089e2d78652843f0d9c1b885e28423084410f8070842b089c10a807095af160426447618b2e171a359c7610d65280e2d88a0315ad0fa61f483f10f912b9e20d841d04fd179e57385e695e700bc19a4af187120e142724aef82d209422f3c5e50bce0dc42a3835695db106420b83e295d70dac1b3832c95d30ac40384ae595ca143c27b880e95cf0b8c172832c95cb200c27c889095c708a44d145518cae19541c4855104a205ac2dd4ae1849e061a56fc2bb00e12b761c483830bc915ae2b5856711a9284e1c985c888cf149c260446388ce0d24231403f807e284a56dc2b90ca92b662a981b08d131e0434480048e0f1dc438347778eee1de43b346a58ee21a9256bc5b109bd2b5625185ee95a709b4123421d843a0b5a568c01700892b3e1d683d0959b09a41234acb84da1832564c60d0c1614c43414ac7816628a41674ac58ab218da561c3ad07fa0f32560c44708512afe2a985e0957b07f44d44699872617fc34c877695771d042434ab985560942307c531081a183a55bc03707260c92528c67f138f100c305493f8446084c03846e58dca01a23c5c107090d1b7e1fa8a6c8da70fd452846c38f161b0a26bc885116e1b1430b86d5126a271c46d884d0c5218ac46280a5014e1fdc3ea800d127e23b433786710ce623a44688865020e0a14130823f09ae26d409b812b102e20d4529850104aa082c2b182c90dee1be437d87870ef21dac36f86d30ed2071c0c185c9009200dc1c5889905fa0dda35fc7790d7d24fe55886c58daa18a430888b7110a24d446289c70bd20c2449f469d8d3a1b12557c20504b226a24cec3ff0799241e133860a8d5f1abc03446d58c222abc47688b70c26221449a88c5120e271c2f586d506da2ada36ac611126a231444288b713391a6e0c186d50d361b040594ab787fe0f2a55ac25b14652ace1fb8259040a2a62557c611155e2ac62f988da955f184445b8885126a23144e3858913392ab60528240955703240754aa980ba074a4d5c9ab0da9298602e8a60954f0fa454c4aa58d361b52551c26d154314dc54fc4050c192a7612f8a9b82d6094254cc10b135326a42ff4a97829629aa54ac6730c112a4e12e823e9523008c0544a8f8ce62a361358608951717ec46d4a89880a182a49fc93f098d2a1e4848182950b1de43694a8382a209a411f4a8182ae091253fc36f098d29f628884c2926b184449a8a7b8bea23b253cc09d14a124d630885fb11b62214130893494ef25842434a758cde247a539c67111a129c60c182cd121324243694a6f8726044419282cd12121c3a536c393090d1c6e1428a6c86871c6c1a14a6d820a0b22535c25f047d29a63958a5691f3221447c4a678416095401b8183016a299636a876b0d81291630986110bd2182426f84e30cde2912531c3eb022202ba530c0c901d9297e21b8a5694bb10143034a5787ce295a52dc20b059d296608380ae94af0bc41db49138a5a244a52ac1110fa9294e14c825094a3041c5234a4f85d60eda526c4030c0d292e295860694930fbc523c037016929160f785bc9487145c2614a4186ea03ba51fc58f0c7128f60b3825094770c242634a398276060a38ec283058d1a4e1a186930e3928de02e81d4946b17ac17e83fd079528c601b83f9144628c40584a338bfe02bc518c77d145f1d1c36149038bd212744818630945b0c1c2624a2b84a20a6405782c51453242435f4a119422)) (q (ReplayFast.packedGroup 6 0x2c7a5d0c2610ce619c432d866f10ae22e446288bf04aa044414f820b059a1bd437c869f0d7e2a145af88bd16c6222c01b850d07ea2e52058c03707de02c25cfc265127e0b6a5a7c26515112d2642a8b4e964700245914a79945e02ba36bc4e90a56144c41d88450b3e0ed22eac6d7164217524bfc09d086e2e7c53c45d592fe07361308609039a18e431a895b04822e642ea85730b06185425e802305b6057442a800a92ff2d244bf4b9f8d7a241452b4b4984c2182c20183e50c1218e431a895b048218443098615097a02540118b49107a211c2c186dc9693095415f8b490b0a160c5a9815d03fa0a0c095800b145604444504b218dae2c842df81cd17312e7636c869d17292e6e01b8393090e1d2434e80ac9733098430486390c6a256c12086130c2a12f4011859306ea2e5e55580a8964325fc59082610c12182c2018405108220ec5c9829904a22c9c31c895b048212f4095802302b92c86590897e972b060c09b8243012a02c25a3c5470b752cc608881050fd52c8610585bf0c6a1b5414f825504c2256c3058609048204dc201840509d202540118b310df21afc5428183006e2c82598c255059a2cc40888b4697270954105811116760b3236bc97f0ce619c432d866f0dae211c5a4c85f11d20a7c5a4889304c22a7c2fd88d49693232c088826104aa256c12080950046292451786fd16922cc236bc97f0dae19cc41b86711082044413082550416196c4268b93108a13d42cf83b510762a7c2fd8842876b0e4c2e3876f0ece1db434e83b4972720dc420811104c209541058b6310762cec166829904a2256c120816f171f008c41c46d78dae19cc5c78b84972311ec1f14b8f8ce62e2c4ad4b6d96da171a5c6c7450ed92e2e0a48b8982b61daa5c2c5fb10b51b5e36b897e96cf126c28984c28f1f098430646d796ce098436b878f153e196c5c2829f15152e1613082550416196c3388b890dea1be434f86bf17162d7c5c288d097172e1446446d7970e1b5a54fc52b153d1e3e105865b112222642cf829f0c821e3c5c44b67970e2d9a59dc6fd0e8a1be438786bf04aa2cea5b5c24d09c52d9e5b382550416196c33886730dae2dac301851f111a2264088829f059a1be435f8b85848202545314b6b970a2daa36bc2550416196c33880370a1a060c36b8aa5145e1c443a286fb17120a7c59d88d097130954337867116620b3438d81110fd609845a380a104812e161308b6296d70954105888d1132223c1308111053e140430682cd0df22a140be815f04a20f7415e81f109c92d9e5c28b6b16ce2e1e09b895a970b2d8c5c1c24d14412dae289888904c22daa5b3c51304aa082c337865b0ce200dc1f7850d03061b5c5528a850e221bec3b38b6707262344130829f129e2cc25c0c4df09c607bc2de4b7b8dc62dea5bfc1e70b752df62ac8b7b8b2e17125bcc29f16ef0b1c5aec78f16bd25fe5ae897e96eb0e541c68b5892ff098430485fb0f9625fc31c4b73926a18d25b6c76d0e8a121a5aec7b90ce6196c3dd87d5053e19cc337865b0ce22db43dd87cf04161f543e482610b3e13d45af87950dc6171c2e283930f821014306852b0f96158c5ae4b6d8f9a2db45b8c5fb0f952dbe2cd871896db09843e2851316d71834522c3dd0a26126c337865b04c2291427184df0bde05bc0b885bd05ce151c0ad84c296cf126c5b34b6989361ad43718b678b92171c2ac85970982137c1758b6586220c7a5b1c40516c3147c3064b5f8b3e19025aec7b7047e05140aa877896b71c3c3b34b2d880a292a592c12f0bdd2c662198b588dbb002459246c78b0a18e213cc0091631066e4578b411659030603486b30dba1b1c0cd80c104f12d66235846d12ed2d5e019810f01692d5601b850d030507fe0ff804d038d2c7e5a08b1e96a7209441785831673002459c4b518ce6196c4324b4f801600243b541cd8c722d3c13582db039a08fa5a7c6350c2a18e42c7857b10aa2d04005876a969b02843b84b27907a2c9a537c037041614345374b4b8bd21942593cb41164d2d264da800c968f26d43c14b45936a21ba5a1c39112ed0c8618880370a0e0c825a0c6350c72184c30a858f00110ed6387874507692cfe3378b3d8a32182259dc11107692ce6005873a966f04dc11f4b35862e137c599c5ed07c50ed61f580370a1a0e4c5248325076a121a598c71d105220bc088820b05992cbe09b89008e3b07f438e4b17820e10dc1f58b1714f12cb631a86390c2618542c78b189657101444b4b2980161de2593c6350c72184c30a858f164b002c41c4b2380161d7a590ca631119289601b83f514492c7e31a86390c2618542c78b1d801621ba58dc73908dd2c660058770962f0e4c55dc6bf15752c5610085c8962717245428766962309ac42f431586fa1adc18a4add840a1722560c8850fb20a0c3ed4a31898a130c1b6830c910b0a14147881891031464303487d827a060a43cc26b048121de2db84de90eb231c282880a90e317ac1e6455b83f6156c4bb486b91420fdc3e248698f060fdc3bc48678c4210a2427c7d507f2226240fc81f0f920fe4446481f87ee0fcc3e04801893a17ba3f0c37106da0f423dfc2b90c3a09f2157c61d055d1e8e17183d08f2306840d1872100e11a661f986988f0f143c51843578c2a2b0218cc38506310c561be831486270df4189431585c2) (ReplayFast.packedGroup 6 0x22f445d8a2318290a2631b86130c2a2c742f4828910ae17cc45d8157098e08fc1b782d103a90a2658e825b107e0a7c10582890fd20a140828b79133617cc45e83f91176305625b888a85130a2458e49e58e26231412d889b10da1e9c2ac85f311762e9c2c5857d0b12209c45f8b1d0402104460088570cf222e41fb85ff0ee61dec34f86e3054a0a9c4f24c01840217f415f829f17f21a1437a86f90df61a7c4a486e30c8617fc2e4846907ca0e2c2484b1d913a2c72389c25b113622743d386110cc2197c32e8857117222fc10583f7182a044460085ff05060a144cd877d0ef6209c14c829b0e8a1b8c31b85590b1e15ec4fc85c90b8a1abc1c885970e26196423484830882104458e4b298c2a184c3e280091651309e2be8630984b07f408289a89837307c60d4c239692160c42f41038066040c05a4c218b0a163c60e4c1f8afa162460ec8ab001600240064c1b91aa22942c1800b00121d6a5f1c58517c530660af84ce982f20bc2be882a982b142c12d820b182704444d44c118402082c40d4c0f814220e2606c5f50161302e06580a896531f143098615165127962e489e5072e1aba604c12b04a1301e142810b059130160a28a370015300e05087789803095c14e810113352ffe0aa800c97fb26f40aa878297f720a40ab88c697f30a7c38e4bf78c2a03225fac42d09052fce01480b297e305243ac4bef84ba09025f6c6610cf223424c8c99110c92fae5f588e90cea23425f5c65f0cba232a5f4c37b0702171a5f3c35d06b60eda5f2c69d015d2f8e2c588d49337142c105899b0bfd2f8617382e90bdd2f7e1bd837f09092f7645a866110a52f6e011800c97b3032c5ebc25d04822a4411f489f913e19d44544bd583f20a6c1634bd397a6219432e885e97a7198433b88e897a3162c31b4bcd841204341664bc781fe02ba5ccc6b31635043e019810f01652dbe1c0837f0c7d0a9e23682a693cb17242e2839116dd0a9615285a30c8115064f284c6816302c440a854110252c664038bc6948b02840aa82468a8320241308541102219bc375c6090a4a2f2a2a0c8090f6a16fc2a08261100e2e644da8b410e8d150613087ff0f3e20143fd86730ce2196c3fe880b102e2f3c08883eb053e2f3440183930bf6203437585410c191bae14f8513101e2e5c3cc86ff059608144a787f88a83291440784f3172e167c3cc87970f2a1bfc37587450dc60b2c1398485090e15042e14a45900e29122a0c20d03f6150458c4bcf84c20a0c4ad82410ff2008c4da8746979b2a7c5e5c5fb10192f2614f8642978f00240058746978b14c452e4b97853e2d7a058c0b1172e23aa5e1c52517792f061648bbf8df21afc0594bbd8bf6236259dc20b04aa044459d82ce972f2e5c4614b6d820e10dc1c98b6c9777100c4674bb9953e2362534c39314d12d862068b60976f0a0c5dac95b176720cc0aa8bb1828a1e025cbc5fb172e23625d7c261153d2eb61208bab8256008c3c04b9792b6056c0a487809333103452541cd8a1a284a058c1cd0161254e2cf863e854f0a9c321446785fe119a190c8af0c7218d42b985830c2a09e2058c8c1016218d430988af0c2a09e431c8589175102c6058886104ba0c8225bc2ff0a2a1302190c23f064209021bbc4f50b3e254a190c023118202a45a68149175102c642488af115a1eb43e888c110f6095405888e50cea197446688ed07d60a7c1bb883103fa2e5c37a86f90d3e1afc542870f17561fcc25b85e90bd6184c30a862904f20d645d688d7027a2ebc19088df09de190432181830b4a16a40198b58864305bc19084e90a36060c01b889486432664271832111292ebe5a6824501de007c0ae4bad975a14442938319081e2e425d6c4c3098205241b78b4d01dd12de25b86369757095404e8a62896f15f45d4437787d6044442488af0b0a18dc309861504f212dc3f98285013a10dc38d86f70dfa1b24482874501b60edc243804905d60e2c1bb44b7896e18da058c8c101622ea62fd88d6896f22bc25b4aab8b3e2d7c2eac9510b8912de309861504f20a2602e8aaa8163082c3e88849118217544188b97051204dc25b87d104aa1be435f88af1182091404a8ba7175218dc2f48615098e09e417f80b111292ea645786290b1212bc2f783b104f12e9e30985770c6d12de46087d1051204dc12a820b05062e5c37c86bf0dee257c1228095096e237c5bc88ed0cbe298c46644b7848a22bc24d84c509860db401285590c5215dc2f78279084a0b8c05480eb02de012409a819103890a2612a820b05062e5c37c8a8516aa225425b851511be2de449a82890c6d2e8e46f849b09862e860ad81490ee112de12a820b172e1be45428b55112a22bc14486370bd2184c30a84c105fe09e2144c20b172e1be454286f712be1b241418255115e22b43d6887b0ab218a42c48577038609e40cb8193076217bc24d849f096e237c12284f516f202545a6818311da1fcc019865f020a233421b8288972f0a0c12a871d059e0a7c08888ed0cbe23322eac8af02ae162c12286370bd2184c30a84c704f200941b78b96839b17540e64b1d80122c7258fc29f0e3507363e3883f04c22e8430484e9163e209c5d188bf0a62149444588bb006e04f40e68b1f104e09540fe828303062a9437d82c7053e2e9636a8634974720fc3e38ba1163e16fc5cc4b1f913a))) (q (q (ReplayFast.packedGroup 6 0x20ea666c6050a4a210c2fd883f107a30dc2c185731972002c64fc6150c6930de31986390c2632e2302c7b915fa1fec65e809519da181442485f10be617d412d8cf31096210c41f883b093e05244dd8ceb014a143c26284c310321f6c1e4857d108e30dc41b86350cf217fc420877f0d3a1b4a61bcac1186d18166768afd0ff632f404a8cf7108e181442585f90bee33c441f8843199a183411e80a5093e09ac3ed84c5106e0a4c0828303128220ec37c8037193d181667b884719da2a3c41b8cfb0c0a1e3a67ec111041600dc1c9850d016a1b0435f86e30df21d042e382cd0c7a1212302c6711082044457e87fb197a0254302840510762cdc5334cfb95fa1fec1058cfb197a02543038a4d07fe1014420883f107604442fd839319c214345248843108a2da43604cfb95fa1fec12982550c1233e6339883699ef1e3c678884b0cde20f467a883f0bf627144214cf587fe1e3a678ccbd0bf217dc41f8843078e127c0a484c499db33b441d8cf319e22122679c5f30bea210c677883e99e30f943c74cef893e05244d34ced87ca0fe43c7884895fb2bf442485f1109617cc42185f5107e054465e80a71072127c49c8ceb907a18543098cc914761b7257eccbd19d613a4290852d0a6614dc4228843108e20ec18c85f70bf6212c41f826d014e20e44da88190ac60ffc305865b0ce22134420859f0726170c3b1869f075a2bf2675c26d0c1a33a442185fb07fe20fa674c2671261339e01282e8997320f42238cb899cb18442f7495992b213224e2c57d0c6627142f484c099c704841444ce189ea082c12a811117260ed414c85970b3e213449a8cdf8cb6194a66ec5f9109617d442486711229336e296860899b31be41624cd7907a335c30a861319921b74229863899af18d4319844519911a6e28380370d352e362438b8d0b9132f665e884919ab09841204cd38cb6182a537c3f514dd334635a8742999f09541058b54999b094c3064ccb87fe0f3a664c83d0aee162436e4cc78936138a543ca87059d32f62f98cbd108533160a88cc384be090a660c6d5184d32fe1f98a98997b09140ad8149107132ee30985ee9973115c36e4cb787fa0f3a65ac037064932ce1e884bf0c6d32c629489b2995f0c2c1714cad82020b22655c537159532a61658ca78b92329637186fa987f30fc40d4ca387fe24aa650c26d1735327e35f80b4845b07a409881b0843308b410c4c9d8cf6181c28c85310631326e132860a94d329a440a852d17792f0e13389c69737052c11f4a699786239c5348b9b0cfe218c64d88970a562ef264dc105013a0fbc64d4b9b8bf62364295889707de2f0c473809d1736218c0828c9b970e299a5cdcb2b14d103ce06b80db01e6015435586ae965709ac4e34a6996562e6c1298a6911ce14cc40a825510c619f43054a69919e10dc08383eb013a326c47085130a3e29a446c4c9b9736094c59588cf07d613a42fd88d90a5614b43058897102a09544318667129e23bc419859f04022db235bc4cf099a058435b4a6994d2225a5cdcbbd119e1494295852d11ce225c58b88148d6f1adc1894b2b919e2f0c21b8107013a2e6c59588149737239c1f585370a5a225c46c83930e56326a595cbc3086e041c04e8b2b11ce0fac5cd4be597ca1cba64dca57165532661e583cd192f0094187409b8062026c05a4c95860632442624c938c3e19a415c8226992317b41e74c8f84d6253a646c63f12a2170a4aac9550b89322e13089c699131afc3a04c878dc61722642c2610482256c0a28c629907055c4ad4ad782ae2b5a640c49f1245126633d83a3081a126263fc255013a04145244c7d8a5610343c74983930611fa622c15b188931ee4ad8bef02b602a263cca51105131de3f780a10ed12666332899898eb09841214c7386f60df45f48b5b064531c635a872c9283082c4a040fb817203ec06b4c3f84c2256c1208023187d31be13282b30cce0b62636c95b02aa05140064c6b8be202c2634c30705c5319e24d892298cb02545404c63814221ba630c5af0c3219423efc79d0fbe25da62fc1fd18bb04441674c5b83f20a841634c598a36315e251816f09c1315604a8a328b4f169c3204c53841204341674c5187f2222a627c7eb01421e0a626c0370645312e12e8c49847e311e0ad8157188b052439d4c4386f60dfc23f4c41949e131a61fc1450ed530f624d8515098521ce45188730f5225da61cc1490e8d02c61448c39016130ee48582c6987317d44044c37820a2aba61ac25d13fa0b6a51cc031147130ce08686909863127c1744c2f893e131a616c527061904fe018813f03050a260588289185717d44614c29820e305604e8a32824f060c0938180981b05940c04b45812a2fba55bc09911fd2796459800b00121e02144c0b1181a1f1c14486390c6a184c30a8b1d0b121c4e2f988ba85130a24282850f09f2142c45d888b117a22fc2be849b096e2e9c31b861516390b4608882c8851320fc38988c504b6279431b86130c2a2c7414488bf13e219dc1fb88570bfe0a7c088877f0dfe2fe458f82cd104e1fa40f9805d146e03bc0aa823d16890a2631b86130c2a2c742f488c504b620fc144882705a2215c33c88b907ee17cc2ff88bb0efa1c4455b85411803056c0a4886e956f0bac17f8ab711150b4610085bf118a096c5fc828318021be45bc85631292) (ReplayFast.packedGroup 6 0x2846b64d71990a209a6b7c61704fd35b60a78ad2936705444d94d6b91ce196c4744d69918619bc45f4d679066196c41a4d6590ae08144134d6390ba08144164d6190b608144154d5f953e22ea6aecd5d0cfa19cc4734d5d90be19bc4314d5b90ae19cc4614d5985c60f2a6abc65b0c1135562fb87ca9aa7059c3c04d5184a62a826a7c389070e1942361c6c30159353627584ce8933083406b8627017a12626a5c041031d351e08882551a7925961fd896499c711d430d865493df17ec4634089831202240c5464b818e0a022e9c5210c1a342465e816b1a8e06344f785d302d6338c25082510c9616f2684c16b07ba34226a4c49b02a6050c17284e29a8f148430683dd02d614845788d0909c617a4251825117c207c401d807096471f9c5914d458a4218326a1c3ad07f6113c64c4d41915e15dc2c482789a7f22bc2c1857304f134f601b83f501692c1e30b862113c9261e30d898694ff0dd453f45758aea2c1a69dc43108d6120a344c6890e060bda69cc3f7015d34de36786909a6b11dc1f149ad8cba26b2699c511137d319e2888c669a6311742c186369a5f16b42508b0a946f088451b4d2d87fa24aa4fdc2b305b227ec16b4839882e2be441c86509a57004417d4d17880e31aa568cad1048526761d6899c8a6f148429b83188bcf1994303456589d62aaa2adc5331a4112662b2855a810f09ac68b401b881a19ec1d1832d066a006c02180870112126424b84170bcd26063218981090534a633d8a4c92db02944b645d58baa1902002c099013e0012693c5c916b60c92692c0950155348e34f8b5e9a43198c3044d1f8cc6247a68ec52d0c19346e289860c9a33082408982ce9a2f199c3054d01822a2ba46804abb957602d268ac5250c11344e29b8d1188161832687c5a30b3625da686c0170046062a685c39309e6279a493c107124d342629084e498e331c41924d07875a23ca53cc09514f13416275859f09992c362758b0c9a0704441058255059d340649f82d699ff18dc2f484c299fb0e4c24245c18b82190267cc961090933265b38cc9098133ce35686a900a5338e1ee84e283f70a840fd82cc99c30eb41e54cdd894217ba66bc44707992d0e1cb8b429993009c1864cbd8a421822647c6510ca611a414c848518f725841664a5d8a6e2972607c3930a1a171a5c7c5630b892c9e30a84470c692c86593881895fb1dbc4d1c69d01651a5e0888696930b0fd4424c03701651d563aa84cc90730ad42dd47fb8ff62ba44d182d68ff7045411482da8daf184c319460583e216ea25ccce1109220e441f85f90bf6212c42184b90ce2335a25ccb8f107220fc2fd88430bf2212c65e8605181e1f6c67088490f7233cc4238afd0ff621041f586d7097209ac4f18c8f0c122574426881909d214ac42282011076167c5b644b998f621045c784b9107220fc2fd88430bf2212c65e8605181e1f6c67988470f7233844248afd0ff620dc090825516422c5c230883b06d614ac26046d798f61ee465e8605181e1f6c4208107171e12e441c883f0bf6210c2fc884b19e6211c670884915fa1fec339865b106e0484426820b04aa2c8436b898508c131ee41c883f0bf2212c670884918f6337467c4b8f907220fc2fd88430bf2212c65e8605181e33844248afd0ff6332463d8671171d31ee41c883f0bf6210c65e8605181e33844248ce318f620da671c839107e17e442585fb1086335c66ecafd0ff60afc41c883f0bf2212c30a84b9197a18146078ce1109233cc42381211642106620c85ee897320e441f85fb1086338442484b9095e245441c883f19c221242fc884b0bf6210c25c84af19ba2bf43fd8cbd0c0a303c5c7c6730c5e338a25cc839107e17ec4218ce1109233f45c784b912b533f641c883f0bd217e4319884a971f2bf43fd8cf3108e20e441f85fb108617e44258cbd0c0a303c3ed8ce110921ee433886730cb6210441b884d0216082c12a86d7171e1322679cce1109220e441f85f90bf6212c4218ceb8cde149448a48398c0a20e465e4ce18c0a32f42fa883f1073029c41c4a6787fa23ca302c605109217cc421849f0be2212c2fa883f029233ac2f78605109217cc4218149093e17d441f85f1109632f41d783c11992131a302c60514ce212c2fb88430a26149429588450632211c41d8cf319c2213267dc4090c15338657e87fb0bf220fc65e87b9006e02943ed809519f6338441b4cfb8bf220fc135866712dd33ce57e87fb0bf220fc3dc80370bee210c679883704d6253c40c856704020ddc67bc469194533ce2fc883f197a1ee405287db15fa1fec04a8ce185260954082894119731be435f80aa94cf18142748afd0ff632f453386030cde19cc32d8847106e21341058cb9107e338441d852b0a3e210c422859f014a26d43ed8ac10f72206412a8563128233c665285c499c3299c32d884d0ce620dc33888410cde211c57e87fb197a02543dc8ccd87ea095467e4cb994ce181430185fb108630de0a4823e94cf181457e87fb199a211c533883f0bf6210c0a485130a56211441d8cd7047e210413587b919c220da5c6c43707260f9c0858b8c94cf33344238c371972299c421849f029233ac4978cc8997330dc593857b1971299e533883719db09ac4b74a6795fa1fec40c813d197a1ee405287db020a263457e87fb197a02541f2840b14ce)) (q (ReplayFast.packedGroup 6 0xa1465f4e43915e17cc72188a49c9730dc0ad87209c4322ac4598e21116e22847278e51107a0a7c719823f04a6392a728c8b311420afc716834d00de01b41a783451c9e20f4142829f164638cc11f82451252097c3e28123100e1a5c05881f301ce2472727ce2d115601b430b86330bb638cc12281cf03aa00743c84e4d80de0d3c13e827f03621bc4096824496672ccc2734e4b8592392608887c49c8f0e141c485e909cd38fe0528bee9c5f0e141c383e507e238ba716ce3f1c5a22ba722c24f09cd390e12e8bef1526390661b8e1e9c7f22ac1a6834f1c52229460d8d331c7b0e141c385f91c6138ee1eb85ee9c530e141c38ca31c5138e633e8a8c9c6f17e444e4e3592b638ce0aa81450e4138c6651889c9c5f24ac44e4e2d869a0d3c2f885f3183622ca715c5f3114938a62fd889c9c4f09641634e258cae22da711c30306593886308865d1a9d387e01187209c3b094c4d04e1b84d608fa70cc5f1115d385e0778e1581421c82709c5f71149384612c87c49c1f1174225800a9c1b09a44d04e0b8bf62292704c67108aa18d2703c389070e22dc32d86509bdf09b44d049d190222c24472405d93a2068c02e8def1bd237ec702c5f91c0717dc45d4337881a147c19b4e01901222ec28288c09bff099455c4afb92221a7c682895306222bea6fec1e70b7937ee0a28de913a2068c02e8def03a637ac5de88c29bf323ac2fb88d69bef185c4b44df58be6234a6f9c5f710b537c640685f7102937be0a389eb03a528ee0a3858d147537b6405820b1195379e2df8de509fe20324f5c5791bcd01764e8805d00b2002c30f89ea9bd7163c2bd800a9bd305144944de78b1a002a275c4eb1bce234c27a88d49bcf13bc28088dc89d7203440884eb101d37966f285010a1a223a6f2c8d50a0e224a6f1c02705c537861368cbc9bbf196c3088ddd8c660dc431a4ddb90ca199442c40e991da233433488e480c303a4076808300c125d61a589749bb3185431b49d1818618844e84c6b85a631aa4d5c50b144626ac5aa4b7388aa2dca6ebc157125137460d68dd09bab052412242278c32089a6e9c49d134d30b626384c306d630b26e8c61f0501373e2b884c29b9b1884061827e960315345804d698ae618ca4e5c8bf1ad2272a513c257144d372e128813503d60af2311cbe106a60d443114d498a623442699c57f0ae2279266cca8519b134be4d08d6d0f0121f6283887c9a1f030c07648678186219a684c6d519cf111c3184c7187ce31c241cc61b107129be12a8a6e92cb1484684423b875a2592119c23300d608ea24cc28509310ed628683b496db0fbc5b64c7189fe31c25bac37f16e920e61aa883896b30e046874b4386f62d0a508c37f16b1266e2f68ce68e570fbc395478585261e123fdc2630ff51a2616f86888fcb095c4cd47df8fca1f7a144c175051100fe01f8a109a13099c6844a378a2e35222c3c587146d006e298801a979b09545e64c5384aa314a2e9c2670ba529f624d8a7c896f126c25b44678afe119a5dbc287176d0c56016831496a7305c5a94c638a3634ba610c57d1a65307e0528c62982f15ec6104bed8aee307a4c8cbed13212f8e5f18c169b7319dc3634877894221da59cc82516711b7641e86dc84f322bc13c4b078c3e2c1a532c8b7001236e20b9c13102e505ee0598a6502f53726337899e9b8f053c1214dc58116010a6e1cb510c69370618183ce9b7f15ec3194dbd828a1d626ddc443089a002a6dcc8b700161d626dbc6f9059936d64d08d6d0eb1250612a89409b670eb44604db184ba090404a80ac845308a46a5403b80761dc26d7c42b08fd00fe297803e9b5b111c1d78a66940f14bc50345418616131c2a0849d088e115c0044cc78a2e331a6d5c5770c6536a6339896e9b4f17ec42b4cc98936137c5c0834b0a8e3322044c5f911c1011604480450315339e1e58ce7079936964888da198320942691c2991a45364e22e8638969f19cc5a74a5f99462e441a48417133a325c1e5472b820e10dc395809d14bd063e2998d5104a624cc6d0889d1b26063c4374da1923e19bc2998d5104a617e44598d930f02063e299818e9b3b053c3c1418f8432063a6c9c14102ce2b460448ad0831f053c63a8017031d3426684860c872b0e54089848695a32b440c543698bbe17941b4808f075535ee129855b04a635ec6c98d9d11ce32f46c74d9d84a635ec66d8d930bee347c46a4d9384a635ec66d860b1b2636746d04da38fda02843ad4da187fe367e2fc88ba9b3b17dc6c94d9b8c3a0ae43294d999ada1c826c7cd8f1b29364e6cc8d9289031d042404c7185e20e4c6388a569b2b184432a865103e236526ccc61104a635ec65e85bf1aee363c6cbc6511b2b16ec2a386329b27256c0a0814f0f01364608883931951363e1ed860a9b1b029c3bc4d8b8bf6362a3aac7550b85362e4b787c69b13090c6c3c141029e0b9a3c2c43d02161e126c2c3cf079a0dac1874d7d87260fd46be4d838282053c0064d818bee23526bdc2531af535fe14687dc9afb041c21e8785890e1e143134d7b8cb608fc0a0814f02a21e042fb875a9af317e43c042378312022411b4d7782d20aec1284d538a9e17ba6a6cd5304a115962cf856109d615942e282990ec60944488815f1a9916a615085a90c8135d61ee860c8acb15842b24d7395a605040a787789adb) (ReplayFast.packedGroup 6 0x328c44e806d04621e9442a81cb154222241da859f09e62e6c412820516da1f9c6f78d98869b178c1664345868a099c0e54345870a0e1c651889d0396336c70542bd8ce2182a0dac7a510a901b64ac88b3116e1844703405f8f4a017c036406f80221a82036c959116608c42df81cb069e0d1412f8b9b00da20f45838637047e05442c9406d846221540e5825f12b222cc5cd8825040a1dfc37f87730d3e09c4141806f128a22dc3088d4f0cbe06d202fc959116608c43d288550efe1bfc3b9869f03960d341a2805f113a01b441e8807104a0814141838904be01bc45b8d4f0cbe11844d08e15048101be41e8855046201bc31d8b97057a27cc4534389907a08c442a877f0dfe1dcc34f8959116601bc308893516560af45cb82c7114e094c4f9406d8efe1bfc42a886b046208144ac88b3068a2c1c0db8e4d053201b416382cd051e1f9c22a81b59c922282036c959068a2c1c0e5806f069e094c70e824103621bc4140405f92b222cc1188855068a116c22787e71142042c1c4805f160e272202fc7e7039608c4037806d069e0d1441e8285128a07cc1028825029624740e7805f000e06d21c4c9591166116c3f38855089e22840858231039618bc69b883d050a251410288250712301c1298b9a87130e1c1c48299053e38924a2c959116625141654d3792b222cc316845b0fce215422788a1021608c44e4c807104a3934102828f1391345e0888aae87070e0c7154b2b92b222cc3088617116e0a7c41e4af182260834167494585320a7c4a288b694b3009c18747a5839638343d249f39536072a1c1c1cb070a0e0c2978e2292b338f470c43b5876a229a435c825100f2a5c0e5c1cb100d1e4613384031a390ed60e5880702d61484578437984160b1a0e5c3b5115e17c40e540d385262502067c0d3019e120a0e5c1cb10aa09741bc81cb10aa1e444538e4702de1e965498e1f17dd1e461da88af046222cc1bc8611116e1f1412d850b1c5e17fc3b9869f1222167c5af82991b410de63e283b5115e22cc0e588550462142c1a6834f068a096c71785ff0efe1a745498bef012a008c1bc8b2314b2228433c8635089e02a21bcc1cb10aa0ed44578e3f0b45072e4598231076a22bc285834d00de0d3c1a2820b04ae0de414c8945116e0a7c36e861704fe09f43e28e2f0bfe1dec37187a50f2220940d88e4d051e04b4591824501ba072a3c8c299069e0d341a28945116e0a7c36e861704fe09f403680c70f2238cc05082448f4b0ed4457823104ae142c3e28e2f0bfe1dfc37f834f069a0d1414c8945116e0a7c36e8617054621ac1058383070e314c4a089a9164603e422a849113e6168e2fa889c8397185c118806f069e18dc2ac85c50b3e229c2d181b10396385a2d1c385071204cc09884e686f322cc43583b5115e095c118820b0a160d341a78383070e0d141c489590d1a22dc3e28e2f0bfe1f943b9877f01f203fc08681050d3e1b6459184550922100444480370302049c32082310f4a0de42d149f3876a22bc118850b1c5e17fc3bd86e30efe1b643d28379080e18dc4448559006e17140c081270b47167c2d181659a6e05924acc3b5115e256471787c492b320f4459886b076a22bc12b82310416142c0ba834d069e0e0c1c383450bfe1f943bf80f90dfe1b641638285164611542488d1711121f141448ccf026e24a24a2c38707122562435c3b5115e08c412b850b10d617fc3bf86ff1142082c1c383890f8a1a5c14c894512b3184432c4945876a22bc118820b10d6095c28588a10f8a17fc3bf86ff0d2e0a6415f85bf069a0d3c1a288b70d0a0a7c36e861704fe09f430b86350c66393437881c9048922ae0a4815b05cd1c8604a8c74876b0ed471e88b2876b0ed41308e4b12b50ed61da865b1c6a1c840ba834f068a08c42df859300de09844ad824100460574096812b04a20af430b82810de218da390c3b50ce61c8445948a589d22512390c26b12b62fbc0118e13186e1c821dacc8b076a228231ec137150d0ed611888ab10aa082c4528385070e0e24651889d131a0f9420288890f8a143401b8b9302220a641da8657116e18f467e826112b122ae3e28c9b080a0d141a6834f02ea245464d88ab164608c459588a1114a0e141c38889162e38c24accb9d0e9122ae13582310b7e0e141c48bef12b60284390812b186e04bc27384050a7122961298385070e328c44e87c504aa21547058bef1c82256a2f1cca50b8d08c62f182311c522292118c5e304c201b471688ab07060e242f185250bc201bc2ee867d12b2253c11849599156178c1c483831c5a14942ee866f116609b40a8824312b238da2f1c8af1c8621547088e4310aa22bc2f988a50be222cc2fa889d1c5a22ac1a6806f00da0d3c1a285e30c6618dc33a845b11422c8c72788071ca2055c412823103fa0a3c4f984e90a4e32fc4444e51848a029c1e48c2f0e41393e2948151048a0f2426445e3915e17cc45285f1116622ac2f485e31c43054465845e38bd2390c45785f3114a17c44598e2d115601bc03683830712201c2f185e1137608c22f1c8af0be622942f888b30d8a390c42a8617107a22ac27485271112178c33a88a1144e1dfc37f8bf91c4220922f1c8af0be622944558527111213a472188550be222cc2fa889d1c5a0d341a78383068a0e242f1863903e6113c22d88a11646)))) (q (q (q (ReplayFast.packedGroup 6 0x112c2b98b1c8dcf15745a14077890e01dc06a45c180fe01a42e086e7041d27060a289c09df334fc3424ef78226080c1664ef582aa0912779c14902b61da2778c07d090d393e2238e4e98f7082c63d8cfc9ddf07f414782c69ddb13041b283aa9dd73adc5d385eb0c2a38bc1e8402180420c3a754c247186e3aa2774cae511be13ec44a4ee7897a18ca772c6351bba18cc2258573163130e60ad8c389dc72ea44604ee183fa2a044184d859b0a009c1e746b58d6a1dea76fc5f50e253b7631a863316023962390c1370e413b6e24e85569db305143114ed785063b56623895a9da7082c2b24ed184162de2767c61700ba2f8261ac44718693b36181852706593b2e1478eac9d93072c3f44bf588d62fd2763c58503a93a762998e9c9b3b05046ce4ec58282053c3b54ec38282053c4374ec18be217cc46c47a385ce1e8a75fc6410b52169450842158b0208540ea4e698ae639a275ec6170c653aee128817383d205ca75cc2c309053ade31b86350afa1a1275ac45d14c93ace14781fd15313ac62be852709853abe2c58c2e9d5b095c0fe82ce9d5717c46154ea982b61e021a2c483068a10b438c4ea7854632b2752c36b1d3d0ee62238457077233742f7800900160ba2751cea30c69242e48585fe9d4718dc2c286849d4304042414e9f984215f4186802714f933262898cc89d3b19bc3044e9b8bd60ec469f86369d3305040a787709d2f090c0a78d849d2b09843c7860b0a321a0a3f3c9a104821f9c11f4cdd8c263372738c4a31ce1175e00c802706610e7e190839f0bae37666ec8278939f02944e74e93814e2f82748c4571d1f002400587789d1b186430d800a9d1700942634e898946139a0b2c02b02c93a1e2bc84c6944f143c5134e85861605642634e838afe15c413c4e819cb21fca73fc299059126e60a689b89cfb350461e4e7b8012002c3ad4e79889238ba6ccc7d71b321fe273bc8290af638ca66fc61119bd177e18283ce812302442ef4e75889a09e2739c61b1c5d39c60b784e29cdf20047174e6d92c20b3a735c20b181d39a62258a649ccf38bc4df49458c6a377431987f7128a20d2732cce304f1398e308865f0ca131461f88c509657110c5954e618b6e12842734e5f8af609e272ec6610c2227ea72dc4e914653966225845d04f1395e2bb84c69cab18644004e53893617ba728c65d0c69393e22b8e328a07392c46a8503112539362818a329c97142427e888e9c930ecc0e582309c8f38bc2624e438bde127c1714e41889618d271ec457088e2992595c44d07f62cac00482e5125538de1fd8e2f19c138d61d884289c4b114c7124e338012002c3c14e318a1e14144474e2f86160c24716c00b05c538ae00580090ed138a622b8e258b1226ba6d6c49b0a2a27a46d68bec9c47127c2f74e1f88ce09e270ec6351bba111c13c4e198bde261c30c800a9a0f10042278d069c2f197c33488e69c2b114c22282789c270414057417982f20b3a703c20b1c0d384630e85ee9847217c2b98c229c1f143c28588929c1719746134e078a1626a24d1c9a30efd34d62018d349bff272432985b500e137ee18c83e298df0acc63782d7011a09440f1807093f727ec4d24deb8bf623126edc6d512d136ee45c84550fd136862df86330c6a172c2b98b53082e19426ccc44b0af62c62680cd011bb5353e46d8665118d34de04a80ae9a53126c0a684c49a0319fc33388d0960b0a645824a739a0229cc4774d018cb619944674cf9918a196c4614cf1840a317264bc5b109c1318e37c82c8986b115c5a4448187260fd4512870f020e1202602c3c309921304097849d00122f825ddc11119f20b22501ca030b620924272499d885626725cfc3f5158d2dae49a84d70c5621c44624a67875a299a02fc05f1c1d017602f805c9683017c6f549eb80be27aa595c05f1b752bae02f8dfa9403017c500454180be15023fdc05f0ff52ba602f8d00924b017c4924ae380be2e7a4e2c05f1389086602f821895bf017c6024a1f80be30d2004c05f001127f602f8b408423017c108400b80be002a4f9c05f15d1272602f8ade92f3017c4bc421580be08524acc05f13f9240e02f8902855b017c156407180be01c247dc05f11f52516225857b14c924fe02f8ae700122f8245bca37143d22ce24d83090bde187c31082788f4b1e94418403f8a2e00fa180c16b0a46100418b8a0d09c61284251827906021dc2457c3cb004a0f32453c05f15c52286223845704f122761e583cd1362325a444cdff097100fe24d8a37007e0112435c49b174e2e02433c3eb07de22320c6c08b0122063242ac5210a26203241ec2671a392096631851b062e24ac575841704f101b6036831716d5201e309861504f11f9e01187708f8b0ec443347a58336114c22282790c5f184c6df45e380be24fa1cec5251a510c06180839d0659168e2cb8cf0876b2eec47543898cf626321c3c8df1b66230444a831700da24ac5c88385884217ba1c1c66f0fe10d764138bd111750d3e46087f308b623aa1a2c48306ba1212118c8c30fea116422489e48397116c2238457164506d64ce88c280db128c2f6831707fa24ac5c884171335017e03688af0b4601b4457805f04621f140da806d115e0e0c3e2806d115e08c402f83fd036b22242848a2304b206d2036c1cb04ce256445983450ce222843e28385070e) (ReplayFast.packedGroup 6 0x12c2fa87f3086e3cfc04e87ad10f622b408883eb05da1bdc37c86fd120a1afc3a283b7016a2fd4750848700fa2f9c0dd42ed8b7e17d4418804b0fe610dc79f809d0f5a22b408883eb059a0bb43a4873f0d3a241405a83b700f20bac4c0864108da075c10780370aea225417a88d70a4e2b5a2bac7ad10f63afc46f8c671dc50bb63f98111086e02741f5848705da2f945f342ed87d6044421b848707163c6c750894b17ea0b3441885850b7e1eb443d88ad0b4e0bb41cfca9710250bb60f9897f1ea6235a0ddc31d0b4d012e79f81bb0d0a17d4456887b0f5a2394176883100960d8e1298255068b1f9c409404b840a04441f582cd0dea1bdc37c86fd0d3e257c35f874517ea0e441a2842b1e6e18e425c85591e6a0a0c025434587d6044437e874507222fd437a869f1d42121c1cb8f0085db066c3178e5883773cfc1a281bb04a609643f341bb868a06ec21585f519fe3b8a025c1c70386012c03a8199032e2adc05a41bd84be1f9a0ddcf3f02223d441a285bf07d606ec3cc87930f2e1bfc482874505a20b3478d8bdf1d42120c24385f503e606f444a839f106207d4356872314ae0e6a0dec87b08d22404376883083773cfc088834505da0d8c3a4873f0dfe0b4416685f503e6225429a839f10623bdc14181bb037a07d425c86171a6215d432184690f8a34fc13c86410b2e17841c586b105d60bd450388d68aeb21ec0888f5107d626042348a110a7a1f1413c439f8a6a052c2c2858703aa016c3b882450aea039c1cf4363822216fc1f58bf51d42121c1b186f70df2241435f85f51246295e5f380951e89248e43d864502223d441f585a70b8301f40594587829608842c28587039e2afc72c8dd886c70fac08884870716120c2348ea117ea19147a885bf05a20b3478d81f30bea21ec44a85a70a6a0d641b182830972185c3e28d3f04f218dc55f828101c23a6412243639d4219140ba85c085db3cfc0888f51068a0fac52b87490e7e1d0c37f890505a20b342fa8901106206ec0de8ef71302248c1c682ed06c5295e79f81111ea20d141f58483090e0e541c685f5124721ec75f88df13663b8a480cf150296235c4808a568ddb0a0c0fa84b916ea185c3e2853d1a6209e21a2c3450bb317d440943459e7e044412a83450e7a1d2434f86ff059a17d40fe85d90c8611a43768ee28bb33cfc0888255068a1d2434e83eb10910d1679f83450df21afc2fa85d9112a248c2158a611dc509de44a887b0c8611a474d8dfb0c6e3a8c69f88310f8a10a425c80b7050609dc320819903b228426fdc87b0bd2190475f85971bf6237a530ceb7174e17a430a8e1e924717d47718f3f04aa0d1437c85f507d604442438ea10dea1a7c35f85d910f61bdc4828bf517be3d442df8923021e169a491cbe7012a1c965d082448b4f0e6c39287230e32169c35646ed912a149c41886ed1246127472c45d982220fac12a8848868b3cfc08883eb17be09547a880cb0c4a0b4416681f303fa07e41048ee1085610cc2ec834508da1acc377829704e217d443d883114221614751853d0c2a2b7c13c8b4d14c137ee28d8b0a8ddb3adc5d385e90bd61854376852708ce248c59c46ed881e20846338dfa868b2f7c2df8625090a0e6c39286ed052e09c4144812300d6020c2fa887b10620d142c2853d1239176679f8ee1086610ac7ac831b006e044412a82cd0c4a15f475b8f550c7217a430b86431eae0a242ec808f1dd93b860888255059a08240fc83eb17be3d442df8ea10906121c356838b0e463d6c1cd835b1eb207cc2be8f5d0a4e17842cb86410f26241477083b69ebb17d444a4f5b871600dc1c68f571eb317d47714f5782220954166820903e615f47a98f5584aa04441f587990d3a02d4770c5f5012a3b827a9cf510c82165c2f085110bea21ec75f88de9ea317d43d64f4f92c20b2262dc46d13012afe2b98abe8f8b112c3e240f3813a095435e86bf0d92241437c80db076e0b3c1648c5b18a600541b081fd01e53d3604e80ae9e9726846014f498b0618e27a3c25f13413d1612f824099ff15f40a8852919fd3d067a08d729e870bb47804f419bde300a79fcb711e7a256c0ad81490ef13cf62fa87d09e77162431b46a787d60edc24380b500fa2f9c18e839b00721a9c3944f3988ba112c5a44f378c2e18d279ac6411e6a190a752c03101692d0e30b8b428dcb309c7528c20870710ac21b83830c69083e372820e872310cc1c884869e6b11b45ac4f3388ba112c7474f3188ba3cbe2c786369e5b1d242434f2b8c2e3a8a2e0c5c10c813ca623586429d7311ac75c864287d30fdc1f487c69e4f0c0c1228f2591560f3a791c7730d3e2e5a72bc49d1cad335e1d78cd69e4324cc790896e9d2f090c0a88e96936714744d94f1f9e3e0eb45508ca31a3a11ec1a4844719313c8629986829e3f14dc3064f1d8ac6175256ec4ff0ac60e4c56e49b3893626ca750c46d1d411706166848703ae170278dc113059a01fc2434f19840a29b478bc96105953c560a6858b1e2a3964309849d132a32c4342464587020dfc3224f1599fe18e429486849e271b8c2e34f1182160a3c1644f0f9872090a786cb39174e20aa785c4a309b93c2629589e89e0f20cc14388189e0b111c7174f03860e13225aecb5d180d3c065ac86409dff0f9c5364efd8cde25aa77dc1450ebd2d0e31a8ddd0c66)) (q (ReplayFast.packedGroup 6 0x18ec15f8215112e00dc0bd81fd0bf620cc4a788d88f431f4c15f8255102a063c3418cdb17791e5e27489148e5305143a34215880a2b2204fc09f1d4901f637c86bf0dee241437a869f02220fac03d807c82b3056410a472380ba2d32377c0a10f011bb602e8c028d6300dc28781828d5317e440a439f80020e7a353c5f90839166e3fa85878be21fca20ec5f511d50e7e7558368870717c447243738be2204a1b4c5f911d5087e2fc87d280030da41c1800083a307441b9821f03da24721c1c0cb04c208fc5488cd4800300041c183688737117479d438399aa256c627814913dd0da600082ed8bea2332107c1050d3a3d320ebcbfd0489061e10c818681833a641214079886e027408883eb041d00162fa87f280033cfc002800119aa256c0118c0b04aa33544ad802304a6000c0eb84b901820da43eb807910221854309866f0e8e017c7a4800a81830a0c14f895b19aa044410282cb0dea1a7c5cb86410b2e03046f7896518ed030612a80c083af094c120823f0046185c0eb80c198722f2a001c0c10ff21f5c4da858719a900060028f3f0002004408883eb0006027421b820f9e220e7c106400382220fac10784b90506000c164420f99aa083c4ad802305da0da66f78a7500190bb604a861702220fac03c829783fa15d2107ccd5012a04441f582050ae9083637e874502220fac62d82ec80f320443eb866f1dc90006002800100230a6414f84b90c2e09f466a895b004604b45f04001800a3cfc1f58011086e000403c8cd5012a01ec1cd826d173629d4417407b82222d5c10486bf1b6d01e608883eb041a0b34001c6f90d7e06ec05740019e7e0014008842d086610dc21583eb052e01e40008003018209c408886250162048406e80a100f61bd437c869f0d7e2fcc107808d024501ee090807b05a1083e3218469041e0da430a8613182e18e456f866f00190da631b8e35182d083e32085970c8620744178ebf0cde20b45e2851906d101ee4ad8ed7041e18543098b530c7201ec3378c6c80073354002400182220fac1c186f50df21ba434f86bf0c8a0a9c32082a517e6166c5ac800100050e0e08882d1059a082c0608bce80f310ac25c80770c2e19bc31b841d070620bc03c805d048a18be050800c883b12e421b811107d610722e0c7d70ff201742c3c0a10e8d107666a895b0182008c20e820b0aeb2624166441d8fae3b3c3fc42978376001203cc617070620bc0e488fd182d004608883eb002206ec1cf8079052e3c6a1cfc6f90dfa1afc3a28ef101690e6e3eb87f9102219bc6e485850c721854309845d16310bd6106839714ee0b32008c011018301fc6f7895b152e008c39d4011802212e408880c1059a0b445e78ed70416083c30a861316a633544ad8023015201ec0a285fb0eb501ee0ae882f00be01ea107c95b19aa09840fd8145025e20bc2f7866f07ae182a0fdc02317c103061f5898108da1bf43a281bb05d901fe6f78ad3029e052c39d407b8cde18e2001c0030181004608883eb03f606ec62d820f002201fc03d8aba852f322405a420f8c2e1e846508dc90f3e082c3d5401183f6185c66a895b004600440ebcdef17c1004666a895b004606ec08883eb05ea1cf43a4873f0d3e1bfc34e89050c8a0b4405a83b705be00444c0864108d60a5c0eb86a11e86083a17accd512b6008c0dd811107d62f7c17682d1052e1fe40ab8bca852f09c431281f90d661bbc605829685db0fac2438bf50dea1bdc37c869f120a1afc03e41fb82220fac16686f50dee1be437e869f120a1afc3a28ea1090e17041f5848717ea06ec03ec3eb17e6191405a83b717ce0b7c03e41bb812a3352002cf3f000a040e12c8362809706f4409400580960a7c14c8005085610dc2fa84b90fe6026e30b8d6f1dba18dc0618ef880df003c679400580de3cfc0888f5100960a84151829f053217d425c8d6f016e06f440981fd000a01cc04d87f3013a035204dc61704fa3b74061868500e234c40d58278800b185c13e8d6f016e044400280d50fe63b7406186851a6234fc13c8637035a03843b8809b0489035614782cf1326035a002c8ad0d5e21ec04a8005048a04943b8809b82b63b8a037c04b053e01bc21585f509723cac41840778c6a185c590406f9e7e04447a8804b05420a8c14f829907d617d445684b910620d9c30b8d6f1d4602dc20e8e5908c21fcc1ac8ddd013a1a142df8a97102601bc04d81030d7a1afc364874100ed026e34a86ad0e521aa41cd809b1e5901be04e88ad02220fac6a3806f058203ca04dc69d0d9a026c02a80d480df0c6c04e8175006e351c4bf86c111ae2a946338ee90305012e79f85f506c6012c2fa87f3086e3cfc04e87ad10f622b408883eb00de0a3c78886f50dee1be437e869f0d92241435f874501b60edc05a8bf51d42121c1b0804d00fb0c7479a85a680df012c2fa87f3086e3cfc04e88ad02220fac0dd88e500fa1e643c987970dfe1a744828745059a07ec05a83b71d423c6c77f820b00dd01f62fa81bb11ca20c402587f3086e3cfc04e87ad10f604441f582ed0df21bf435f8745016a2fd475084870722190403e8b5885db0444166820b073d06ee02585f50fe610dc79f809d0f5a22b408883eb0b7e06ec3cc87930f2e1bfc34e89050e8a0b3405a83b71d42121c78d801117ce0c741cd86a70e4607e435641bb8b7e) (ReplayFast.packedGroup 6 0x1a7c54283170802190c32084690b2e2cd41f184e90bda139c0af824d166e05f215bcb7913c20354000820b17b62ff42df863b0c2e360415b87f308aa18dc2fd8dd111ad0ade15b861704aa032c08282cd0df21afc63f8895062e1004506864b13ea18dc22982790942154c72249f58c2e27d42a682790b1e08b474481b096f3035400089e117fa09541058bdb0c4a0ecc46f8d9909722e5c5bc8799050a1bfc3f982cd08aa03e41444d9993c2237c0008bdb17fa185c5d48d990fe6115431b8dd19a8211cc3e24d998c2e13d42cf80cb1b3218dc229844504f2031c5d08dd106a6368672b80250489035614f84b901aa0a6400089e117b617d46c0c3b31752126c6c08ba109ba09141d880a91a823a2a06ac29f09720a6400089e117b635bc05b8da10bea03526dbc00900162f826d0c9e10bea2ea206acbdb0c2e2ff412a820b11be167c27a8d810fe604146cc809d0c6e10ac229844501aa09e41b388309b33082c2ac858b0b8a20c43b7828f0dfe25026c0c61708aa37341cd8ba704f1352e1428961886e042c16589611dfd26e628b89b885eb044c17a4d0d8c223432637c26518dd20961fe882480df00a40374d3384ae381a697c677138934a60a38eae96d718445b54d0d8cba3682635c17518d501d61ff8f1e80df01d403749ab84b626aa322c6750c892d0e6fb8b4299ff0dc46cc4c9d8c223942644c5171a5128ee24f8a3a87d311f41f44c6d82ea3ba262dc44f1c9d313e32f8e2496d72dac36a4c398636379a619c57d1a6500861b780209373126c4dc4c0d8fa2142c3da4c03834e192a5ffc50b03012ff62fa8be6821304241674bf5820a3d325f4c3f118292a961498aa50fe12f961498be497cf27843e84aa585220a1c4178aa5108d2f9641884b9052e2a025edc5f913c210725e7cefb0fb12f0e338891295a314b4136815115a12efe2c28ebc977b19c45e14575820a02742ba4bb18a92129a5d6cd8111cd2e562068caa96fb35543e94b77905e3b444164b6f881a0af613082bc964318d45908632947f114c51f4b6798fe28a458f4b218af6111459149e1800227841dac67119150e262fe847d076a0e2200dc40d193a006a079c3ef01e510b6130842c95d703fc6194adf824e303255fc6bf150a2e5255dcb6716fa1382552c05d154903ce082843f01e631fa2e0c0790b8209124f0c26113c12ade01b8180954b18bc5ff824494ef2dbc4a88be894c301e411f4a57847e090461b8bda806b043401a8ac6940f256c66a8c77029217dc46949e1843e00042fc85fd08fa17ec46c83b50f1e29a47548c370ddd264e76a87ed105601746d18cd4929b082c5bb45358fa61f3c3e68ed30f95062614f8285129905a629a8219130205a40c449818a6a08646a5807092cb0bc4123492382ce0622490ca3d0ee12406686804491fb17e4473481d84aa1aa2394c4031a351bc669f82790d77114c31846458642114c22282791a7e1b5a2ecc205171d169e46f8c7d11210a0630b84dd0c961094140443382aa05143b842e185c21332216c67b138d0bc674c881284ef1f5c0a7875e841b054461c407980f205de0a58141029e1cea03cc7f902aa1ca2000c07905da2e1c000407d82922782000c63b057e0ecc03c80010bf2233a03dc26112b63354128802302561e0a03cc07d026e09142fa80790de201ec40987f31e8e2d3203cc5f5103a176403e86f100f605dc03c81b990262a5c4184177826e038e129823e80f718ec15f83b300fa17e42ec86f1103a1c8c20e81111ea20fac09b8245012a01ec0bb842b085a10cc10682890242038c0dc86f50df21ba434f86bf1a7a17d443d82771e6a23920dcc13705a21a5c0f981b9041617d44188ec711c9083603e85d90de2207415f863b0e4604dc2fc841d048a02540bb8433086e10ac1f5807b02223d4430b86350d0a083437a86f90dd21a7c35f8d3d0bea09dc3f9420d812a05dc21b82d10d2e06e42fa829682ef0fac03d81111ea205dc62d820d016a0b4434b86bb0d7a1afc0dc820b0d3e24143a086451d720edc24384830bea0b7c5f385a71062239475f82f111be319c46b481d8de23cf2073c0e70896017c5a081a503a51bc65c3807c8ddf1bbc3fa45d9853e12e403e8b87166e1bc412f85d88fcf097c40a46f18c7601f42fc8299057e2e1c59b8f3d04a604dc20e8617048a17d4378842b086e3adc14b813d11ad1bc609b8245012a35bc05b861702220afc378883103fa04f406a88d70fe6038475b46f1848a35bc30b86f11d451e863e9825911d51c8e12a82570fa10e7e5a687f2852f20c439187f282ef0fac03d8177041a1a5a03ec63b057e0ecc1cf82610c760afc1d980010bf201f440a839f0f421f4c65088331a5e1fd403c85f90c760afc1d9800105321f9c128417b847e2074120407d8c760afc1d980010bf21f4c1cf87a100fa12e40bd8215112e00dc47e8297106523f61f58111177e1c7214bc23f0482008c76c407d8c760afc1d98001073e17e43e987a102f60fac088807d086e1fd411f8241004602543c08aeb052e20ca03ec63b057e0ecc000839f0bf21f4c3d0817b022201f43a486ff059a07f411f8241106620760118bb080fb18ec15f83b300020e7c2fc87d30f4205ec1f5811117ea3a84243881d106607f434b892100f920764a78bbc8fcf2eb411f417b853209440af83eb0222))) (q (q (ReplayFast.packedGroup 6 0x1fcc321827504e6105407a8193006a0f941fa896d119900d65e0803502222e62641c0f30a6a207425c881304aa2fe437c86bf112a00dc4c98105174234941224b9f84aa2f0240ec0f310262e7c524853501e622544c988eb04e22f9440e88cd07ea320c5e787f2990714d4082825501e6225401b8bc097cb0a445f24c198bf223025cfc0f3102629244c9829901e6225429a803704aa23ac59f883103fa306414888cd02222e7a60cc0f3132620761d6881d195222ce30f8800903b0fec1d68ce11166207259fca81014e0d9c3b88a3b167e2c0a5e7cba1125129260798a0d86d22302060c25f014a03024c9c0f31bf120f609e8bce8c0f17dc47545d585220a4c41882970865169e01083d081e703cc2d385d50c760afc1338f2113c2230a2eac0f30b4e175429a88150c0e12e414f8897006e095446783f502222edc5e046078c760afc41e85130936278446183ff075a181c2f786830c3e18846198e66907b18ec4f088c307fe30622d3c0f30baa0e244618409107a03cc40a80f30712230c20488970baa14d452488e70b4e12e45068993063128361d68a0d103a11344f28b071001169e1058255053e2edc76882c711c21be437d8a850dc6169a1c4c0d50712239a5bbc57f09811556053878281e7155407985d516ee18ec15f8dd117230eb46518b91082e10845bc4c19875a0c646518b91082e18845bccce1115e390a5bbc3ff01e52aee31085ee94af188471749938936262c1d685ef0c3e2de42448b2a903b2de41d68a0d100238da352c4f309ea200a2aac0f30812175441e85548b4f082c24d8513006e14343528cce8aab169c07984090baa29242aa46a5830204dc0af8aba8aab12e414f80f30baa18ec15f82610f1e346c27486a5101e20442aa859f16be055c1208795014e1ae43a3849f1832372a352c5d504c2346c25c828701e614d412a86a519062dda352c25506320a7c3528bf88f2300dc0828ac68b4f03cc2ea85a705223b52394ccf712a5169e29a840914921ca4130878f1a36253c27485550b4e057c128829914ae0c6410582c70d4b1bd434f86a48aab155440845a784c2253c29a8791006e169c449873710411e462548a5704c2082c0c08a850df225044c9472984a609543068d1b1022253c2748555901e1fe4102855481e7175467480f30baa14d44f0888b1172202401b826102220fd412a894f104e0a441cec1fd158d03ce2ea853501e612e414f82870f2220741ce89e10e5220223d5c05d183e2a02394c8bf04c2253439488bc81e71e4440e80f310120354216881081e7376414981050f5604dc2018a4901e6222c45f803718ea250404a8cb881e703540794dd98952100c5248a5704c21ca44c9c9930e6e281a52bc26114ad1eae2018a491bb222fc079c8a911261eac0794dd981aa082c4a0888b12122d5240ec255103a2022051c0a301dd36961758ce0805b00b401483229ac30dec1be8cd08bab369429a85d507fe0eb431d82bf04c237641c4896d11ce1fd46b088151d2e029c6f787809ac32ed43c784e9112e00dc6b04bb5851e2ed26b0c20b04aa04145438941026e1be463a86bf1a492f3e0fe8a868bab369431d82bf0bee0ffc5e7880d04da3c844998d450baa13a446988d5194235825e7cda50a6a18ec447803704aa0eb41ff82bf04c237645e7878f12da175427487ed11aa04144a0820b0df22a1c35f81371a4a31d26b0c2bf105635842aa4bcf875a0ffc1498291057e09846ec824112b625b40538bce99a3121466883229bf7029c3af4df7879622bc1714de7814e00326ecc3ff14be374674a831894bf0ffc1d68a5e9b9f17dc4614da593c2366670188c29b03209c64287e89aab12746e74ca9888639d25fec6170c6d2f9e30b8bd097b719d4613410984120422459c8b3063112c61e584b10bdd2de62f5861f0c422d9e71783ca967f18840054b3787a60f3418282e680db147c0364b33893a15c44f44a498cf625aa29ac53504c21f42219c4330489246e280813d0ac63bbc48d84ac93eb2d0431b496585222a043db431d8ac604f437b86f90df61d2c54286e3095a060c18e85c88a6b14d45f3863b0f8e1f443da89650fa60af403a49658f6a0ffc68e8d548a6b2f9c29a87c70fa21f4c00882bd0f9225943e68b3f0f9e082c1ff83ad139e24cc5b18d1b0f6613a43e087cb02160e4c4fa8d8d19a927d64da8f0b0f6e2b042b18ca892cb25943e7866f12dd259615e87c904160ffc1d689cf0f66042c0c487b9047e090426e861711f704bc74942bd88120af229ac53517ce1f1c3e887cd11f6146449948fb8c4a18ec15f88fb0d0625746aa48fb8812346c6aa453597ce1f1c29a87d08e6f07f427a85548a6b14d449985251aa91a9667b86428bab19ec67d45358996189429a87cf09ea082c2aa894f0f6d15562cf85670b8a17543b182991b49134627b84ed111d00ae016802b09a103562fa80d483f7097c11f8241134207ea250c5550266129a200c7370d4a00e215bc831052e052c122424d902626845a6896481ab278406a804a82e32e8473e40d58bea035400089e117fa09541058bdb0c4a0ecc5bc82b7049a1fcc22a828901f223ec16681710dea1be434f86bf150a190c32084690b2e100444a8a49165e2d52200c31708022cca126c9e101aa2de415b84b900022ff412a820b0e362d9c37a86f9112a) (ReplayFast.packedGroup 6 0x2c0c2f5862107960bf413c47259bee17ac315ce930865159600886068713156403e8ba11e061dc20b9cdcd02e62d3439241738a4e127c0a484671aaa09e2036c01111d63064008c0351546004200dc49f1d2500460088035003605cc31d806d0712102c4c6895b19aa183c053874680db01b45b14389802200d42058389091314ac3c74389803600441d68389006a102c0b981850a6a273c4c6826112b6335405384890c1e379c2b2875a8c1f0eb409785ef0c2618543158a35001515964e78255075a082c34b86f50d3e2d7c3f78769136a04bc41685ef123618ac6d244898a6a2cc44658ded11921e0c3f5812f09ba062425c438985320a7c25c861709ba128413e434f98ba265c0e141d9881614ac02141858cde2f12008c035080a006c1a7862504c2256c0088cd50f1e2a7c5b1802309d202a44f089cb117622f4642820b0b3e3c74413417380362dbc01a408b915e0f2c017c2fd1c59006e01a84050c760afc307802f003600d4202838911860eb44b68bb50fe900be01a84050c760afc307801b006a101429a838911860eb40b9896d0fea256c082802f1765006e00d8035080a18ec15f860e803700d4202801b01160a4c5528185075a05cc4b687ed0fae082c130856516c6281a0c2c0350036022c55280d505260a446c0408b806a10140ec808a82e710142958a9f165a299c7938489165608f46e9408b806a101404583ad12da006c63e818502e60cdc2fb88d5129a234a0b9c26105320a7c12884b902e62872045c9e1006a17dc63e88ba80870c0c199832d0116010c00c80171929183e1308ac88a7717b42518df689ab167c2ec439d840a20421a7c9e110110cde2fb880c83b3147c3c741bb8bee20aa017c03500362eb401a8b95006a061410282cf0df61b8c37b874b0376236440a85630a0204f441e85c90bb212b4017838b0b3e0bac19b88e0837700d42fb880d04c21cdc5b088d2830b00d429a82551aa237c200dc60f04da006a04dcbf50fe500d603a81bd00ea12ac0c288cd0a6a044444a80350c760afc40984d5013606ec25c829f03b21c6c14286f9073a1afc4188c651a7907661d986250fe60d3c0ec41bb875a185c75b88b31141026e26a83b300ea225429a8813006e12ac0c288cd022200d431d88d70a0e026c41881bb0fe6029421941bb857e18ec29a803500ea061426a88cd022212ac4098895006e0ecc283809b106206ec25c829f10f906ee30b8ea3088e228422d8c028137189415f883d03760a0c147829909721fcc1a7809a89ab01d40c28001118112ae1b18534873b0fd408880370739061601a80750c8a239406a88c11b66113c1fd8df7076a14d403a80350c8a239406a88c106c636cc1fd896d0fe6113c1e58df70c76350c010834b06da18dc2f4861709720a7c38d86f50d3e2d7c46f84ab106226d40a281d303aa04c46fe84e1030a14ea255c075006a191447280d51b6623041fd896d0fe6113c1e58d4306da18dc30b84b9053e14d41b1871b112a235c27f8205063a012a237c03711f50ed61c7849f127107660528eea837707f409e8a7080eb00d431d81bb03b22ef403a42ef87262eea0ecc1bb04da24c40dd81d9006a14d439a8a7505de11ba1a6cd6d1bde21ba177c26d057e32846f7824113c222ec45c88bf104e307c27f8d650ac61fa41478d90837706ec01a82ef13c20d3440442ef837600d4177834d8c760d341ff82611722346c18c434d87fe19c4227838f0c690bbe0dd803519d614d401a83b503b211bc01b825513c222fc45c820b0a1a33340888b2f14e106ee0dd8535006a07641da863b13c2202417784b9069a19bc4b8434d87fe273c3eb82851006202c1fa8111102230e41c9834d0e362eec37c86fd08d21c3c3a2892b14da0c442158da5063d0d36401881118720eb41ff880b101a094c499896f14be14e426a85ef0c56256c6fb8079136e08146c842ef875a0ffc30b834c837700d4177866f12e21cd417781d9006a14d4255881d097212ac01b866f04aa278445d88b9022223ec41386c71b92106c3098b1d08ba1fa460386f90d7e06ec6a348fb8506082240ec66f0c2e18cc2b986351b92278401b8255117622e45a188271d92044414782088957278444542ef8a6a076401a8735095612e46f282550c760bbc1ff89cf103a223444987e316ba22441ff89cf0fc6223c1d6826114be1e3c4b784d50bde18ac6708df705d626d448d8820903b0ffc4e78b3104aa00dc40e88cb0fe221f61fa8285178120761ff89cf04aa082c01b8b31170e29c2255c61705de0ffc1d6834d89ba256c47d8d8485df379423782ef13c222fa177c03704aa035410588bb0f4e21b445c869702220fd41c98a6f0df629c463d834d05de12ac371846d08d627e45ac4735876a00d2237c88b01aa224a1c7c5eb0c2618545b3420983fa336443e41d9802200d203ac26700e903ce48f88be806b264c01a80cd82a229aa05cc0a70ee102061438be4806b264c0798813103a12e45248035106202046eb87f2810303cc4758287053e225429a803704aa22b43d6887b020a1c6c37a86f90dfa1ba434f86bf0c86190413a8273017202f40ec854317320fd423787350e7202ac38c86b3019a0e3c1048080973304145cf403594920eb407988eb103a12e4143829f112a14d4409803704aa22b43d681fd17f21bd4374869f1906)) (q (ReplayFast.packedGroup 6 0x5c627a850d0a02237c44a817111ad06a6065812300e206ac0d48e591b6e0e7c520863685db24d4107865b05d90f8649a89d482f317d40bc413384fa04cc1f085ee82f3017c2fc88eb02f22edc4c941798bf223ac02f829902f21a4433188e70f8a1fd41478a691066328440a8b1712ca225a3e2c2990196256c66a826118121bba348c29912991a3e20f85ee869f194c31a8af9021f37740878632841f194c31a8ddd0c66112c087c5471b6d017e2fc82990336017c1f883eb021e24d40e0c9d5083a2332087c8eb12da233a037c65f16e5017e1a7806f00bd026e107874880df0a6414e829b0bea01ba04cc65d1a6232743298af90b5e36da037c19b126a27543e2841d0372233462e86f90d7e026c0cd8935083a275446681b918ba1be435f81bd1026044404f86fd0e8a0e4437b895f0f5a21ec45680cb015e2b1c0878095013201bc348824508661a3c09b8831032e07024cbc501027a05f23e2c19b126a1074472865d0caa11e469f8632883b196c4a6434f8bea17e414c88eb04c2094466a8bab12b5017e2fc82991326017c1f883eb097207b60bc89d51396196c4664179919e0a5c47540b788f21f1202fc4b900be02dc2fc8993053205e44e5865b03da044417641ed8bf2264c0bc82991396196c0fd81ed0bea17e44c981b918ba1be435f829904fa06440578095048a10cc09b8ba110620d3c2b188d683db2334699880a82f317e414c88cf022209f40bc8cd512b6008c096878082f316fc15f88eb0d0e34cc32988150aa607b454e85ba816f17e44c98299052e274c32f841c80bf17e44c98299132e017c1f589b71195017e14c85f9132e264c02f88e7108e07ec4e5865b102235bc05b88cb022223944ec87f1013a05e436549d984fa27644ff8dcd1b6d27fe472881106ce06b4417800d03fa1bb44e889a88d9710dc06b41798d961b2435f89490dee02d40bc85fe93b323944088f31073620bc4e88abc939709f432a86531bba18d423c85531395017e2fc8993053212e402f86631299017e2fc899305320ecc02f86a69397002c49f405f8cba195432986351bba11e42d7893f00be11824dbc8cf0cba19543298ddd08f216bc71949979326385c4e949938c221874425498981e202ba4b6c2610cca271a4b2c4050f1d253632a83db131924c612a8c5e9243204c178825f048e0284490491b8846031a47dc05d0eb221f60508ef4903b256c66a815501511cde4fb80c68e4b02845f046ed8142056c122464581421d62029c02302561d62009c1c50386004c029413184a6191413e824104a204c4116839f06a6008c4ad46458c3a187c3108645102e1fdc5328a3d01420d1a03dc07b1199191630e8f45102d170641a88311af61fe203fc07f0b810a5e33289d280ff01fc14b8ca11bde1cec6b687d8856f198c5e2407f80fe0ada315c57d0c65177e2b98b2282d3097c0b441eb83d601c22e6cf070acb0a444ec45358fa625941498291050e1ecc3db86ed0f71135630a844517b512ae0cd87c6871317cc0b9419b8bea05ce008806d02e6066c1d9838908ae22844038db310010e2601a817314ce066e008819b0fe601b40b98035070f0ff44e7419b8022235c1c4801100da05cc1d980350c760afc0cd88310c8a0e1c22b88a1100e36cc2f784a50c550e1e2b28ea28337066c0088535020a01b40b983b3006a0a3c3228387037a204c0fe813d059e1bdc3a584d508ae22844038db3095513560de8813064213542b2863689ab156469f85cd075e37dc1e58c5905d6237c27784ac895717bc25287711d26177a1c3c0110955066e0368173002218ec15f8685070e20c40cd84571142201c6df438780222334472863b0c8a05cc1d98035063614d414784ab037a33c440986fb0a021b8c26a83868c8b21f40b94389802201b41c4864511c90e2629a801103720d8c1c441b9841608140dc43898022235c1c4803500da05cc3928407089e14d408282cd0df61b8c39b8831152e18dc40985590af6163c28082790b8a0ebc2cf8df715aa237a39bc535020a004446b8389059a1bdc4af86f50d3e00d403681730e4a101c22783b30e6e12e45cb88df0a7636cc2f7473791ae158c14780cb037a204c09e891b03860bac0c883cb075e192a392c407089e15962f589ff100d0e260b9806d002214d414c829f0e4a06f425c88311026185c14782050ac604f44a0827d0dee06444af81c282e70044460800100da05cc01a80111182035447285270afa19d448184c11d62009c03e877082e700447714081813a2624164406d80da00d42b28303002223ac040881d119a0ecc29a88fb0e6a204c12a817305a21bdc48b8db314ce0f3c21580a70c4e2e843b88559185d05ce29a8011006a01b42b288fb0e6a204c12a88eb010220744668299053e12e459f883103fa317437b86fb122e1b8c39b88e50a4e05cc3f9843d0712189a412c82511bd23ee036887d87fa00d240ec01111d61594040803500da101c29a873510fa204c12a881d11ca2534452c8df1742285243ec01111d61594040803500da101c29a8725179e20c43f981050e6a204c12a81fd059e1bdc37d89170dc61cdc472881d8a4e299c5998ca88e6f159c313842b11e617b45d08a15134e229446f4735860614bc0a884c5192a17a400d45658022159446b4725806a101c0088299053e12e41b38ca90e4a) (q (ReplayFast.packedGroup 6 0x24d412589d4809f08cc00a403b820a005c01d4041949a1364731403b8416040a00ac09f020a005c00a83f104b2020200ac03b013e027408280170336010412a8813009e014c466843700a2197454b88e50b8206e478c82cb0dee1be437e86c9120a1afc3a280d701b60edc4a580f5082a013400a8471080202b2028c1e10081013e04f803b0082095432f82ec8083041400b82c90df21afc020805317e9010632f83688077037c129825504b2204c6bb803b07ca0fbc029889508ee01c41d2804105e2125c4c0808d15c2154201dc0df04b2095440982531aee027c00b82bf009e233401d816b153a0ae44e484b900a2239454b81b91a9622542918e99046d01462d8851d043206342f2403b813e037c12c804f119a10dc12a881304a6041400b819b065e24d454b85c1007623946ca820508d23c5c241403b90262a5c6bb83b30c6615f42b98d3f00a20ae40d984791392204c01d8987121e05a2028ca3d0caa2ec4347403b9026103c18c83e305e2093c2f68187026a00ea027c0df04b20954129819b057e093402785f9013624d4409816b00a238544d78a97153a27246bb84770602398c178803f046e164c26983a10bde0f5c24740518b6e337473083df0ca1013e06f8259049a095440982531aee066c2fc809b126a013c5a38a0e809f037c12c8255102611f404f824d0bf2026c0cd89350382272403982b909722a5c2e088e50372237c43d88ad0f5a02741d986310856114c22282790a7a013c1db82eb1dc6240c0a884c6809f027408280170e5e1cb436680d701b603ec05d80bd009e01444bb88ff0b42058a126c0df04b20932197c0df03c3095417640df813e037c0298105002e020206fc09f020a005c19880df0336027c1cf8935019611dc32885b71c2a11dc32885b713aa0ae40f082ef04f107866278ba881bf066c04f832f073e24d42df83d501be0aec23b8d9682c7064c0b181e087ab066c04f832f073e24d42df809d020a005c1d9847713aa194415d85bb0a8e153c318842b03720b1437b8ee317422414620439f820a005c1b4833187e20202177c3b105dd0cbe2fa88e5049b0da404f80cb033624d4126833108ee31843788445065d0cc664982b91cc90cbe1d8847705df0314214424d8b061aea081c2c5145231fa04fc09f04aa0934081865b05d9040e081809e85db17e404d424d813e096412a8253033617e404d8935068a35ec66987d70c6a117422586331b6e043c2a4865103630f542f7417b85720d3a04fc17b002e093404f8b3105da1fcc32d819b002e1fac59882ed0fe60fac0bd8935076606c448a82c90dfa1d143f887eb0c6a3774215846114da105c3f1851f1b290bb6486893a8363347c13089150fae34540d887ed0fc600dc1048d0c813f17d404f417197da306c2b988d4813f05ec126819b126a005c1d982ed0cb6197446688e5022206e416486f70df21bec4af89050d7e1b8c771865b013e20c40ab8a8117a2039c5a6409f8cb6014c0b8809f05de10ac72c8ba1048a395c04a8a4e85df196c0b8865d11ca21ec4668637158a350420882ef11be126c4c342ef89ea17242e285990e2e071c09b8d3704890bb60cd89350c6a18cc6ee842b089636dc08785730af6152432885ef08d20f544c68053119a2394418811112c633c2161c46905dd0b061368cdb1bde35b43ad424d833605ec32f8b73049a25b43f942978cbe1f646ef8b20849b066c0bd865f16e6005c1f8893b0efe1bfc12687f102f20b1c3eb8a97040a1f62126c17b0336197c5b9865f08ee318412685fb0fd9093662784d5164508ce18c81ec841f14645018d2083db19944e38d350bd6092c14b41ab8cc6220428c85b109ca13841ec8b4a82f71a9c2fc826102f620cc0d5896d119e005c0fe8111058a0fac37c86bf016600dc44b82610bf62ee20d8c5311a4106ae2fc86a704c205ec41988151a3e239c0d588cf19e21bec3718aa1112e2b7446c815115a231d40b386ee835725b435341a98c3a0ae413e895b19aa04b4392407f836e01fa0bcc20b0a16242c16341719026097c126405387e20fac4664017802e066c14c817104c209444ad805319a905c600b819b14f5035e082809d01ad04ce1418285128903864d88589137d037e1f883eb13aa233200bc19b0bf2005c12a809b126a0964129829901bb08fc20e82f081371e846bd881480bf1fcc466828f0cbe1e9200cc65d064218cc2258d3e802f017c0bc80190bea0a640cd8935069e197432d83e1058601ec3f988e507d607ec142828f102612e44188b1716060d9c4ee8895013610dc4a5848708d20e2c32c85bb062e2f842198025002e0cc419784d31c75006602f8179003209c4141819b126a17e414c85f5041e196c1d9883103f602662198b4d028a039c31b80b11682037423c8e34803312e40cd82990bf205e449a801907e20fac0f640198532017c0cd8179126a0f8416182c105da17d414c8dcd04fa083c32d8099057e22b43d688e5124206a4039817100320aa40ef81db01c209142198137174220c40be88d7150a1d9c2ec40198532083c32d8dcd01322394490817100d607ec13e8d6f01ee03841228433174204b447b88310466235c0d8801f0032158c58086370856037c24180930e860e2c64340e1841e196c6e6809911ca24840b88d6f012a1c9407080af02662b143608b7b0cb1) (ReplayFast.packedGroup 6 0x205419b861d01b60eb4708801b0031040e331896a8037006c54040f58892343a079c3af1b6d037e1e78e790799037649984690a6e328a06dc00300962024650801881af041414e80af0d7a1afc36489170df21264167405f818a017a060c0cb018902de54b8018813f163c72f405f88f20d5a00cc0190096027c32d86650cc6017c3eb87f9102a202c05b881080bf012c04f805f0ba6099c689831907fe0eb465180bd8c8e193451e8e931d2d02ee2b08d7c816f0a3c05b409f809625c402fc01900061fa4413828f0096202404f865b00bd027e00c80030fd2209c147804b0c76230c04f8663131e22fc05bc43d0075027e00188c3009620244898e0480bf000c02f80f2813738bc5bb40999d26090a049c39307ea1d84647405f80062974445826d1226271c45d805f1171020671486110c7615f400b8d09180901466b48e1c8077159c01d8cf08073101c39a4019800600e402886110cb60062028c03900a2205419b8003101209840528f0e80ff19942048999131608ca02fccf1194a2b72028c03904ce017c028406f8bee231a02fcd13014a36241ff8e9680a70e4c1028cf109e6329a028c0390006230c7028003057e099c2ad852d02a235dc63a823702ce307a024c39309e6172201cc8130006030446040198c6a116c1a68808802f1844705400f8cca33ea001c19b001e000c00b825504b2205c476895b19aa37bc0a58645106a0a3c3fb40178bea066c001800f0032213414388ef126a04cc14287f7002e23b4040804914e635ac01c88168033000c0cd8a7b0006066c00c87f700a223441f5800f051e20d414989cd11de005c6e48ca111d2014c40b40518336000c00780190fee0a4c477828f106a2734082801713da23a4028867111da0fc43f28a97102d01460288ebc803317d40cd8003002e23b400c89350102382440b88d1009223a401ccb9300722262024c66f1a6218d473486328033000c0cd800f11de0a4447d88348007003c0cd801904a6095412c8003050a0a4c25c809b13260ae406e400384a6012425c828300060d12024c2b900fe04c2023c5f3108501064f584c6803317d4023805f0336010449a800f0032196c31985590c6a377c024801709722b0414182851b9226542bd82970fae1fc43f68b231662082c2808417059a168c328405f808200640cd8935001e196c31a844b1c12032c319842b1bbe012400b804709720a0c67f8e7702220fac02a820b059a1bf43a2848308d2043c3284055982e2d4c2b9882e808f01040cd893500aa0066024819b008224d40078017102600643f9828f1062011c02f88e507d6014e10585748033066c020800f0c4a24d402483b3003212e414180991061006602080b7033601bc466811100a6012440989350032239400b820b059a1bf43a283b3012636dc04f842b090611a43df85530d19027e5fe854d0f7d024e1cd8ee280ab196c0bd4049808206f4024865b033624d431986351bbe0ecc1368def1bc2244c4e38bb1130e1182024c041037a196c2fd82c0808f19744cf4041801e0ecc02088eb176e256c66a84b9004606a40544041801e0ecc1498291050e12e400a81a9103a1f6200ac2870baa12e2007c01703360054007825504b2205c476818f1aa223a444c80410c4a2a5c04088350fee174c10288e309e6011c46d8563171a23445398c8a808f02043fb889917862584468404183360054023400f8bea00540cd804111a20124474800f102e2cec44c88ed0073098454f8a8a801f066c00a804111a2012447488ed02ea003c04087f6801f0fac088801705921bf43a283910df21afc37b89050d921bd40cd8015110622d404e84370d96036c4a580b5178e0bd477f83b7082a003c01c86a10d461aac382871900aa0be42af81950b3a1512040c26d1b69010600a819b11da11f40208c8a80a318d451f857b088a2992024c19b002a23b402488170336005421688d107d6044400b82bf04c2014433782c9042a1be444c86bf10910146130819b002a10b44688111002e2f1468a889911b600dc4bf82090fee20d44ad887d1b7901260cd801511da099c74e80478bf223ba01dc9190c4d005600a803b1af60954129809f12da202c023881100922d8c40183930bf21cac04d88551aad012600a803b04aa011c12985f90136196c6c740479af6094c33186ea808317e4539403b802a066c0238049013e174c020826116c600ec2fc80510cb635ac3548b3b112d014604f8041002a066c02380490ba609845b1803b086e005c082809d10ce17e448a8a69126a014444988030416013c515846909b61942024c6630a32083c44081ab0b6234841ec82490cad011e04f809d020a005c0238a630d7e318a023c01504c2011c020819b013e012401d8405153e182c2fd8d4e8093010400a8261033617e45398cdb13dd011e02080150cc62f14433891f057e027c0658121033602740828017131a245429283db07ae2fd463086bd0d7e1b2437c82c503e627bc21b85f901b629a4024893519ca37fc32884a70ba2001c023809280a310dc082801700a20274082801710221b4c4bf86bf11aa1be424d8513058a26ec0fe882e80a33d3c77f403b911a202c01d88ca809f258c1644041802a1994027805103da11dc0204051802a027c20185e70bf229a2027c015009e066c332840d0c16179c04f85f914d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x97404488df008a0ff44488241012a029c3b489a10f0e203a022c045014e1da401c83ad04ba022446f823f025e17bc2f888e10c2a184c7158457076901165f7803990ba153404488df1bea00e402f88c90a9e113c32f8611189e005c318857705f238aa01cc85d0a9a022446f885d00be23240518095014e154c3b487ef0f9a04140b1825f0282059c02280391be901163e68259112201141fc8e5a82c7217404488df01461f3412c85530fde029c3b488e3101e058c6fa849f04761be44a482490be217fc29888e0849313a44d38ae480830ebc1e080408477127c04488df04b2041458f8ecb108a20b451d894f0346154409a824904f9058e7798df48147017c46480a304762382051c0890be2237a02fc08911be15b404488df00be217423e81630146000445e87cd04b204446fa808911be3bcc1228ef3014e154c3b487ef093e0cbc416858b1a520f241e3838f0c6d0cbe407828f03fa34cc54c88dd1d622b92051c85d00be11f400088bd04be028c05389a10ed1028e04488df198a37d202fc85d11c6028c2a786d511c6022446f87cd0006044445e80df0fde0d3c54b832f105a2b0402f88dd040a2acc2ad8cc511e1017e47186d50f9a0d3c1978003117a037c54b8ac104be044404488df07ee096422c85830ae6017c71544598daa238c3188d090856115c24c8e2b18c211642348299009d0d3e00188bd0222022446f83f7101e18cc31a8ddd069e111c14c8e2b0fca15cc46e454f811215b446f40a38112237c2b6885d0a9e22f42af880f0aea037c3f7808911be197446e850b0f9a2acc051882c8aeb022446f80df0fde042c3e683f70be2238432e861111ba34cc1478285048a20b44228e9303461efa2afc08911be157c2b6c5f111c1157e12f885d0a9e22f406f87ef02162a5c32e8611105a23741478d630ab6362412181870bde0504174455b84be022446f80951d261f340b3825907ee28aa044c55b117a153c044855b04c208fc1208023181609843058609048208fc3f78c770ff6302461b89f3022a101450f85388113156c45e86730111156e130823f0482008c2fe8769181230dc09788d3075a25bc2f7864911c605cc42e86730bee23822a9c0a50a9b153445e40a382aa05143b4405b80b6028a1dac3ad1bee17cc1da88d28aa3188430f8e2a8a9f21742a6c0030f9915166bd80188a6f27ac61740418bda0104173453187ee0fe44648d071121148e1818cb68a3b126c521451987be218209dc52f1e0504e609c813b11fd1396335862a89b310f41ea44d582b6090a028c32100a2184c45044d38c22276a003c007029230b224cc3bf1b11116630c8d530ca500be182802e885b17cc415441d8bda1294045440f85c60b9c1e543618ada071c1b084ac87bf0f7c130885f081e149442d896f1b4d0206292808112d5104629389c4881f0f7c48a440189f62ada1f7c3d90bdd0fb64ad820919a90f7e6ae83e110ae0f7c6f943e18bf235721efc26110be149449943d98c3e295a1eac567052a189a1d0c7070e4d024e0888092873f307c3f4439d8be21f4a1c8cc371b190bd62558173057e094c09089a105e90d5e2f8817285f30be43028ce2869b0f941f6838f0f8d0d162238e90866317ec3e3432f8c2e07ea180c10b051e0b3a17cc4751cc50bd66c6824085e305cc46282ed80061f52165c15b02920b9c72a42c58816292a161cbd31bb50b0631c82c10c69093e215824e858318545a042bd89ae370a14bc85b041f17cc430420980461dac0a4812f04120efc1078457088e32ec5a4420980461dac0a4820f10b617cc4308ec50ffa008c3b58145047a0524097881b0412304442d85630a021eec15e8859075a25bc1ff83cb0c1e0bac428803707260fd4693424f85d609361ff8ce0841f08cc42d420990b602943ee8095041e216412682330f76041c3fe86250412357443081210a0a0fdc51940ad806e02b2126c3bf049a17dc61a8862849b32ec4ba420f90b6083c119c5f710c5085630f864a841f217c33a844f041318e431a8615184507b622783ca83c308044cb41c192221a7c5868b5f02be294a0d5c51d1409066e6f18244832b05cc41886731035063e30b8bf68267184431b40df814a090406f80a50266066c0c74133826606541308df88267037c3088637035604cc0dcc549127104ce30881331b6d06ae06f86110c6e02941d687e0826724a40528349075e04cc50b40f3925202941cd8ba701e632ca0cac0df014a3b040ca819b893e0eb41e88e551ce617ba0cacec1031f037c05283ad195e0f420c6c1fd073905a62e6886310360a2c41b40df875a1164224845b014a032c0b480df031a18642f784a505d237e463a80271995063672485f71cf5037e0b484590892029472a827907fe037a0b4c0cb02d239542f88e48830f097c6e3416988b63b020b1c8c907ee1f32099c1331bc5052e2f8886282673a345924131942a05240ad82e48243043c3fe825b0f75043e12c82570f69036e30d842881af097412840b78fce090a00dc5f11185006605b80190036012c00188090cb618446ef86330c6a15ec2238b1880ff099c4b7401b816e205419b80db00960ffc00d84b9016e205400c8103102201fc405810f0fae10f41ff82870f3e1ffc402826102ae090c54f8d1b012a200c18c83f51946035c161410f81b6375c00c401b816e) (ReplayFast.packedGroup 6 0x14cc29688a911461d562b087548fdf22b4332867f116a05cc429426f8ce609ba3f5c78310a51f363e188530f93000c44d47c587ee04445ef47a391361e0e00187c28e5b0df41c084cc8c8f236c31285ac8ba3137c2e885470b990f0e77e8cc10a4a115c22383c3141229922d6c5f711dd063e0c78071011a03aa0cfc19f00e1155e0538ef48aab148449943a189ee28ca121c25d04850e6629389a686b70d6c17b83a1073101be0b781348003000403785f1119915160d683528777126424d872c80df01bc45c85f9000101ee1ed8af680df000403783ff00f50dd645583ba84e70f1c121407b84e617f4468817310b209ac2d6807b06321f12139c2730597144c3c74273875a01ec18c8ca308f2263432385ef1cde127c2aa83ce80f70eb454f852b06060f3c11e897d0aa9000600088cd00f621640b98a7312e209ca160c1750a8909ce03d87cd10b101ee4678001119a01ec0ebc26b0ce625bc5eb407b80022334467867303ae18d431c86150c2638cc1ba807b0562063c3d141d7919e11742258e330002233433986130c66152471d898c816b12646974001800217d445c400180022164549800110b22fbc2aa823d186e20b2000c7831016095c000888d0f92207c00180371172075c04a80a5166202d4517877d1039000616588410f061f34139877f0dfe000440582570f92075c4678829014a15543f585570582115c62d84471cee1b5a2abc285163e25045f542cb8f9a233c0008829057e17f430b81d70aaa2c0c32582b9088e3caa0ebc00103ae20a2139c7c9000622e4467878304e60004414880b04ae17fc2f983e5118e2fec793858b060630bc2aa42739016142c2ab40018f06202c12b88cf0be6231c16588d100021f2445c883910820a0c14f8bf90dea1be4374869f129219042cb827318b62074533888c8aaf1fbc4654273853e184c2bb849d0aae064413948398596234400088b90f060afc3e485f3118e202c12b85fd119e185c75b845b18b620e42bb849d0df218cc4a4868502c6223440ec50f14450b2e3e688cf0c2217cc463878310161f24422886909f20b2c40e881f14ce0eb442e42cb919e1844465857d002e316c165893c90d31f3446786110be6231c433c49b127121764008c5a90ab15f42dd484581be1f3241cc7eb16623b2a41bc5110ca120b62f988c6903b1fac598880f851e2aba3c1c25f13421e0a3fdc49f1c411e0e3fd88590f92000c45c8555030e1e0a3fdcd9d1525022e62d808a8fdf202c27c8875060616ca346c16b0d1903b60c780ec81fb0a7407e82c88f9b22e400187c88e2f0c64651426f84de336a043c3ff017a1c5c68e8086817b05d42fe825304de217c3e78173003223a2043c31919460eb41ff85fd04da021c4b7885f02e602f4474408784d20ffc528808714bd1f161ff8b908f4b0b640f18a0087c3000c1f0464b8346017432547a3924a03aa3c5c61712711e1e24d851309891da620583ce8c0319f430085d08ec30ff41f1424d8ef2003e1a3835106a6003c3c0824d0ed209e40f687870ec21cba3b4c5fd02e61d6400787690f010936007878105ce0ba412c817319ca1d62007c5f102e61d643b8800310de18941a382e306a2098406f800f08ca0932021c3fd00851e1e3ac87698c222f823b0c7610f0e000c437877f0d3a1da23c3c00310de1dfc37f82e705d20d1c1a8835303962c7c26e86dc8ed31e8c04a8c1f1c261d7a3b0c5f10f011cbe2ff84e905c60d4417485f10be61e043ad84c509822fb4285820c83db1de417182e707ca0fc443481ed10dd16d62da82b50cad132e2658b7e808b132c02244a18996128201ccb3d0071147628e8038826304c401c41ab835600e2396cc9700711cae2658b4681c3038401c453b8a7600e2393cb3500711c962658bb08e332a6c01c47179a8a00e2382c9b900711bc678580388dcb1b9401c46eb936600e2366c4cb18d90ee61dc80388d97332401c46c19d3e00e235eccdd00711aee4a180388d5336b401c46a79ca600e2351cc8900711a8673880388d23215401c468f970600e2346c8b7007119664358038807f00fc01c44eb899613aa326cde10071187e66380388c1f28dc01c45d38ba600e2302cc670071179e26588388bab2c2c01c45d1970200e22e6c9bf007117065b180388b7729f401c45b7935a00e22d9cc21007116c665e80388b5b346c01c44b7896e00e22d1cc3d0071167662b80388b3321dc01c457596d200e22b6c4cb15c9157e56a80388ab7285401c4553944200e22a8c98b007105b60b6803882df05bc01c4317862e00e22a7c5b30071136e26d80388a9b16b401c44a3894600e20b5c16b007114e626585388a27144c01c45178a2e00e2290c5210071147e28f80388a2b145401c451b8a3600e2298c4cb0b75139e273803889c3138401c44e389c600e226fc4df007114462d88038894f132c253449b893600e218cc4cb06311266288803888b3257401c43b58ae217721a7c157093a3a1a197c25b0bfd0be600184aa85ab187432a891b04fd0926155827c847739b4536422f914e0b52111c2db05b2088c15640f585b20b6c11782ac8187111c02a40618a4a38e200fc34901ea030c00f806083f719744d741638a4e27a2051c56716290226053824680bf10dc3c540458c2e09f40fd8eba8073022446f80390bea22f201cc7cd0072)) (q (ReplayFast.packedGroup 6 0x22d4047c47718c100d60c2803910a6023c23b88b5108200e44298185011e11cc240889f1152139401a83ad19c21c1417587c30e5a221c27b811c8e5b022c34385730c6104761be837b14460fe4405408f830a120444f84e50072124c247808f0e5a273c08e472d80721f32272c03910a606141fd87a2896f06142298880890300d401c8853030a16fc24088b50c22197c23b86550ca207c439589af089e1e8a240c03509e212da01cc035030a19e427288a909021c2c4568039096f0dfc25b89528e1709ac300c4030c1513960c2867909ca184c30046b588a618e2272c1850cf235a44464481830a19e445a86d513c611dc44685470ca106160c2848110a6383438f848110a606140a78a928903061424088ad02e622d416087c289031c143e2848110b200d419f833d0672019c03280630bfe17d42f984f7113621cc53388868903216401a833f067a0ce4033806500c610ac62185f50e82226c4a48457088e17fc2f9883909d213dc439849d10ba221a0c2c48110b2201424084e504ae00d40c285ff0ee6244439644e590a61ad44548481100a06141bf8381096e18fc42288b509ca21d235ac0350902214c42c8805030a0dfc1bd84b712a61ad44228bdd0eda18d43a28dae896f00d43ca86b90e591206402818506fa22b425b88a904c21204429867315121f0c4438a250e161c3c34f87670d6b00d41bf838106f6254c2e188b50ab2278a240c185115a12dc454826107020dec0b9820b116a171c5ad8480896f22b4130866f1a2a207a0c2c03509f213ec27a88ad110e061445444818cb60df41bd8a8919a6221c3e183e5189900e601a84f1115200d419f833d0672019c032806309d213b46978872806b00d445a8611096e221c19f833d0672019c032806306fe00e445684810f06226c1d680df1272157c3ef849b1d2609146c28f450f860f941fd8805020a00dc7188d608c9b082c4d54481806a22d4308885317ba09744fd4039806a22d430884b7110e0cfc19e833900ce01940318ddf09a6196c3268633100a00e444d85fb10e6116413587ea807310ac19f833d0672019c032806306fe0df4227844708b61f0c41c87df090215cc4544035896e221c1bf837d06f600d4456817310a619cc135864d0c162a5401c880507ca13a445484030f8600dc6398cd103e603e416d4599943e046c4ac89f305ad00d62f98034816b0eb42278df6806b0cfc19e833900ce01940318873006a02d40ad814906a102d619f806300ce0ce419e806510e602d440284b7110e2154454850d1526166442940b5896e221c0a886eb0a3a22a42ac80b5115a05cc326867310a502d61bf838106f614246464035867e018c0338339067a0194439849b006a201428b8151098a14741b68577107100d625b833f00c6019c19c833d00ca21cc443837d06f600d442980b5104622a4129826b0a1a22b435a87c2806b12dc19f806300ce0ce419e806510e6221c01a850f0b3222a42d98855004e052412645998b3229da411c4b7110e0dfc1c0837b016a30dc454850d0f9222b46468a770ab2080441185f502ae226c2a0871e8f9319cc22c46b5806e0fe451186b506451c1612c87c28b33082c10288050e0a208a25bc7c9096e145443a44b7896e214c2cc889111360ff431d8317075a24ac3e188a7014e1a8400748a799ae0f3423d844e912312dc3f54599896e214c3d18599116921de29d89388b330ff43088317075a1a8449585991bee3a4c20b802f079d1f2625b8853115a05cc28f88b513861f0c20587c8896f12dc456851f151d180630a883908a63d2225bc601096e18d46ee88771072111c2fa889a896f184c30a8839096e21d2446c6351bba2206222883890ef180430986330aee21d62f988a290d71a1c39bc44f0c69180633c8859057e2f7433c837f07020dec4c1842b067e0cf419c806700ca018c2fa889b0be6299c43945e5823601c44ac854f0bc914ce333860088df0954237452185721cda18ec4ff0639007e224801e81e7116c079409b8692026a01dc29100750f0e2998520810302041e1408b880e022a07ec28501f921a61488930905b199c63740818cde0202343c407105916d633585b48d07113c6dd447d88fa1a0a08fc47d023d048e23e812288cb11f4232446188fa118222fc47d08bd1a1623e8684892f11f434343ab88fa0eaa23dc47d08f5118e23e84628003125c00044918922000224ac4950001124e2498000891f123c000411b82360002239c4730001111622280008887110c000448b891600021fdc3fb00011236246800087530ea400043a5874a00021d1c3a3000111d623a800088ef11dc000444d889a0002229c453000119a6334800088a311440004117822e000222ac45500011a0634080008cf719ec000444f889e000233ac6750001197e32f80008cff19fc000466d8cda0002204c4090001046608c80008ce319c400046658cca000233cc6790001101e203800090bb15dc4f4485987ee1f0a422c37f0702184431f88b4896f162425b484185f2226a41cc00b00121c7a3e2c77d0e8a1f12416c5eb0c2618540454829862e138a405c6b5063d1f163e287c28fdf17f43f7800106fe0e04385870f0d3e1d0431f880b17bd10362068000903f228c2fd896f1135136e26d82508807100c000480b822222d433388528a670e041be837b09d2) (ReplayFast.packedGroup 6 0xb5a02ec05d118a05cc03b88c30c9e18544ca871280ef088c02ec61d15b6017413881b71186193c20b807680bb0174211885704470d5c46241a186ae215a02ec05d055e0aac13f862108f60174155827b0342088c3e6c11b00e1088e12e82228f871c4c460464f9186185c3e144239b36193c21147c582aa21ba211c61d04fe0176211805d018d1f0e46186331bba15ec58e47a3922a09844c684e907ca2afa3c1c6d513291da6239848e8ec30b4c61346b7917e27c431986351bba15cc35b462b85a618aa2a2c54516391c7e4ac82d68e3b09ac33e895905ae0b6c383c2b112b633544928a908dcf318458e46dd8a4a3812362c4770ca9017602e887d10dd1aee222845306791ade2228b1c8d6b13e42fe81751c02126c287888b0a1622fc27485f1118615f475886b38b9a01f46f146af8b2e1752003c49f000d1ab60a482e48d2b108c23d45e58d021792349cd551c8d1a2e1d7844311e51966226844314c9195e4748bd306df004431542c38be623b2076c1fd051e26a200fc8ed0bea231412d88e908b602946ed82c30cea0914088801f0bd6184c30a83d114ca0dbc076401f9a6224dc2c2857d0ae620d446d8a6503fa141400f89a9050621321dac54d076918a61f286290fa20fcc1f48f270f8118a61f283f707ea0fac44a8f27118106161d681848b4313c4559434385ee08e6383834281ab0414765408b881a292a02cc59709bd004602c815100b21854309815b029200441a38b1880230b4c2fe86c5002201640a48b8900b2052411c815702b60b4c06a808b0d8a1854309867310f209ac22c8a1b0c720d1c60e8b390e660804054859f08aa039460782d91a461d8a11cc2d301aa01642f4852b047105960a882f9101100d601a8164827300d409c44c1806a2baa25ec03519e5120601a86b6884f00d44bb4425806a1a2a20fc0350d250f0e01a8694874b00d4359438f806a1aba034c03500d10e1601a86ac868700d41a142a9806a0aa21c0c16b0d750dee33c86b4869b2e743bf42ff823627ca169c2d300b217d45d042d380b205240ad808b10dd08e66f184c081ab184c30a84a918361b1402c84bd0b120024005808b163a03543b585f5151e2e8202cc6c500b205cc549895b10c1016612282390bd21624263836b0116185c312823f0c72016454182d301610166362823f05fe016404582f904be1ff217fc2390b1217a4263823f04a6016426184e905fe022c3628617107e20244458cb1150614743e388bf10ae3c8c51142dd84b21f1a071c8570fd21f1c4138c51184901662fa82390bd21624263836b0d8a022c17f84c309d2009407182e3047e185c31c8c6b02ea29fc30a883f10ae0a7c16e85ff0efe1bfc38e882703aa07cc2ed8059058e0a143f442dd8116222c628834c8473185430982388117185430985e91c5e022c26385890473002c004824d15262d22045c6130c2a38bc1bf808b039705241a3408b8c261854717837f05ba12f409b808b0472002c58c824d0ed6055c59c8b2906f618e40e5844f0702228443c826b078a182a1c0c25b0eaa1dfc34e8b450da50dee30a86130ce619dc4038c1d067f08044d542dd811608e430986151c5e17ac2f484a9098213142c48c1b0b1618b4314813716323c3410083d1047a182459489ab1a81022e11c86130c2a38bc30885eb0bd212a419f84c1098a16242be8c1b0c5a0dfc0a48b19071e0b9439986590816022c27a82dc867f184c30a8e2f0bd20cfc263837f06f61ccc19f85e90c2618547178149098d0dee30986151c5e17a4263837f02920dea1bfc6150c2617ac011800906fb115c1e8437b8c2a17ac309808b0a56149c28a85e91c5e131c274834705bb1b1411c86150c26185c36e8b19183a201c37982dd0b3e055c59481ed1672096c100872f0ee61dec34f86e312a60a9415385c50b8e11ac373433f8c2a184c2c4862d001600241c783fd0e650cf65a483398016002412642398c26185471785e902a2131c2c4800b00120934541876a8457156468542178bf620aa0fbcae903a7178c16d41a588ee20da081c41f070903ae21284270bdd03260a5886080b3127c02e80c900b2002c53f8aa9020603aa02ccaff034a078c0e980590471032621380c8833f17d4430411d8a523202081c08d033d01b63db80031035019e2d081f70b8d0196134866113c60b5c16c822b042e2c3c395865680030e9408d800080c70094662403580c6226c01a85f91161018e1c08887023a018c1fa87c280c7120445683ff006a22c43e18063100a0f0c5654063890222b41ff8381110e00d419f833d0672019c0328063006e0dec27485070a1a183443988a904d6040c036437b8702221c24088ad023a0dfc1be837b1ac20c8c08887ef19da214a28fc51f0c190e0624088ad081632ac40287610e3e228c277838104c23524454471f875a120445683030a562a7c3b480a7047a25f438f4761890222b413085c08eab096c40e411d806a22c408e85f1006a22b433f866500db214c03688b48e0b096c52344e5875a3262199c3a912f10cb628a840702620c0c2ad8333065a05440ad8dc4896f145424d89e8870300d4458838106fa0dec3aa4481806a17c4458411d806a22c42f8811c830b0c5c3b0411d92e222b201ac18509ca00d445680398ce2263201ac03910a6061424088a9113e00d422784b71082))) (q (q (ReplayFast.packedGroup 6 0x20ca327c831103605cc0368827106a1994322c409131918ae2238615075e227230fc447141506564188833032a359a2f2c5e51061183e4188173058220d22f2c6630cfa20d40b9881a8bc7113c1fd88768bb303ac21445a388ea111424a417984ae05e20c5c1670282062a2bcc6730c1515062f98a8311a9136e18c807587f60eb403a44d580060ecc255893489970ae46e644bd93921952237c7cf000622fa212c5e50929108e0088c26883f19dc31543dd8afa18da1c3c0a7068d093e4da824e870309643d9435b883e2c6a127c75f02aa022202dc8ef14e6016c18e881680b719bc4748b510bfa0bc41ad883500b60e4c27f87d5006e0fd41c087150e920c9412786de87031a7436c8d470e42333a1b7c25507ea00dc57e435b95ba04f43b786d9199e1f52176c26302d62ae211bcc370c8a13543ac405b81f217f452a87d505e204143fb84511bd2016c3ac415782ae00442c585410c6e38f41a783c9137a1d6200fc5bf046e19bc476831d102e19d417688c5070e22641f9801e85db08dc2df82ed17a508de11b85730daa18ca00fc01f0fa908de5d2821988963ad2108c52f134d079e0b583810a2e1a340f382190422183c11b431d84be23e411f431b93e62bbc03842d58be223b214ec1511aa908d6227863084470a4c14882870fd2209c3d5883e823f11dc20183e280c71b8c3a784ad06b6172202ec24b0d89005e00b805d023e215c0f18063117e13c404688270f8e17c446180110c6a3774319857701fe2c745598e410fd1047e12e808d053a230c00886351bba18cc2bb8b1d1c8203fc08f82d704460b6208fc08d053a230c00886350c6615dc07f8ddd163a39040f18017117e156403184f100ba209c11a82db023e01ac29889a5053223145418aab0402202211ac29d11860a640f18017117e023400886330ab2018c27881f3046a2aac4624235853a230c04680110c6615dc00b80630996269208bc11700e1018e0f1801b00c60b54229823485e7165c1c04235811a004411a8577163a111431a4235846a023216ec6b30b450b5604682af802218d214ec5f103c5018e046849b03c6005c45f805d104e018c40482010a160abc461856705aa222c28a829d0fd213643c486e30d5e171214ec05d104e005c45f81e300c6202415788c30a16080414e885704ae0a440e3429d811a097414e42d58ace142c10083930b921d9c4a487550f8d0abe157808d0936004431a8ddd08322c72157c08d055e230c169c0111b550abe0f18017117e018c404805d104e02342b3850b0402126c3e383e904b617fc3bd86e30b9217141c98597111614542ea4063811a018c445825f02a2126c28b84c502d6062c195861e80c7054424d8517098a0c6c0318a30853b2fbc61b8c1e83c723040468c0112b5071e0e387c6802f02341b78017122a06a600d88c0802f005c02e882703c6215c04685291012149446085271116289c3bf86ff06de230c0d0c8690f8d005e04685251182068446285f1118606a400b4275921210020d4c44508ee06a20d0c1a103c71c74460808d0c56006a0d0c08d03c608d40d088c2846b004431941e3811a215c2be83571185071e1f48c128353114c37340ff888a114c58e408d811a1f0a05fc4530c61023602e8827011a1c7442b85fd02e6231468f880903fa22ec09e85bf017e222c2fb88c30daa03fc1f2898c81ff20243e386b704aa044434d40bf978a023602e8713118202fc42b826b1c0a230c07f808d1c3621e4011815d025604bc30580a9035239744f983dd07ae045427386bd1bfa0b6a0d4c0ff017e215c38988c104d618240cbca890a71064e0af831109cd023638988c1017e215c13582d700ba03fc16c808d046a078c06b40ff817e215c38980ff118104364f3895116bd03fe135829c817f22ec6e787c70e2605cc46288c10582202445d88bf0a020174413813d035220fc14182050ac61e9c43680bf032e222c66786d112be1d2c0e181c706c212b40c982f304ea11bc086810501fe12f213ac8bb00ba209c45f8713118206a441f8173118a1f1c160880910da1e9c05f81970532337c48a82610a72136a0cbc40d131902fe12a8501027a0a0c10285630222317441e86f50dee1bec18e803300621ba44af874b0dc6070c1b084ad0bb2065c0cc81930d120bdc2cb870319be10941c28299017e09d20d4c173118a230415781a90fd10abe06582b905a90aa616087c683bf077c154429d9d8608fa13dc2831a2d088e046811e839f0a74656408385ba230203ac47707c501760e7805d00ea215c041880904aa1f1a041c173118a35ec460407787261e1203ac253136a1f14549405d839e0174462817310ae178c0e7805d118a05cc42b88c104d626d403a82d705b61f14041405d839e230402e885704d60acc03b405d80ea073c46089671186245402e86dd117d017603a81cf1182259c461805d1226380a02ec05d107e073c4608c850fd20a144c683e5122a202410588c31c0a14ac44587910f8d07ae01b8ac6839f088c00d408383aa073c04181ea844701d431985fd05a61c4a03ac0751186162c45d85f3118209844da886f0446230203ac0750be2230203ace030bfa16342bc8b1d0b02055c48a8a930a56144c257885700ea040c462861b0caa194415d8530844705544ad41f784ba07da02ec05d10ae0aac12e80778bc6) (ReplayFast.packedGroup 6 0x12742bb810b0c661a140b187c1144e143c3b9877d01da1a7c3a2802f072a121c7508d3b0c0a0e342d484268b030f9425583ad16f1138e3fd8d8d198512062c0802e88db08fc1048240872f113c31b43238b3e244434f863f09ea167c1c9839708da120218fc3231a560c7a013c49b0aa6138c44b88550b66009c35646b38b661d8478285b48d171c7445f466f91d205cc1ef464f91b605cc42d45d389460ff4412899a8aa3100c2a84147828e00ba2e8c7c10a1a1f3a005c00b00120b922e1c0030f95122e25182e888c700444ca414d829a00ba051c56712ae028a11dc3f504aa044411d401980321ed211dc20b0475117e3bc800f0ed50d1e13589b5091619fc22f823f02aa0d1c1a88e3f08c9117e4da8463148a117a245c26b15c633b42e184630915170e4da811901ca091c0aa845f868e0d4422f448b8cfe26342458ae2891f0e8c3b4872c864f113c67084770cbe24ac193848e8b6b0044372403f82d600fa13ac49b0ba105860fc816104ea2f522d3c225005d148654b802e85f719fc38542ed8bee1fb213bc5f90fd1098e2fd87e884931024305422d8be21fd2075c1751c1a09dc549409384c60aac30b824904a203ac17d822d093a024a075c61704920bb425080938c2e286404980eb018d147e3c583e885f72f441558a1901262b9c063423985be08e417d44dd846a12ee309861506790e3e1c7848688d711ac31f438f88261212089c10102260e3a1d5c01108aa2f42048c091075508be2f9888e8287050c28f409384c6024c155822e81e7004407944a787ea0fcc3e8448996262d5223ec6170022210a1e7c67910d50c1618280a7079d10b61d683fb0799023e334808e86ff101c345437d8bd61a1c00885a686df0f443f08a5904890a3632f8e28842f22ac12240598ab212ec25a80590b8507a6340871e81871e9416b4093849224940f48ab8805f024c01785d3152502d61fe828c80f319e439b406d8cd616d43e6849480ab0fec670402f81260dbc049802f002210b2017c06d104e0eb43db806d104e17bc40d8093005e01e441a882104b20fe402a84f70bfe1dfc37f869d018602d4079849f0fb22c7c40c8c450bc9030e04983f9012a029474987d9025e04143828a6b0ff102d605a812f048902d6250809310360964017882107f213dc2ff877f0dfe01b44138725094e0d5431b845b0fb22c7c10a881880f3208402a87b701be1f64082809307f2096427b8c55012609641fc84f70bfe1dfc06f87d9016a01e434e80df0fb2041404983f904b2212205ac09304b20fe42ff877f0d3a041466188490ff1015604986a7085900be036882708fa085c26e823d00aa17ac3098615005e0df459c405580da209c26e8055025e24e202ac81b00da209c23e821709ba08f424487f90f6e02d4061860f0a420dfc02a8de3142d015641780550c6e115c59c864f1056149c40083751e4d193e2f9809286ff0044309861502ba00bc1bf45219036024c41a82590a1630442ff877f0dfe1a5c290829f0c2e2062307c44f080e2cda290cc110b7e206c04982590bfa317434286970c6a25a43198ddd0532111c5608b011671030e05a87f90126037c3ec8105018634cc3f2888505321efc6b78ad90a41030e30880c3105d1376036882708fa13741fe860e8bcb185c2f2460f875a37dc22b84471672184c2f2ce93048902d604983e507ee02d226ec06d104e11f43db809309ba0f941fb844f0d0e299c67083ad05fa17bc25286350c6e19d42c944dd903601b441387b708fa1794082821709121fe404983ad07fa183c417856109ba2dac2f7849f0859030e32e8c9d018618ca2b0c16f0946158226ec093075a096427c85ff0efe1bfc58f88190c2e137424f84a1049609f2307cd330fca221414c86170de2137413e849f0941179649487d8842f085c11f45d3988a10b22b0c51b1051147e24f82108913097c4d086b71e8911f6049836f8be220ca162c6690d890a3618b847b1255085e622842d012506562058f2682d3102c28f4093832a20cc0b48093032a20cc4188261047e335455686b70fb204ac149828d1112206a05dc52b1a21024e04985e5032a20cc32780bb00da11f44138217087a037c3ec4217842e20ac04985e5105e02ec40d864f0f6e183c3fc8d030dfa1d140368827022220c436f88210816122210bc1950cdd02ee16288271c7e02ea0ddc2650a2624ca05dc831058a209c04982650bca20bc0ca88330c9e1edc3ec843d020e06ec41083f5072602ec36f8d7d10561cf43a085590d3e1c3c10b85d30a2617343fc82eb0a1a32d210bc0931062199c41a85e5105e0c6439441bb906206544198d110a5606ea049c6d100da024c417883100c2085a162c1950bf220ca049c1951066024c0b4c5f9104d024e418809319da206a049c1950c9e1edc0b980030c1e20d441387f904160b1401b836f1056158428680370416095408882bf1426024c2ac85e90c32186c30e8e2f02d218f426345618f6e183c3fc825510621e8c3b3436f8f6e183c3fc850d0416193c0888195106615841b78a12858b1edc4188003104e065441082c50cde20aa0cac6b30c4a065403686d1904e25c441846b7814e1cea359c8310c4a065464d86b3105617ec1ff88268d6720c431281950d5f2a3434dc0111dce2a4a327c8310c9e31e413288308d1b102464d466f8bee)) (q (ReplayFast.packedGroup 6 0x152c1b68b490b220dfc210871686db0db41b883ca85b717f41368d1d031d02162fe8085031f17dc327408589ea167c2fe81730bd2311c26384c31e121a2c1ec860306321dac6e5815f194611a44a987950d72133a032c3b308c22394473806511d21f3c001885f16223972032c3b308c22394473863b13c219bc5888d5d00ca1fc41dc8bef1936256c3178c09025e27cc158811507ae0b6c2f780850c5a063a032c3b308c2239431d8bd90cdd00be032802e80af015c0174347868e00ba1d5c3ab005d07460e8802e8da31eac01746ad9e5e00ba351c783005d093e127802e83ef07dc017468b9d0a00ba0dbcbbf005d055e0ab802e81c706dc07145578aae00ba08ec11d005d192e325802e83a7074c01746698d4600ba020c041005d1816302802e8c5327d4017446388c600ba04fc09f005d179e5f3802e886710cc01740e781ce00ba2f2ca81005d172e6f4802e8b632c0c01745a9947600ba10ec21d005d16565cd802e8b272b5c017458f937600ba2c6c1b71821162e4fe802e8b0b06dc560436786ce00ba2bdc9dd005d15064de802e8427084c01741a7834e00ba29bc1b70b2914c62bd802e83930724017451f836e164a0d1c1a3005d05760db815c835f06dc0d741b3836e06ca257c91d005d123e2c6802e88e7163c01741d583aa00ba237c585005d10662c5802e828b0514017415582aa00ba110c221005d0f8647e88be85570aac0618ab88637185c13e409381261f3a114c2290635024e04983e0817b2704017409384be106405e809310bd02f600180bd117d106620c80870a8223920f8c1f10a6101ee33086350bce01ea230c5f5117d1066230808708322392230c85f08de11cc04388e508c21844202447382a2097c6618de702ce127c6e540bd9342379c05e4463894a2bfa230c3ad198a388c6f344198be623521f0c3e111cd10162f888e687c3021c1c1436586ca173205ecd83048d021e043885f0bfa19bc16087ce810f021c2fe83e1017a244c46a40bd8bf6021e34580bd1542021a1f0c8e507c21f3a1edc463005d0ee66c986330c26185460e4331809e1f4a157c65f13e2167c462426f860a1d6a133c57d0469089629b802e82b315642c581590b8907ee79b8ddd0c662b9c5808e7a82f7113c1d6848e82b30804017407b8c6a377423040658b1e19dc11281d11b71013e06f87d100ca013c03d82650f92362c3e5407b8f76037c3e88065009e245428987cb131a03b436a87d50bf61f1c1dc84d280cb196c33987d500c303b43dd404f809e037c3e880650f7609944b780610f8d019602780df0fa203b43ea86d5122a26341ed86510b9607ea027c0df0fa2098402787cb01be1f443048011055e0b4c6ee86331d1e12bc20c404f81be1f443058609009e12a42028538809f037c3e8805d04ce3a740ac87d50c22196c2d8807b0576013c328872b0a6218c41a5835500fe3d04230404f82b21f5403d829901be1f4432d817b08d2017413387d51af6196c2d880650f76334c1f28611152e1ab42d48ac10f66042c027407b81be1f441338e9d02b21f5432d807b19a505ee308817a80cb0acc032415981be1f4413380ed0f7615e413787cb07fe0cc206fc0df02b10e561008b8e872318ec05a40df81be277a1a2c5631629037e06f87bb04ba0e445f740df8cd203b43ea861100ba17f423987b5072a1f3c606820b01be0d141428cbf154e2a643e087c707ca17cc1d687cb1c4636346e0434581be11cc3da8669072a1f3c2fe8c0d01da1f5430887b905721efc28f802f06ce2c0c0ac802f0bca0d140e48bfc8a3f01741ca87cf041617f414785f3154e2a643e587c70a3e18a424f8d8c81bf03b43ea87b301be05621cac0ed0faa19741ca87b30da200bc2c289668da3017407687d50cba07f418086f91292289c3e085fd0bea17cc3e387cb0afa1d841a2849d02c50e5630883948d5b097c7a58f448cd30afc090847381da1f5430885f50be61f1c35687ca80bb0bd402e866913be1f4217ac65f0cf21f5417a87ba85df11cc177405d88061b443dd867101da1b543ea805d19a51b9613084588dbb100c4c646d188061b42334c2af05a619a2368c671193501860308b7082b317d43e3405793ee0d44298807100ae05620fdc5af0a4a1f2c5be81fb068a0cc2334c4450cd1036e23b806c818b0ec406280da8cd3114c74745a9885618d20d2c669034916062ac8567188e131a271ca270eee39aa255c15b0a2a28b21cacc9d0cba35a479940ed8b020d5c3e982f50c76138c3e585a9072a03b21cec5730b060cf217ac173073a0bd40b9801113bd0bd6255844f07121f2c31f87cf02e60afc36885590aee162c2c4802f067a08141d7837f0f821424353858102e6167c2e2876712920bd42ff46d1872e12aa31fc675184d160631f85810f9e05cc2fe84ab0da21b7433a876113bd1b761f283f319c21f0418189de8da30f9422b844f068a2ca41f983ad0f820c140f683ad12f51b1e4da802e8d8b1b1c017434f869e00ba2c0c173073a16fc25583890f9616a4008844f0b011ade5e8802e8d5b33141d68e231b1918fe1ce81728b5305cc1ce81730bfa18ec15f868509560abc169834489c70e243ea43958956054427140ed8faa05cc2fe82bf021e03b400882af07ba1a12076c7b500221f540b985fd09560afc3cd87bd0856116c1a287b30a7a) (q (ReplayFast.packedGroup 6 0x143f481f704a624ec3bf86d90f661ac43f1860f0d2a0612110c7db0b0a088414c829f0b6e1fda10fc07b0b3501be0e880050fd21f743f8806f043e1f6c0f387f50c2e09440fb824504be098c0ae82e70d4d098e03d87f302b60232128c7dd03a21fc4037821f0fb6079c3fa84a304a20914096828084a31fd412887dc843f0a0c10f824e84a3128c00287e91272004426b83890fd901be0e8806f049f097c3eb406f8fba1fc40e880050fd209442ab806f049d07260e48bfc80df155c11e81f70916068c03742518fba01ec3f981d10fb6087c14387f5011a00143f4849b00221064056868b0d6e0f24127c5410ebd08963218469000a06143f4421f841601ec3f9850b04a624ec3bf86d90dfe00143f4879d14b62f543d98c5d09821b3c56f80370fc60cb404641d1800a1fa40e8824e83cf01ec2c341d183a21f5c3ee81e70b0a088414c821f04a108860fe807b0fe6095c61d893a843f1f7400287e902de09040fbc0a7001e36320f3c07b0fe600143f48241047e1ecc053800f091604b42f882810fe9074603d87f303ce0232075c61701d5065e24d80111526055645585ee81d7197441b8c9d0c66377420b85de817705240ad875e811b17cc3f64005800a01ee02d808d04c203ac0aa8609032e02ec3fa80eb04c2182403d87f70bfa05cc34d87dc80f702ec3fa826119a6100c13080eb00f625bc3f4407b80b602ec3fa81550c7603ac1d9821f00f61f720aac26101d611643f6826304c225bc075c0bb0fea17f4339865b03a102ee2fb87ed01d609840aa85fd0176199433f81d18fee05cc3ee40bb80b61fc404687d709ea17dc3f680850ace080413087b303a21fdc33387dd10d2000c37d87e90dc6284c05d87e283a317dc3f6805b0fe202142b3808d0fae0804130837708d22a7c18c85f919461fa20aac96f04ed03ae28982610bf224cc3f4408d8bfa03ac3ee81730fee0b043d9402f809e00bc237863307b60adc04684d50c2617a4362805b02aa07dc5eb415582ea218409086bb1e7205541f88c290fb900be237863307b60adc04684d50c261854362802f0ffa0cf411081d0805f00bc11242b788de18cc309861507b61b1402d845700a2099e2f98e7a844b2c641348594828f051c112421d82b62fc200fc01f043a231413382b711dd099e02d88ed02ae2ac2125c25d046d007e02d88ed003e046a09cc0970271007e13388db00b623b412583f7063a205c12d85bf003e17d432b857d0fee231414781fd153213e428784b71131099e02d82c28497016c476811b0496016c47686750daa099c55842b780b60b52156c451014a10b2139c2911d59092e462821d80b629ea08dc5f111dd016e130805a81eb09cc2624081855a046c07a405b8b7e016c1ef867d0439016e04085fd057e092c32785f7010217f40b982f11a92226415f824b0c9e016c4b7424b810217f4292893305e102061258663002e0cc42df83df0102092c2fc858e8497198c4b842278006013a040c5bf06620f7c331804f0006005c15b86630c760204308896f075a0ffc315889d0496115c1138db68b1f1f4c00188c28a73092c32a43478f82000c44543318cc609ac10ec96f0e39063e049881082ab13a4282858f10b502b66238419098d0216042834702aa3cfc00b4085866209ac0aa8a89010a0d1c0aa85fb002d02161a38155066209ac2d3834702aa005c76a888f010a3354198826b0d8e368c21b83eb012a2354083818f0dbe1d2434e873d0d3e182410e80ad0d21087629c8b5f053208720c7c33104d61b1c1a38155002e335430485c30c06236c35185f9031d170e0428cd5068e055400b8331057e09ac36386090b96170a301c82d0661172e2158435057a063a03dc6d500f5170e198826b02aa2a242e1882d1131170e198826b14c2335404a834702aa005c0428331006e31c4416833104d605541a388e90b4f287c2d3870705ad0cc661f85c3068e055400b80030661170e1a38155052717e400b421f80061eca0aac261068e17f410f82f1187e0d1c36382931526055443742938ce61b1c54981551af1087e1a386670cb6198c1f08521187e087c1a380850006230c4048d710fd210f4149823b0bee357c445421f843e1f1a2c8c8510ce6225a22fc3df0cfa0f820cdc19b117505de6238177101906e630c81b887b308cc1e8434784c20d1c363845f014e05541234347868e0ee61358da8868f256c0a283d907720d1c2c843b992b605140aa83b90ed516461ff8df6899f029c3114401875e0efc31443d982aa051417343d38bd6155c32582e687733354053824d028a256a119c5410466091216dc9390c9225ba042c261010908ce0aa82e6810b021433286008337170c42d418f8fa629a437740858dba19ec2fe867f0cde19c411982db02e623bc1dc88c50336029c0428759075a063a1dcc5fd05b60ecc17842db8cfe30fa0c7ce23031d08ce2fe867f0ce231d4623864f046605cc2d642338cfe19c41194287850e35fa165c1451bc5066e2048451014a172c0cd83d2810b17ac04287f7063a34043ea88c5102e034c20486f9150a17dc46d8c4705960b6c1e5834f0cb10b6e680831d102e082c20482550bd617a433f83d906060c2c44c840102be098463a8dcb07923562042c67f0bfa05cc42b8085031e0b2e20482ca810b102433f85fd02e617ac16d87fd010a) (ReplayFast.packedGroup 6 0x904011823e8387070c0e6c5f1112d059e0b389008387070c62883ad07ee0f9422784e5115e004471181ec838731441d683f707ca08bc0d3c44d128d067607d842c82f7163c43140ff88ee007a075c05b0b7e1a040ce80e880db19d402d806d088a1d841a483fb02f61392047c67500da111430a8e411e6e0bba036c0eb0cea023c036801f00b61d8422780ff033904760d3821481ff17d400b40eb811e03ac19e85830cea1aec31c40eb80da007c02d8675069615cc26e801705f20a5a06dc85b05f222ea062c4ed09f22032047c675011e15cc36b408f80b6023c69f837b04f1023e047867501d618e2047c5bf0be6306a036c477011e031433a806d0666275a047c0db011e016c2228d3f01d7113c2fa80fe81b7031430880db075225e416240db818a016c30880eb011e19d408e87cd0b46036c22980ff0bea09e208ec21b15e9045e3fe80031011031623b86110cea03141d484bc818b18441628675011e2724035811d0386125408b82b90cea023c0e185bf135e0314611411d823a000c02e411d8c2219d441b811d002d070e2228453169106e61a38850836f07f42c6885e833b05cc4304157814a0012044c3730033256c10680191796202200cc5fd02ae02243fe801904a633544ad81f7181204bc16d408982ae021402d826b0112067440a89e31bbe06e428f419d84d606720abc5fd003e05cc3fe826b02ae20540cec337011330dc10680890e8d055e2fe801f02e60ee43fe407580ea007a0a3c3ad0a450516181837f028d04fe21a86268237377458c4119871a109a07dc451000903ce10085670399016621a8393014500e613285c0803f007c08d8038803f00e418e88170faa096c00f88e90a16016408c867907ee03cc07d8c29000903ee08c824b01f503ce01c8059063a205c3ea801f11d2142c12d81190cf20fdc2ff877b0dc61df43a287110efe1b6407d84a9118a055c0798201000a28e408388f5027e226401b86990726303c0a284310b9214fc11c413f81f60c0c09f8e3d043a395a09fca6701f5046602c8039063a205c3ea801f11d2142c07d85fd10ca1a1400188c502ae113c0798005020a203c533884e80b31f5401c831d102e007c474850b04b603ec008863500b20b4c10c8e3d14ca00144628445020e2fa207dcab10071025e08c8004805f06dc017407b8aae093201cc7d511da01ec01c88db01f60bc404b80fb055a00140828085051e0c7440b825500b623a410088990a1a00dc5c38a86807301ec476803901f70bec432403991da01ec17885ad081200e203dc8ed00f6219417880fb027300140528cd48253329450940fb80f62194088831d102e095417888ed00b623a4042820111061ec414783010df21bec37e86bf150a1b8c3a2808d0c9e025c44c850d072608ec1fa8a130da6333c1c7843b0aba04e204bc52b032a0c0c68881f7047a25f2046c20104aa0c0437d86e30df22a1437b874b12be1b241478003027a14042b18add027e0d8425681e1072a070c0ff82f703ba04a42a187030d120d0c36d8385012e10c407d819c80f723b404680cb03a201ec46d85f703ae23ba03dc26b057e01ec4778b51152a1b54773824680f709ac03d41d1811a23b413581e311b60744135805b11d20214304852b11321abc47781e78ace0a546be41e3811a23b413582bf03ce182c2fb88ef057a17ec1e281e283cf09ac0e8c67300f623ba046c8ed04d6001411b88db011a02946f5408d99aa23b203dc085052a016c474856705f635f444c8a9f0c8d01660088ddc800b01ec3f9800501190106175877b0dc61df43888b6500b10016020825d17de30dc00240818d0202040f44005800a37ec3f441a39e4a090a08ec07507f60c9c18c404180f61fcc020808c81770ebc1e9406f8bd61002020c07b0fe602ec0208419045901060e8809501761f7400287e900f61fcc03781e70fee087c3458c47034607dc26384c3008224ec3d982eb06060f241e384e90ee61dfc3be87e30d3e1a7438883f907de1f6c5cb829f0fe2047432184690fae00dc6a38705064a03e41c58490843f07443ee8005043e1fa20f3c1d101761f7400287e903ce087e24f81f683cf00143f4868b188e07dc02085a91c31074605d85e480af0d9c30e857b0b6209fc02b80c6828b0e4c1f98324817701ec3f987dd034624ec3bf869d028a02ec04a87b3022234e205dc0bb0489072e0ad81ca828b087c3ee806f000a01ec3f980110d0618fc3f884f1040a05143fb859f034624ec3bd86e3158a17120d1c07b07021fca0a2c06f002200143f480eb051a15dc591837f09b503ae32f823480df0744127814501d6128c03780050fd21f740d181e70f161fd20d1c07b0fe60884116414581d6128c037807b0fe60744129893b0efe1a743b9869f000a1fa43ee814504be1f5c3d9816f08c604d40d187db03ce1fd47248541005e327404a86750fee351c14f82250fc503ae03780eb00f61fcc302808c81d700143f487dd03ee01bc03d87f303a2094c49d877f0db21bfc12f87d703fa03ac3fa8273048a1ecc09b86b102221f8c19682ec81d7097c3eb81fd000a1fa40fb807b0fe6094c49d877f0dfe091409b80eb05320942075c0050fd207dc122813701d5094616687b3000a1fa40fb807b0fe624ec3bf86d90d62044430787e281d7097c3eb82211ade01ec3f980eb03fa))))) (q (q (q (ReplayFast.packedGroup 6 0xb1c582847e804b022c15f888b01ee005c24b80e3019a126c056830d004a179207bc08b1182001c00f85970a22138c23040e386b2022c4608a270efe1b6428780f70202038c00b410181162304513877b0dc61df4388850f07e6033424d8007003e12a40af83bb09ce1184188839309c6284c18f81dd0a7e1c0c38085aa81ef022c46080cd03e6082c0fe8461090212641b285e081c7033c066849b01160afc0be813701c6125c2c484c706d618da071c57f0b75033e04588c1019a004400d408b8bfa001c067898f019a15440668007003e033c2fe898f01160c64201811f08ee182c2f58538819f021400380cf19f2005a067c05b117e033c40480e3111603cc3b786ff0341004e16781011a322f5408984270d56066400940e3975e0332067c007003e17f415440cd8e262304003801f1b32196c00b40a981ee033c4c4401d8572007a003c357000e3b7c0b94007800e0334404400782e617f404888c302e602a441f85fd0c760afc00b80070d0a04745fe8ba70b122c7400e86ed049a127c1d88aba803b007411f8c3702b6093200ec2bf118602a441f801702e617f431d80070d0a0074002828f023a2ff4230802704ae017407189410df61a3c37182af02b1047635d844508aa08540d6886f02b6368200ec5e70da21aec222811c800f02a441f88c3002e185c047857d07ba001c126863b004e05cc12b815b0dda091400283e9003a009408585ff09921dfc2ed86ff1d960752054c0ed02e602a4141827102da148440440a982e617f415f8271002e0a7c461863b030a1a14076825902da0b441fb88090df225242ff80910afa059437587fb09ee0794662813b183e02a20c2c01711860bd446181730bfa09c40b68809012205cc12c801713e20a7c0c287990dfe2c7c7138005040a0eaa0c2c01713e20a7c3208b9705e505b612c88c3107e0a7c31d85fd002e009c0c2816d0dea1be434f89491792190451185ff08d2165c04881e507ca0fdc15785150e4d0616461883f0c7617f415f8017050a0a0c00281850b7e1a141d58712830b0afc41f8285050618ec013825911860a7c00b886d0f4e11844f8846f02220fdc2ff87730efe1df434f86ff0e8a2f2432082a71e522f3434b859703e607e41c28731030a121c1c585e11dbe126429385a516ea222a0c2c42b088218dc1ac84ba82db096471382d1041627c2098c33b068215ba081c37f080e0c0c1d18527075a3b3450481a7001502ce1fe851b030a0c5c234848501660e2c57940ef829e2b3205ac8d709a6193a048cedf1dc500f604885dc807303bc0024027816a00f401381031dc5009e05a810303da05d402d84eb0072040c013885f0a02216a081c03d004e13a4098816d00b607a4365810304d635d20eccba1048505b605a803d026203ac013886109d234bc506413189d202d4098816d062e1a843b8849b0baa0c5c18382750b9a13142e785d682db04c4274805b062e09d43508c68826302d401384f50a3204c41328a9e8263009c05a84f50a3200f446088e5083e0da2052c25d0d02166201ec0b509d20294098803d09de235c67780b9028d00f60b68131014a02d4274831707fa174c2ea854f00e20e9c19a803d0ac21dc20ddce3f000905b609880b5014a13a4472850111ae0c0c18b82748263029405a802709d2344409882650a3104c627480a51a22009c0ba84f50a02099442d813103b1040e42f850d10a1029605281e9016a03ac0f68027020606ec28c4103816a07b405281e901d6009c28681bb10a103ae44a850d11c9029605a81ed09d2016c3668ba3016a07b402d86cd0936078c274855909023a0c08180eb02da082449c80a50c420a2c25c40a5875e225449c841b0fa2129c01b80a4841313141e3824482db12fc1d7849b029202e410e4103816a07b402d8e83075e12042ac86cd0936225401385bf0a32078c27485ef0206188420d84b9051608243e8803702da129c052825d01e902961e68095014a001421e81070d86189a0b6c42507f6173c6fb849309c205b43e642098c4a12fc10c83d083db379402d88950a0e235a0f4c17509f61a9444941e383c602d401384e903d2143444a88510b222a320f4c51911ca357454641e3816a009c27485bf00b6146436688eb0cee086c04740b5804e13a42fe850f09f2141428581e303d207b42f882091c1e225c05a8677043716cc2be86b30612153404883b48413126c4f481ff04120c0c1d7849b1576086c1d7821d87a2106c2f7421b860616cc2ad82198292133a104c6a911cd07fe0b88c3311cd07b6428855b0412051a0f4c02703d217d442b41e989f2078c285850f09d211840f481ed09f207fc0a48a9283ff126c255835083db126c23382dd0ae22c742fc8c3283d317f420f88970bf2222a0f1c5050a162354287888f09f217d445d81e18ac20eb41fe826e839b112c00240db875e18542f740b58a1e383c036c08f112d010e2248004804f007c0b984f90a16141428782bf09d2010c312806d016a383c01385b310aa04ac6f140b582e613e428586a90d6a000c06f406d803e036c44788d5075a01b41fe81850ac202d4453861f004a0d42021c01f02e6141402185f111b1010e00f817309f213a40ba81e1039a0c5c02141cd803e05cc28781cc83c305cc17c86b483af142c20284f902ea142c2fe89d10d52142c23041d18916) (ReplayFast.packedGroup 6 0x211a0bcc83b180e0a1404781791125031e0b9811f0be6075c40640bd82e60afc116407b808a02cc146811f02e617f415f861700f602f42ab80c3061e031c0fd8243089e01520fdc61701863af459385310679031e1468617023e02cc022807b017a05cc2378bfd088e192c0fb82450be605da05ec617023e05cc06386f9129202f405380ed024e17fc268848b1271031e1478f11058e023c102818e817b05cc12285f3101a02f40a7824c80f70114059828d023e05cc718807b1dde1be435f89490be617fc44783f304f2113c216407b82e602cc718828d0c2e011408f807b0a82192c0768447024e041431b85ff0fca11bc3bf88930d3a09e203dc07b023d0116059828d008a07ec14c811f02e60a7c30b80ed024e0414063809503ee16c414782ab1006393440642ab9c622af2063c1fb05320a7c30b827d1ade047c122812d1bc6285c063429f853e0aa6023817284f305cc0d680ec83f70a7c08f8173008e055c1278bfd075a0dba022c28d053e0a640b9825f0e32011402340b3823e02cc0ebc25f03ad078612781571585075e4d081f71b8e093205ec141048902ce14681730be603b408f880d03ae1dfc3be86ff0d3a1d140f080b307fa0eb418281fb08fa02f20fdc29f163e09e4127840e817b047c1d6880d01da05cc1fb811103f6210c154869703e607f45f185ef017a0ba2154c843023e0a6413e84a1127102ce0b983f7022207ec46a80b3023d07ee0b985fd057e16fc3f2824305320a7c23e81fb108507860eb877b0dc6203408f82a902e5075e406811f02e607843b381d70553101c047844f0d0e0e5c58488d50ab2082c2e2859f10ed075e40680ed02e6075c08f41e1901a03b40b9811f0eae0aa40ebc3f70bfe03140f081d6855320340b9811f080e023c2278687072e2c2446a8559041621dc2cf8377099a11a41888d2c852b055c14a429d8b6207da0d6c09502ae04140d6429b82ae10b214bc14112450a5607d8ac2851b3b040b9422d824e0182003c003000d087610e822c85170c6403a42879cfe08da10fc21f00e109fe2f8827e85031f2c12c885a84ff1e84431426783ca078c73d4241843608da0dfc5e903ca078c00584de807b19dc01e81db042a086c116403d807a19dc208805b012200f40478677164e0e4201ec67704fe2c9c13f80e10b7e00f42f98170807b19dc13f80e1007a18cc31c861308ae099a070c67700a100f60478011037e15f424c80e10a9a00f2011c241047e008c605427f80b619dc2da809084f70ebc55d42798006001c38d82d102ae0a0c2a0419f84c6067a107c85b04c6083a13bc0e303e109d60ee801d045909ce1d6836d09c9098e13183ed023909c607f81f084df03fc00f426392b62e2c5c241f1803e07c411b42519a021802065c0cb08c9031e06580c6800b115400240a181420012072c0e50009045608a8004849f116c002424b88ba0012121c63b0d0908f631d847a847318ec2de401f8ca2007a11bc655003d08b6329801e844b19b400f42238cca007a110c5b9003d087e15a801e843b0aec00f421b8566007a10cc5af003d0856288801e841319ac00f41ff8cba007a0fcc661003d07b632d801e83d3199c00f41e58c36007a0f1c619003d077630e801e83b7184400f416184aa05820eac3f704f5073e082880e838f14041a241c38a020e520dfc05b0d6506b61fc870480bf0fac02f41ab84b61ac20d2c05b0641068612e82aa8333126c255418b84be062a0c3c5290539014602d805081ef184c07b4083888a020a0c2c4a903fd05b602d8e8282cb029c0c3415380b6107a0a6c09313a104ee0038d5a8267016c69f412787f2070a08fc2f9000d021e02d8086823b001c42b411384a611b2080c3870fc103de2bb8eda81d7171c2e283930ace225a073c89500b6224a071c475003d033e2f683c1098d03363e8805b0f9d030e22b86ac8137197c00f408b84ba030c06b40838cf2327a020c86100061f42013c02709d2010404183ad0116186c2f7408b97421a4a041c5e90936127c74981470d99010647280eb09ea2292012c34b0135006e113800680270814163829b06022bc40e784270aba004a003c025019a001c00f80cf0082022c460801b002e20fc06780cd0952001c00f86110cba020c142835d000a311c2f280e7183d020e041880901162304230820b004a13e412b81c701ed033e04588c1004a020c40484f904ae03dc0fe81c7019a001c00f828304460a3c41f88c3132600143df84cb07361bb42a24083810621bc066825f186d020e066815314d5015e23c801e80831b4415c8056804b033424d80250956154c0b7886e804b001c00f8041004a020c461865f002d020e020888b004a022c4608007003e033c0d28461010620243e380410116230428480e30efe1bfc066822314b60de407886d9041600dc6298bff024e076c01a40e38116038c46040f781162304003801f002e197c00d40e394461f1a041c0cd04be00fa020c08b0105009604588c111160fcc06680251012145c0718461072614242ff877b0aea08140a6866900821472071c0cd004a202424d80070356007a012c88b0116230406680f701c60094360801a804b222c07b808b1182289c3bd86e30efa1d143bf86d90dfe143c1f980cf000e007c15f84610726082c5098559002e125c0128569020205f409981bf0856)) (q (ReplayFast.packedGroup 6 0x1f441118403120d00ce2f88096806300c43da8117024a00c41b980190063007c2f9809b041e02cc07c810500ba059400f83b300660a3c018864511d605040ed82350b7e018c137854704e1018e0ed85e28067021408f88ea8063088c07485630a0207f409e883d059e00cc01b803100c61bea0b8c1dd003a155c2d8800e82cb094c39182230491053e0f281e30671050604788e480bb083c08e805d003d02be2f880f880bb000c02e80ae825f00742d8412b84420872092c815023f076c0bc409b803e17cc04b809b0166163c47581158446191207dc0fb053503e602e87d281cb055c0b283d8818f028412640c38bea0472059c5f7003d02c62f9801e8137076c04d8005800a18d2057c3b30bee05ea04bc26310c1022e13282bf04a101562a485470ba900d62068c9a804703fc12040218c2a339a00fc01f0166203200fc7cb0042216c05788d9006a19e412e803d003e235c04788d5152604dc0d08175067e223c4358023000a025c058403d83a60bfc02a4035803e235c010885b011600f446a80c7101a2c245f7825d152602540ab8da30d8e04dc09587cb07d20494100825b0bfe1dcc3bf877b0d3e1a7436c86e316ae05f40618ab91812210c10d82a5054e00d2063c02110b638346d180ef0eb5030e46a8201003e235c584802110b602bc46c80c3018b07e403840c38f52167c05ac3230b8d022e045803d8166007c46b80af11b2008442d803d018a203433b8bef143e1f2c04a80f907ee2ad2059c02110b609a40a0823e8117007c46b808b07ee1f2a045c0b3003e235c3e5808b047e05044068b09065d022e00f88d70042216c1298269011617fa059c77f0d3a02cc3e5802110b608fc0a0880d003e235c1fb810704b634dc5f740b38042097442d40af803e030a045cb09101901c610d808a80ab0b5c16c82130f99007e010885b05f6008442d80550376007c6cf88d880ab007c46c805b11aa021402a880d040215ac010885b04d613643c486e301e6223c6cf840b02d213d42e2859f03d2182a02ac14112b5007e00f802110b609ac02a802280df0e4c244401f8042216c339805b11aa09ac04288791c36368c0a0812f101a080403781cd0496039473d82d90c2618cc2ac8547003e1e5c038401f8ce6007c0d8857880e30a645558c9b07ae157a037c02110b6386c43c8141101a19cc0ab86251e6e0a2408a80710562022a02ac0210772216a010c02111ae02d4037826111ae016c46a8173051e0afc3e5819b12de07b411188d90ad610f46be80b3111e0954550880c80430afc0cd80550f9600840a780b500de0eb405780570be223640ed85ef023e031c72581ce818f076c46a817103fe18c2057c02100aa02d43e5810502ee053c037828f015e2b0c2f888d903b6031c2ff8aaf0efe235437f81ff050d031e0ed84d1018e140a057c02100aa02d43e5817700de0254082828f015e1afc37c82cf0592081414c88d50be223640ed81ff046d01560c687cb0042053c09383f7085a01d402a81f706520cac0c5418d816a1f2c08281770042053c037828f101a07f475686f912921d5444783ad07fa0f2c17e826710ee031476089a907ee05e604d873682ef0afc140414f829e113c760414f829e20342f888d90042111c22b8e7b03b60eb42f784a503ee3d120a7c0b5085601bc3e5810b1d961bf43a2825702ea17c41fb88d900423acc24181db1612031423480c783fe031a05ac0b50be2053c406806f057e02d40fe819b0f96063446c802103b6093c1228635026e07fc46a89ab03c2223a05ac2bf033605dc46c824f016905de15f819b031a067446b806f0c4a053c40687cb04aa0afc0cd818d133a02ca0a7c2bf031a330c0a0c14f02821d6a061c5f111ad01be04288d70be20afc0cd817702f22364010802f11aa02140fb806f0186148440640c38f9604140ed80c311ae17bc2528e7b164e026c1fb8d330fca0a1414c85b1108505de0bc88d9004200bc46a81db010a235c15f85410f96066c08280c3048a04dc0bb864d111e183c1fb8d330fca0a1414c884306ce0c6c49f81c882f3236401081db057e06340bc8637049e066a0c6c157033505e646c84730a6239ec15f819b142e05961658244805f07fc017414d83c608da094c3bd1cdd048e14c858f04be05946a6411f875a0ff4182841d081d03b629383030b25031e10a801e817b23ac01d88e48167235c46c805b0076235203dc3fd060901ae281814d11ae13fc44a4047840a04a467840458a12225c27e88d909e2126c27488290a162054278816a80730fec139402182e60afc010825900c100861468173057e02cc022807b045a047c0ab824f02e60afc0108bfd06de09141d780bb026e361c1ce818d0a0617fc3bf86d901da17cc44781ab1019008608f8173004201ac117402182ae093c04785030bfe1dfc37f80bd018e1cdc0108233048a361c0c682c70506011a010c3d1079a008401c40c78bd60dba05ec24f072e18e4438837d0073123401c406b823e055c15f82a9017a01ac03040bd82e61be44a48a270be63d14406406b8222047c0ab824f02e617f415f82d1059a0a0c0f983d90466008401c812300d602f43f0846f061e090c2c540bd8c6e184c257407b808a02cc1468173057e01ec0638e31017a17fc3bf86ff0d3a05e40fd8061021621220fdc173011e03b40828b1f0fca) (ReplayFast.packedGroup 6 0x8561a7801e8427160400f42119892007a01fc03f003d083e372801e8333066400f420d8d36007a0fdce23003d07be10b801e8287050c00f4195832a007a0efc4b7003d076e169801e8023004400f415382a6007a0ecc3dd003d075e1bf801e83a7084400f41d18d26007a0c3c187003d07361ba801e8397282400f41c98ff6007a0b1c163003d071e1cc801e83871f2400f41c18396007a0dfc49b003d06c6302801e8357145400f41a58ab6007a0d0c553003d067e24c801e833b144c00f419b8f0e007a0c9ca83003d0636617801e83171cd400f41819166007a0bfc535003d05f6258801e82f32e8400f407d80fa007a0bbce57003d05d6717801e82e7299c00f4169986e007a0b2cd1d003d057e54f801e82bb108c00f415b9896007a0aac575003d0546400801e829315dc00f4141898a007a09ec15b003d04ee0a4801e8273149c00f4133891e007a097c589003d049625a801e823f0c2400f4117897e007a08ac30b003d0436263801e81e7132400f40ef8966007a075c49f003d03a624e801e81cb14a400f40e38afa007a070c52d003d037e0a8801e81bb0c0c00f40db8a5e007a06cc52b003d031e2a781b28147007c05c81d880c72a4c106801e80270e4c07980a30ede10e421786ff0dc2004c03184b88183007c24d8499042a00940df8938816707940718443075e1762058c01f09323552054c01f0402126c44b80eb006e28942cb81930301027e2f2801e8113007c623809680c7007c0ee81550489008e254801f80c602c401188c1003e0212011c0b1003e008c044807e812317c4048409782ae0912048c0df0fa502260428bef04ba1b1c05c403d84ba2a4c01e8679176501b6036889280ff05cc04b407383ee1daa035caed00af08f41f14039833e047200fc0b1016600e40118173012e0bec02b801f00fe1404100813d0072008c0b980970ac609ac03580890726071c3b1876f0ece1a7c36c870f01221f4c01b8a2502fe057c06b8ab9053227cc25c8073021a0a9c15283148123008c01c81730772025a044c039004605cc04b806b01121644676407f8166008c0b9809700720bec00c8039004605cc04b826b00d615540118173012e022401c801900d601fc02b801f0ac6342c3b183ad07fe2bea03fce0d0e66029c077406b80fe00e605980910112008c0b9809711d601ac33c844f007218e2035c057009608040488089112a16fc035802302e6025c00f8563072617243b7869d17de055c3e884a7006e041c6d84089813e030404480c70182027c01181730152025a063c02300ae007c10085630b3e070c3b18377122211a468283111945030600f85f700fe027a01ac67f00690226011809f02e6025c04480c0813f007c2fb802302e6025c475809f079e031c12e81d101b60e42063c02300ae05cc04b804b003e167c0e1876304ba070204fc023013e05cc5ec809681832a8400c409f8166027a02ac5d500aa20a40f78238813f008c0b980970376027a054c26502d1027e048807f80c6019609d801680af02c400f85f700ae008c0b9851911ca09ac0328d5d12de005a02bc0b3004605cc28c807f01c219dc5ec81a500b6015c3098e80813719fc346408984ca012a043c07103d207e4475407f91d6016c473404d809a0362011c0b100fe008c00f808703d2181a043c071004501fe062802280df02841a940578c6606940e68132803300644094023841e02c4011402984b2013a011c08900ae008c014801f00fe021c0378df90bee08142b1809f023a09b408587d3112e0fd456e83930eda1d1406e8484810f01fc0148175010e0474025826d1a25021e1d9808680ff022402b8023005205d400f806f0ac6081404d809f023a012c0f6807e813f0ecc1a384ff1719026e0148175009607b452e408d844e0472044c0b10052025c044800303ae0472044c7d11ae637bc06340878bf205ea037c0870379015e014801f0be605d4042804a80a3052c04b40298052007c00c85f3102500a60588028806321244284029811200c404b8003023a00a403d805700a2239202bc07b12e100a6044809704aa008c0888031003e14041058057027a158c037828f060220f437b80290e96023416f84ac80df025c2b185010416095409e806f000604740ed824f0c6a07b40f0889480af025c105801f0a020224001811d006209540ed8023010a026c6d985ef0152039431b809f0e4a015c09780c10851039604288a1094a07dc21940a9812e000c08e80e501520f9429d40a9812e02143d68003023a04440ed80e50c6e156404f83af0abe07dc1ec824505d604dc25687530ea21d3437f869d0e8a1d9c16782cd0b8a27e414280a903bd039604288a10d7a0efc119409b849e0392044c04f006101ee0f681ff11c900c60188089102900c65be8023003e02cc43187af10fe0954018807b011a239c02d88eb0a0a0fdc759407b8166021405888ea806302cc5be886304aa008c088817b003e055c04d81fd027a04e4475850507ee17fc4d4877f0aca1bfc36c82450d2e06ac14c8897006204b40ae83ad00f5026e0bd815717660912045c25502221a744c2403183ba09f2011c08b03b600c41128022811702c46fc809b1dc6022c018409b80620894346405d810a1f42018c0b100ba00c40ba8115009501761078031003e17cc02e40638bf6007a02ec11d0006))) (q (q (ReplayFast.packedGroup 6 0xc6415f86730b2235743e9887f0b3e13cc1c983f5000a015c482806500b229a421b8b6d013a017c10083b70e86006417586e301be08ac079405984ba024a022c003001a011414980010632097402b40458006003412e80010632015c00680450c4a09741088001057e117c2fc8058808b09740dd8cd502d217e41cf400d8182000402285f10326018c035800d0fa608dc40a406b801a0974108800110061f0403b806a80c72a4c09e825d02d200445f0400d84ba084400080631526024c0b48137027a054c055800c8133000c1aa8276812705a43c086ef0159023e0fc820911cd01ae000889702a6224a02bcca3075a0ffc499805700d610840be4067831e023c40a403d80222c9c0ed811a805b05b4004c17501e5001600184f30e1a1cfc3b287930006167c23583931a1600b42e380670ad215741038b5f084e28440788cfc800300045a78001007a001433c80b10126020c0ed800918162fba049c3cf000100f60608001018a00f45ec803d0002054c01f825d17de018c0b48d8d1bce01de12d820100df000c278859f020e0fdc2ff87730efe1dec34e86e317e602d201fc0930aae08ca01ec001009e000c000815303c21184278859f07d209745f7806302b605a4050825b04021bcc39787730ef60c8c789403580220eb40b981511141004e53c8146800301bc01a801311d630ac0378001002623ac6158003002623ac03780dd0206101c01f88e7102a167c278803d034608040538781027606342ac85c50ec60ddc4888469099a0c444954013802601da01fc269007d004e001806f080e037400983ad02e610ac00083050466018c04c859f09ea084c0ad83d50402255204cc1030705000620383ad0262075c112807501fe0004005821f029901be05f806e811b07341e8403f81be050c01f85e9013101be0018013011a23ac3e983f7020e01bc40a825b09f2010460a88c281670ff40c5408d8026010403bc5f1183101be12e80db01be08a2020c0dd075a05cc0a383fd060a08cc2f7841b01960e1c1b881c1031900fe06f81d2802702fc00985f50181004e0dd81a88007004c0208003007e0234131403f8082000c13281c28007010402d8013000600fc131808507c202cc037811d02f606e42b383e700ed02ce02085fd00fe088c107406f8082016c009803f07c205ec001811d087e02141ea878d0dfe098c102830104a6057a01fc03f00820674135860d07ca100c02d801307c2021400185fd00b210dc2fc87d3112e027408383930dbe1cfc3a18905076e0bac0cd80df00320804286815480b3230c44581e70f8d00fe05f80408007004c037811d0082098c00180d30bfa00fc00c819d0f1e100c02d83e1010a05ec0dc817f0ba20162037c041033a24543c78261037e256c5f78169027a01bc05940d380820346130815e817f09940af40b385ca14ca020c0130166230405f8197008103060bc8a92817f02cc4758013183102ce00980b3032e030a059c0131d5500fe0b581a1007d02c6008812f017d001633c8011000902b609e824681571ccc19f8778815300440544025825e052419e4013804a004a054c12f029236da051c1e501ad004e051801310f617c443f40138026028e00882268127088410b8093015901e6008807881270884008863705c60f242a0405581ca024a022c127094e1f02009c013004b067467a401380aa004c0df8863004a030405980b1007e028c473881511d6043c44b80450fa6049c3aa81cf0efe1df43bd86d90e221b8c05480fa81470874086402590c623ac01288e7016200fc40a804700c2012e1058897008a049c4d581cf026e025a023c21d102a225c43188eb0fa6009e3aa877f0d3a09e41224025837e067c0d88025046a028c0a08897007e0b9c40a810f034e2c1c4258bf90df225243aa87d28027020405980c1016206fc009813b02de04d40c881330be2218402587d1004e239444a80150e46082c2b38037008e03ec08280d30dee1be44af89170d7e071431380d1015500fe12f803e8267118c06b40b3837e079449740138102030405881bf00e617c43d6886100961f4401388e5112a0054391820b006e02cc00980fb048a041431e40b3837e087404480b3025310f411d4073814e01ca059c0b3021b035c0f18101875a054206bc175067a04cc08640b183be06940d5822f0332087417381a70202152c29b40a38362067c0df813b02de167409a80b103a2153c13d81b2810317c403f4055814623ac12e821100aa086c06b816f0252225c03180c111ce0804022823880ab018c12e82110102239c022820100aa225c11cc7d3018f096c0938037069a1d5202ac1bf03be06ac02a408180c606ec0df819f046a050444b819f04ba08440df87d3024e08dc0408781027605bc2ce81350162031a0a0c115027a050211bc03704b6041c4d18754846b067c11781990f0104a606081df03320b9c0d3810103c614da051c5f104ba05a4051401f8252007a119cc31003d03b6076801e834f1a9c00f4025804a007a098c1a7003d040e081801e8047008c09840cf819e007a0c2c185003d03de07b801e804f009c00f422f99de007a116cdd5003d089e433801e832f065c00f40f581ea007a0d1c1a3003d051e0a3801e828b051400f40ad815a007a0b6c16d003d05660ac801e8443106400f421d988e007a10bc68b003d) (ReplayFast.packedGroup 6 0x10ac0da401781be2b4a00ac0090042005400b8895003e0064011c037001a00740fe828f02222b1a00fc0090379005e006801d002a0a3c01080090222005c4728cf100261bf200bc00d027208bc0fb8146802b000c010800d003a002400b801f004e23ac4728895002a159c029402180120d8c006401f801a002400b88eb002a044400e8027112a007c00c81fd0e4607aa00fc5bf02ae002406f818701ca007c0168043159d00760018009001a001402e800700560034004805d000e0214044803f003a0fd40208894803b0034004805d010a001c290808900321c8c0108895020a007437c86bf1309007600180850012003402e8007007e23ac29080190042225400a801d097205840448129087a1c8c3d68005021203f404583a500d21d243c687390eba249c313802308e1008600080850012003402e8007007e23ac29080890032005410e80ed01ba125c472821512821bf43a2892708d20082004c0010bfa0024006802904fd002600080c3004a00240574025801200941f2812703ae002e0068005075a01d4098800b029e0542012c0030be20034012802f051e041400480330062019c27c8abc8063000c004800500620a2a019c00309e2073a017c003001200ba00ec005003a003400281dd053a027a012c0fb00130244012800d000a0fdc2f88033007201140c7803d01be01540c3804703fe038c6848008808f000c006802507ee00cc01c8045031e17c401e805501660a3c44b84f7197e07cc02381f70fce0a5a023c0df016d00f6002881503fe00f2022c5a1000500e603180028067000c00685f1043a00fc019889709ee288c3bf869d013e08fc0d687e6806700fc012800d0be20fdc085800501da239c019828502e2212a019c003001a13c42ff877f0dfe34cc16481231029009601285f1002e1f4a013c157028d0096001808902ae00341d983f70222005c2f88027112e037401288e709e2075442581ef07a206041184027800613dc511877f0d3a091406f8849102900960ab80dd0272072c1178e49011a2cda00fc001000a003408f814f01be01540c38025067a0494497400d8002003400f8038801b0004131886101860004013826310c200340a54031880e062a017c00500570a2c000821d01ba075c2038145042a01cc64880d6801b000400289910162004400685bf00b2052404c833c804f000401c800300021eec131886107ee003427885ff0efa1dfc34e8027020e00ac3fe8013006100ae001800104c621841fb84f10bfe1dd448b802b09b2012a015c00104c6011443040278002098c00b80c88043000c000800503e217a4051401f8002044a006c00104c621840618001000a0034028800110be00445e980e302ba008461a801f043204ac0bb827501ee04b40d7402580fa03cc08a835102e90036000885f000a00340178862801b000401940058002000c03f8061004e0034023800504b2041414780250b3e13c41028aaf15660b3c1fc892d0dea1bdc37d82a10546244434f86c90dc60b8401584cd12a6171c2e2831306be1574384835b0786104c20a804c804b00040018259000e063c0db84f9135217c41fb812711ce113c0b940058002011c006802700c201fc42f805702421ff400281b710c601bc0618003000201fc278859f00b20564012876703ae25243aa885080b300441cb4057800201fc0618001000a012e43180111e8a0eb40fd8072808f0004001800d004e01fc2fe80610096001c12c81050a4200fc02b8005102a011c10580dd031201bc10a884b03ae101c05d813113c9015e000803f080a01fa025c00100fe030c000807f008b00fc0a5400d8002018403f8045001a015c003801700b2001402f8815052a012a02cc00100c2009c03f8057000e005c2024057800201fc00288630186005e0088157049e091431b81ef022e0f42006c001002e0032022c00100fe02240614027800201fc0618001000616fc030807f004e040c093805704b201142b685ff0efe1bfc34e86d9000a01b4033803704f2027c0fe8183026e035404b40458002009c08185bf01be015412f8f4502ce01ca013c00100c2001402b8059004e017c008804503b1018e27c8eb2808b0004001802700ae0014030805900be011414780e300fe096408883f70856115c223833d01d214f40b1856d0bfe3acc54c877f0efa1e7c3ff880303ea080c37f87451d4e34ec08c848680bf0004001807f00c209641fb881509f23acc007c157048a08b409e800e804f0004030800500ae016403f821d01da00fc44b80271029016600085bf00aa01640e480731e890166000800300fe096408883f71e8a0254039822f0742225a02bc001000a218c00881d9000200440808c34808b004412781d8802f055c7a2400d823a00042fa807e800b0204000c00d000a03e402280570326003400282fb0002005c1f0881500b223aa00bc005002218cc04180a88003001417d800d000219e444b83e1102a005c4754045801a001407c809b00f223ac02b88e7008a0166000800d002e225a006c00505f6003202bc0a5000b001402b81e900e1015e002800d010e00140068071000a00040fc808f0fa6225c00b80458326205200bc00309e2097410880010402031a006c5f10181001612e800d008a0014546820d0fa601644b78a69002d00160018045001a17f412e82110002)) (q (ReplayFast.packedGroup 3 0xd40a38173017210ac075813b038e02f2007c00d003a002400a800f051e005c00c80130046007c04a81f701d604ec01289410df21afc6a38897002207ec49780a9019d009609d80eb00b6239c00881fb125e0614067401f802a008c009800d0012005c00c801d001e0a3c1d98027003e00140f68024803f007c44b40278012016c00288e700f600960088c75122a04ec09e80ef05ce17ba011c00d032a036411781f6802700340048015002e006412a800f003a10f401d80130046039a009c01d0012003400a8017003221a437e82550222004a00bc00d01be09b40b280e1002e03d407581f6801f003c006401f8476) (q (ReplayFast.packedGroup 2 0x6a008c0010006003400e8009001e001c0668205023a0a442b3813f0f121b8c0088049037100460078009001a001c06887d0801f000c00e8009001a003c3e880cd004608143e084f3009e1f4c0bf856714261d9448b84d90c4e055c4ce400f801e0fd4008802312e5004600783f5003a00240068021112a) (ReplayFast.packedGroup 1 0x8009001a000c00387d1000a088c36e400380060004002828b0002075c203800a800300040078013002205ea009c00d001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462517 : (runProg 6 (evenMask 217) (s2462517,get4 s2462517 0) p2462517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h58 h64 h75 h90 h91 h94 h107
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2462517 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3986,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1195,(R u107 Z2254 107),Z3095⟩,⟨⟨Z360,Z4100,Z360,Z360⟩,(R (R Z1498 u89 89) u94 94),Z2457,Z3310⟩,⟨Z768,Z1751,Z2660,Z3620⟩,⟨Z995,(R u37 (R u7 Z1974 7) 37),Z2792,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4005,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1221,(R u101 Z2316 101),(R u121 Z3150 121)⟩,⟨⟨(R u90 Z483 90),Z4119,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1562,(R u121 Z2525 121),Z3351⟩,⟨(R (R Z807 u76 76) u79 79),Z1842,Z2682,Z3675⟩,⟨Z1051,Z2052,Z2813,Z3901⟩⟩,⟨⟨⟨Z186,Z4058,Z186,Z186⟩,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z2354,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z621 u5 5),Z4137,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1608,(R Z2588 u122 122),Z3436⟩,⟨(R u90 Z892 90),(R u37 Z1885 37),(R u37 Z2710 37),Z3760⟩,⟨Z1097,Z2152,Z2869,(R Z3948 u76 76)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4076,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u91 (R u90 Z1424 90) 91),Z2377,Z3294⟩,⟨⟨Z685,Z4160,Z685,Z685⟩,(R u37 (R u1 Z1672 1) 37),(R Z2642 u123 123),Z3534⟩,⟨Z924,(R u37 Z1912 37),Z2764,Z3823⟩,⟨Z1151,(R u107 (R u75 Z2209 75) 107),Z2908,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3990,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1199,Z2261,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u71 Z366 71),Z4104,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1508,Z2464,Z3317⟩,⟨Z772,Z1755,Z2664,Z3651⟩,⟨Z1018,(R u101 (R u71 Z2000 71) 101),Z2796,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4010,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1225,Z2325,Z3186⟩,⟨⟨(R (R Z488 u73 73) u76 76),Z4124,(R (R Z488 u73 73) u76 76),(R (R Z488 u73 73) u76 76)⟩,(R Z1579 u27 27),Z2541,Z3372⟩,⟨(R u1 Z823 1),Z1847,Z2686,Z3696⟩,⟨Z1060,Z2057,Z2824,Z3927⟩⟩,⟨⟨⟨Z247,Z4062,Z247,Z247⟩,(R u91 Z1372 91),Z2362,Z3241⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z4148,(R (R (R Z651 u69 69) u73 73) u79 79),(R (R (R Z651 u69 69) u73 73) u79 79)⟩,(R Z1629 u64 64),(R Z2593 u122 122),Z3452⟩,⟨(R u90 Z899 90),(R u101 Z1891 101),(R u101 Z2732 101),Z3764⟩,⟨Z1109,Z2161,(R Z2885 u64 64),(R Z3953 u76 76)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4083,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u90 Z1431 90),Z2382,Z3298⟩,⟨⟨(R Z701 u94 94),Z4164,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u101 (R u65 Z1704 65) 101),Z2647,Z3589⟩,⟨(R u91 Z948 91),(R u101 Z1934 101),Z2769,Z3829⟩,⟨(R u71 Z1167 71),Z2235,(R u121 Z2939 121),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3995,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1209,Z2276,(R u121 Z3132 121)⟩,⟨⟨(R u71 Z370 71),Z4109,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1515,Z2483,Z3322⟩,⟨Z777,Z1765,Z2674,Z3656⟩,⟨Z1023,Z2025,Z2800,Z3881⟩⟩,⟨⟨⟨Z155,Z4014,Z155,Z155⟩,Z1229,Z2333,(R Z3205 u122 122)⟩,⟨⟨(R Z570 u11 11),Z4128,(R Z570 u11 11),(R Z570 u11 11)⟩,(R u91 Z1584 91),Z2570,Z3385⟩,⟨(R u65 Z849 65),Z1867,Z2690,Z3742⟩,⟨(R Z1072 u69 69),(R u121 (R u107 Z2102 107) 121),Z2837,Z3937⟩⟩,⟨⟨⟨Z267,Z4067,Z267,Z267⟩,(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2368,(R Z3258 u123 123)⟩,⟨⟨Z670,Z4152,Z670,Z670⟩,Z1650,(R (R Z2618 u49 49) u59 59),Z3509⟩,⟨(R u90 Z905 90),(R u101 Z1898 101),(R u101 Z2740 101),Z3782⟩,⟨(R Z1126 u94 94),(R Z2168 u122 122),Z2891,(R Z3957 u76 76)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z4090,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,Z1447,(R Z2408 u43 43),Z3302⟩,⟨(R u7 Z713 7),Z1726,Z2652,Z3610⟩,⟨(R u91 Z961 91),(R u101 Z1939 101),Z2780,Z3854⟩,⟨(R u71 Z1175 71),Z2239,(R u58 (R u57 Z2947 57) 58),Z3976⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4001,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1215,(R u101 Z2307 101),(R u121 Z3142 121)⟩,⟨⟨Z444,Z4113,Z444,Z444⟩,Z1553,Z2487,Z3333⟩,⟨Z800,(R Z1814 u67 67),Z2678,Z3663⟩,⟨Z1032,Z2033,Z2807,Z3886⟩⟩,⟨⟨⟨Z164,Z4052,Z164,Z164⟩,Z1233,Z2343,(R (R Z3210 u94 94) u122 122)⟩,⟨⟨Z602,Z4133,Z602,Z602⟩,(R u91 Z1592 91),Z2577,Z3397⟩,⟨Z865,(R u37 Z1873 37),Z2696,Z3754⟩,⟨Z1087,Z2144,Z2847,(R Z3944 u76 76)⟩⟩,⟨⟨⟨Z287,Z4072,Z287,Z287⟩,Z1413,Z2373,(R Z3263 u123 123)⟩,⟨⟨Z676,Z4156,Z676,Z676⟩,(R Z1655 u94 94),Z2626,Z3515⟩,⟨Z909,Z1905,Z2753,Z3789⟩,⟨(R u7 Z1145 7),(R u107 Z2201 107),Z2902,Z3961⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4096,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1473 u25 25) u61 61),(R u107 Z2420 107),Z3306⟩,⟨Z758,Z1735,Z2656,Z3616⟩,⟨Z989,Z1958,Z2786,Z3861⟩,⟨Z1187,Z2243,(R u58 (R u57 Z2952 57) 58),Z3980⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3987,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1196,(R u107 Z2255 107),Z3096⟩,⟨⟨(R u71 Z362 71),Z4101,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1502,(R Z2458 u64 64),Z3314⟩,⟨Z769,Z1752,Z2661,Z3632⟩,⟨Z996,(R u101 (R u71 Z1988 71) 101),Z2793,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4006,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1222,(R u101 Z2317 101),Z3155⟩,⟨⟨Z484,Z4120,Z484,Z484⟩,Z1563,(R u121 Z2529 121),Z3352⟩,⟨(R (R Z809 u76 76) u79 79),Z1843,Z2683,Z3689⟩,⟨Z1054,Z2054,Z2815,Z3912⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z4059,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,(R (R u90 (R Z1338 u89 89) 90) u122 122),Z2356,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z635,Z4138,Z635,Z635⟩,Z1609,(R Z2589 u122 122),Z3437⟩,⟨Z894,(R u37 (R Z1888 u5 5) 37),(R u37 Z2716 37),Z3761⟩,⟨Z1098,Z2154,(R Z2880 u64 64),(R Z3949 u76 76)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4077,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u91 Z1425 91),Z2378,Z3295⟩,⟨⟨Z689,Z4161,Z689,Z689⟩,(R u101 (R u65 Z1692 65) 101),(R Z2644 u123 123),Z3540⟩,⟨Z930,Z1931,Z2766,Z3826⟩,⟨(R u71 Z1161 71),(R (R u107 Z2217 107) u123 123),Z2909,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3992,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1200,Z2263,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u71 Z367 71),Z4105,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1509,Z2474,Z3318⟩,⟨Z774,Z1758,Z2665,Z3652⟩,⟨Z1020,Z2011,Z2797,Z3878⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4011,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1226,Z2329,Z3187⟩,⟨⟨(R Z567 u11 11),Z4125,(R Z567 u11 11),(R Z567 u11 11)⟩,(R u91 Z1580 91),Z2560,Z3373⟩,⟨(R u65 Z840 65),Z1848,Z2687,Z3708⟩,⟨Z1064,Z2059,Z2832,Z3931⟩⟩,⟨⟨⟨Z259,Z4063,Z259,Z259⟩,(R u91 (R u75 Z1373 75) 91),Z2365,Z3246⟩,⟨⟨Z652,Z4149,Z652,Z652⟩,(R Z1630 u64 64),Z2594,Z3454⟩,⟨(R u90 Z901 90),(R u101 Z1892 101),(R u101 Z2734 101),Z3776⟩,⟨Z1112,(R Z2164 u122 122),Z2886,(R Z3954 u76 76)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4084,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u90 Z1433 90),Z2385,Z3299⟩,⟨⟨(R Z702 u94 94),Z4165,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1712,Z2648,Z3596⟩,⟨(R u91 Z952 91),(R u101 Z1936 101),Z2771,Z3830⟩,⟨(R u71 Z1169 71),Z2236,(R u121 Z2940 121),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3996,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1210,(R u37 Z2278 37),(R u121 Z3136 121)⟩,⟨⟨Z386,Z4110,Z386,Z386⟩,Z1516,Z2484,Z3324⟩,⟨Z778,(R Z1787 u43 43),Z2675,Z3658⟩,⟨Z1025,Z2028,Z2802,Z3882⟩⟩,⟨⟨⟨Z158,Z4015,Z158,Z158⟩,Z1230,Z2340,(R (R Z3206 u94 94) u122 122)⟩,⟨⟨(R Z571 u11 11),Z4129,(R Z571 u11 11),(R Z571 u11 11)⟩,(R u91 Z1586 91),Z2571,Z3386⟩,⟨(R u65 Z856 65),Z1868,Z2691,Z3743⟩,⟨(R Z1073 u69 69),Z2117,Z2839,(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4068,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1394,Z2369,(R Z3259 u123 123)⟩,⟨⟨Z671,Z4153,Z671,Z671⟩,Z1651,Z2621,Z3510⟩,⟨Z906,(R u101 Z1899 101),(R u101 Z2742 101),Z3783⟩,⟨(R Z1127 u94 94),(R Z2169 u122 122),Z2894,(R Z3958 u76 76)⟩⟩,⟨⟨⟨Z334,Z4091,Z334,Z334⟩,(R (R Z1469 u25 25) u61 61),(R u107 Z2409 107),Z3303⟩,⟨(R u7 Z719 7),Z1728,Z2653,Z3613⟩,⟨(R Z966 u67 67),(R u101 Z1940 101),Z2781,Z3858⟩,⟨Z1182,Z2240,(R u58 (R u57 Z2948 57) 58),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4002,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1217,(R u101 Z2310 101),(R u121 Z3143 121)⟩,⟨⟨Z451,Z4114,Z451,Z451⟩,Z1555,(R u121 Z2516 121),Z3335⟩,⟨Z804,Z1818,Z2679,Z3665⟩,⟨(R Z1046 u5 5),Z2034,Z2808,(R Z3895 u76 76)⟩⟩,⟨⟨⟨Z179,Z4053,Z179,Z179⟩,Z1234,Z2344,Z3211⟩,⟨⟨Z605,Z4134,Z605,Z605⟩,(R u91 Z1597 91),Z2579,Z3432⟩,⟨Z876,(R u37 Z1875 37),Z2699,Z3756⟩,⟨Z1090,Z2145,Z2855,(R Z3945 u76 76)⟩⟩,⟨⟨⟨Z290,Z4073,Z290,Z290⟩,Z1414,Z2374,Z3291⟩,⟨⟨Z678,Z4157,Z678,Z678⟩,(R Z1658 u94 94),Z2627,Z3517⟩,⟨(R u90 Z910 90),(R u37 Z1906 37),Z2755,Z3801⟩,⟨(R u7 Z1146 7),(R u107 (R u75 Z2203 75) 107),Z2903,Z3964⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4097,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1494 u89 89) u94 94),(R Z2432 u79 79),Z3307⟩,⟨Z759,Z1737,Z2657,Z3617⟩,⟨Z991,(R u37 (R u7 Z1962 7) 37),Z2788,Z3862⟩,⟨Z1191,(R u107 Z2250 107),(R u58 (R u57 Z2954 57) 58),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3988,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1197,(R u107 Z2257 107),Z3097⟩,⟨⟨(R u71 Z363 71),Z4102,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1503,(R Z2460 u64 64),Z3315⟩,⟨Z770,Z1753,Z2662,Z3633⟩,⟨Z1014,(R u101 (R u71 Z1997 71) 101),Z2794,Z3874⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4007,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1223,(R u101 Z2320 101),Z3158⟩,⟨⟨(R u90 Z485 90),Z4121,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1568,(R u121 Z2532 121),Z3353⟩,⟨Z811,Z1844,Z2684,Z3690⟩,⟨Z1056,Z2055,Z2817,Z3918⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4060,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z2358,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u79 79),Z4139,(R (R (R Z646 u69 69) u73 73) u79 79),(R (R (R Z646 u69 69) u73 73) u79 79)⟩,Z1627,(R Z2591 u122 122),Z3439⟩,⟨(R u90 Z895 90),(R u101 Z1889 101),(R (R Z2722 u49 49) u61 61),Z3762⟩,⟨Z1100,Z2156,(R Z2881 u64 64),(R Z3950 u76 76)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4078,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u91 Z1427 91),Z2379,Z3296⟩,⟨⟨Z691,Z4162,Z691,Z691⟩,(R u101 (R u65 Z1698 65) 101),(R Z2645 u123 123),Z3545⟩,⟨(R Z943 u27 27),(R u101 Z1932 101),Z2767,Z3827⟩,⟨(R u71 Z1163 71),Z2223,Z2910,Z3969⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z3993,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,Z1202,Z2266,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z368 71),Z4107,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1510,Z2480,Z3319⟩,⟨Z775,Z1760,Z2666,Z3653⟩,⟨Z1021,Z2022,Z2798,Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4012,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1227,Z2330,Z3192⟩,⟨⟨(R Z568 u11 11),Z4126,(R Z568 u11 11),(R Z568 u11 11)⟩,Z1581,(R Z2564 u49 49),Z3382⟩,⟨(R u65 Z843 65),Z1865,Z2688,Z3712⟩,⟨Z1067,(R u121 (R u107 Z2093 107) 121),Z2833,Z3933⟩⟩,⟨⟨⟨Z261,Z4064,Z261,Z261⟩,(R u91 (R u75 Z1375 75) 91),Z2366,Z3247⟩,⟨⟨Z657,Z4150,Z657,Z657⟩,(R Z1631 u64 64),(R (R Z2615 u49 49) u59 59),Z3458⟩,⟨Z903,(R u101 Z1895 101),(R u101 Z2736 101),Z3778⟩,⟨Z1115,(R Z2166 u122 122),Z2887,(R Z3955 u76 76)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4085,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u90 Z1435 90),Z2392,Z3300⟩,⟨⟨(R Z703 u94 94),Z4166,(R Z703 u94 94),(R Z703 u94 94)⟩,Z1723,Z2649,Z3599⟩,⟨Z956,(R u101 Z1937 101),Z2772,Z3831⟩,⟨(R u71 Z1171 71),Z2237,(R u121 Z2942 121),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3997,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1212,(R u37 Z2291 37),(R u121 Z3137 121)⟩,⟨⟨Z440,Z4111,Z440,Z440⟩,Z1520,Z2485,Z3328⟩,⟨Z798,(R Z1791 u43 43),Z2676,Z3660⟩,⟨Z1027,Z2029,Z2803,Z3884⟩⟩,⟨⟨⟨Z159,Z4016,Z159,Z159⟩,Z1231,Z2341,(R (R Z3207 u94 94) u122 122)⟩,⟨⟨Z572,Z4130,Z572,Z572⟩,Z1588,Z2573,Z3388⟩,⟨(R Z859 u89 89),Z1869,Z2692,Z3752⟩,⟨(R Z1075 u69 69),Z2135,Z2841,(R Z3940 u76 76)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4069,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1411,Z2371,(R Z3260 u123 123)⟩,⟨⟨Z674,Z4154,Z674,Z674⟩,(R Z1653 u94 94),Z2623,Z3512⟩,⟨(R u90 Z907 90),(R u101 Z1901 101),(R u101 Z2745 101),Z3784⟩,⟨(R Z1128 u94 94),(R u107 Z2197 107),Z2898,(R Z3959 u76 76)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4092,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1470 u25 25) u61 61),Z2411,Z3304⟩,⟨(R u7 Z720 7),Z1729,Z2654,Z3614⟩,⟨Z970,(R u101 Z1941 101),Z2783,Z3859⟩,⟨Z1184,Z2241,(R u58 (R u57 Z2949 57) 58),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4003,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1219,(R u101 Z2311 101),(R u121 Z3144 121)⟩,⟨⟨Z453,Z4115,Z453,Z453⟩,Z1556,(R u121 Z2519 121),Z3339⟩,⟨(R (R Z805 u76 76) u79 79),Z1831,Z2680,Z3666⟩,⟨(R Z1049 u5 5),Z2048,Z2810,Z3897⟩⟩,⟨⟨⟨Z180,Z4055,Z180,Z180⟩,(R u90 Z1328 90),Z2345,Z3231⟩,⟨⟨Z609,Z4135,Z609,Z609⟩,(R Z1603 u79 79),Z2580,Z3433⟩,⟨Z877,(R u37 Z1879 37),Z2700,Z3758⟩,⟨Z1091,Z2148,Z2856,(R Z3946 u76 76)⟩⟩,⟨⟨⟨Z293,Z4074,Z293,Z293⟩,(R u91 (R u90 Z1421 90) 91),Z2375,Z3292⟩,⟨⟨Z679,Z4158,Z679,Z679⟩,Z1659,Z2630,Z3524⟩,⟨Z913,(R u37 Z1907 37),Z2757,Z3816⟩,⟨(R u7 Z1148 7),(R u107 (R u75 Z2205 75) 107),Z2906,Z3965⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4098,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1495 u89 89) u94 94),Z2435,Z3308⟩,⟨Z761,Z1749,Z2658,Z3618⟩,⟨Z992,(R u37 (R u7 Z1971 7) 37),Z2790,Z3863⟩,⟨Z1193,(R u107 Z2251 107),Z3052,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3989,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1198,Z2260,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z365 71),Z4103,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1504,(R Z2461 u64 64),Z3316⟩,⟨Z771,Z1754,Z2663,Z3635⟩,⟨Z1017,(R u101 (R u71 Z1999 71) 101),Z2795,Z3875⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4008,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1224,(R u101 Z2322 101),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u90 Z486 90),Z4123,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1569,Z2537,Z3359⟩,⟨(R u1 Z814 1),Z1845,Z2685,Z3691⟩,⟨Z1058,Z2056,Z2821,Z3921⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u76 76),Z4061,(R (R Z191 u67 67) u76 76),(R (R Z191 u67 67) u76 76)⟩,(R (R (R u90 Z1340 90) u94 94) u122 122),Z2361,Z3240⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z4147,(R (R (R Z647 u69 69) u73 73) u79 79),(R (R (R Z647 u69 69) u73 73) u79 79)⟩,(R Z1628 u64 64),(R Z2592 u122 122),Z3446⟩,⟨Z897,(R u101 Z1890 101),(R u101 Z2729 101),Z3763⟩,⟨Z1102,Z2158,(R Z2884 u64 64),(R Z3951 u76 76)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4080,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u91 Z1429 91),Z2381,Z3297⟩,⟨⟨Z696,Z4163,Z696,Z696⟩,(R u101 (R u65 Z1703 65) 101),(R Z2646 u123 123),Z3550⟩,⟨(R u91 Z945 91),(R u101 Z1933 101),Z2768,Z3828⟩,⟨(R u71 Z1165 71),Z2234,Z2911,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3994,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1205,(R Z2275 u76 76),(R Z3103 u123 123)⟩,⟨⟨(R u71 Z369 71),Z4108,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1514,Z2482,Z3321⟩,⟨Z776,Z1761,Z2667,Z3654⟩,⟨Z1022,Z2024,Z2799,Z3880⟩⟩,⟨⟨⟨Z141,Z4013,Z141,Z141⟩,Z1228,Z2332,Z3198⟩,⟨⟨(R Z569 u11 11),Z4127,(R Z569 u11 11),(R Z569 u11 11)⟩,Z1583,Z2568,Z3384⟩,⟨(R u65 Z847 65),Z1866,Z2689,Z3715⟩,⟨(R Z1070 u69 69),(R u121 Z2096 121),Z2834,Z3935⟩⟩,⟨⟨⟨Z264,Z4066,Z264,Z264⟩,(R u91 (R u75 Z1384 75) 91),Z2367,Z3257⟩,⟨⟨Z664,Z4151,Z664,Z664⟩,(R Z1632 u64 64),(R (R Z2616 u49 49) u59 59),Z3501⟩,⟨(R u90 Z904 90),(R u101 Z1896 101),(R u101 Z2738 101),Z3780⟩,⟨(R Z1124 u94 94),(R Z2167 u122 122),Z2888,(R Z3956 u76 76)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4086,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1438,(R Z2404 u43 43),Z3301⟩,⟨⟨(R Z704 u94 94),Z4167,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1724,Z2651,Z3602⟩,⟨(R u91 Z958 91),(R u101 Z1938 101),Z2776,Z3832⟩,⟨(R u71 Z1174 71),Z2238,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3998,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1213,(R u101 Z2304 101),(R u121 Z3138 121)⟩,⟨⟨Z441,Z4112,Z441,Z441⟩,(R Z1525 u26 26),Z2486,Z3331⟩,⟨Z799,(R u107 Z1799 107),Z2677,Z3661⟩,⟨Z1028,Z2031,Z2806,Z3885⟩⟩,⟨⟨⟨Z161,Z4050,Z161,Z161⟩,Z1232,Z2342,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z599,Z4131,Z599,Z599⟩,(R u91 Z1590 91),Z2574,Z3390⟩,⟨Z864,Z1870,Z2693,Z3753⟩,⟨Z1076,(R Z2139 u41 41),Z2843,(R Z3941 u76 76)⟩⟩,⟨⟨⟨Z285,Z4070,Z285,Z285⟩,Z1412,Z2372,(R Z3262 u123 123)⟩,⟨⟨Z675,Z4155,Z675,Z675⟩,(R Z1654 u94 94),Z2624,Z3514⟩,⟨(R u90 Z908 90),(R u101 (R Z1904 u69 69) 101),Z2748,Z3787⟩,⟨(R u7 Z1139 7),(R u107 (R u75 Z2200 75) 107),Z2899,Z3960⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4094,(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1471 u61 61),(R u107 Z2414 107),Z3305⟩,⟨(R u7 Z725 7),Z1734,Z2655,Z3615⟩,⟨Z982,Z1957,Z2784,Z3860⟩,⟨Z1186,Z2242,(R u58 (R u57 Z2951 57) 58),Z3979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4004,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1220,(R u101 Z2313 101),(R u121 Z3149 121)⟩,⟨⟨Z455,Z4118,Z455,Z455⟩,Z1557,(R u121 Z2523 121),Z3341⟩,⟨(R (R Z806 u76 76) u79 79),Z1839,Z2681,Z3672⟩,⟨Z1050,Z2049,Z2811,Z3899⟩⟩,⟨⟨⟨Z183,Z4056,Z183,Z183⟩,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z2348,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z612,Z4136,Z612,Z612⟩,Z1606,Z2586,Z3434⟩,⟨Z880,(R u37 Z1880 37),(R u37 Z2703 37),Z3759⟩,⟨Z1094,Z2150,Z2859,(R Z3947 u76 76)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4075,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u91 (R u90 Z1422 90) 91),Z2376,Z3293⟩,⟨⟨Z682,Z4159,Z682,Z682⟩,(R u37 (R u1 Z1666 1) 37),(R Z2641 u123 123),Z3528⟩,⟨Z917,(R u37 Z1908 37),Z2760,Z3818⟩,⟨(R u7 Z1149 7),(R u107 Z2207 107),Z2907,Z3966⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4099,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1496 u89 89) u94 94),(R Z2456 u64 64),Z3309⟩,⟨Z764,Z1750,Z2659,Z3619⟩,⟨Z993,(R u37 (R u7 Z1973 7) 37),Z2791,Z3864⟩,⟨Z1194,(R u107 Z2252 107),(R (R Z3077 u59 59) u64 64),Z3985⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462517 ok2462517)
