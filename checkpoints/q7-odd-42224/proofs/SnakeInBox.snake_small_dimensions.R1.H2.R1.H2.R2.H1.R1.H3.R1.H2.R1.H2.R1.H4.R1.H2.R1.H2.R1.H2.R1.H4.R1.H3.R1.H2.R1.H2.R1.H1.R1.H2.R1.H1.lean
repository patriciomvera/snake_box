import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3424633) (lf 548899) (lf 548899)) (lf 55528357404707) (lf 12175328519692063703106) (lf 1117020816129196200)) (node (node (lf 112711552966797) (lf 100066027552796) (lf 112711552966797) (lf 112711552966797)) (lf 102816082665643) (lf 121510599237829) (lf 1024053)) (node (node (lf 47830836387863) (lf 138550679928886) (lf 47830836387863) (lf 47830836387863)) (lf 105015777091735) (lf 6376104027) (lf 3326211)) (node (node (lf 6936696433977169445004) (lf 126458870415456) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 105015911309471) (lf 15772459235) (lf 3408193))) (node (node (node (lf 4630814725) (lf 10200743943) (lf 4630814725) (lf 4630814725)) (lf 125905692565637) (lf 14027432133) (lf 7315693645)) (node (node (lf 5436088337) (lf 13087604776) (lf 5436088337) (lf 5436088337)) (lf 130303739125925) (lf 119311441748119) (lf 136905775325369)) (node (node (lf 10330320810210796666888) (lf 14227767363) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1414164371881812010) (lf 53332555702301) (lf 3326223)) (node (lf 10671579287) (lf 1613893) (lf 130307497435301) (lf 3539273))) (node (node (node (lf 1368199) (lf 14227767303) (lf 1368199) (lf 1368199)) (lf 100617059377319) (lf 1695943) (lf 909419)) (node (node (lf 14161191059) (lf 116559775957036) (lf 14161191059) (lf 14161191059)) (lf 16040468655) (lf 66526426882073) (lf 1711436585126035516)) (node (node (lf 119309428007061) (lf 116561655005256) (lf 119309428007061) (lf 119309428007061)) (lf 33539064504365) (lf 139103053652125) (lf 3391773)) (node (lf 2214797329) (lf 125908377182341) (lf 9076870068535266394310) (lf 3359067))) (node (node (node (lf 92919001391241) (lf 102264782405656) (lf 92919001391241) (lf 92919001391241)) (lf 92919941079177) (lf 14430150867) (lf 1657385143260282928)) (node (node (lf 83418980840616371454885892) (lf 15033172020) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 3288670225) (lf 123709622509721) (lf 25636487262)) (node (node (lf 981871590655615122) (lf 16643981391) (lf 981871590655615122) (lf 981871590655615122)) (lf 1564735) (lf 53332690018337) (lf 3391789)) (node (lf 1335331) (lf 44535120453641) (lf 57731139051561) (lf 3424615)))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 1597573) (lf 1597573)) (lf 29139809902597) (lf 1925325) (lf 16040960235)) (node (node (lf 1302673) (lf 13892812828) (lf 1302673) (lf 1302673)) (lf 102816082649251) (lf 990910679573217476) (lf 16712130791)) (node (node (lf 84023517438318590189256710) (lf 12482895930) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1107989974287311014) (lf 14832853203) (lf 3482023)) (node (node (lf 8117414155484147122316) (lf 136354743648356) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 4228358177) (lf 15772442787) (lf 3522881))) (node (node (node (lf 11074117765) (lf 11543830572) (lf 11074117765) (lf 11074117765)) (lf 1368103) (lf 15906480325) (lf 7315497005)) (node (node (lf 10805715085) (lf 117659019165736) (lf 10805715085) (lf 10805715085)) (lf 6936768500368374268044) (lf 9076798002144061571222) (lf 136904835801273)) (node (node (lf 10330573015638421438472) (lf 15033172035) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 105015911211163) (lf 139103322218715) (lf 3227927)) (node (lf 14966579351) (lf 46734143692805) (lf 1062975421309026468) (lf 3260747))) (node (node (node (lf 40133852209157) (lf 15033491552) (lf 40133852209157) (lf 40133852209157)) (lf 6715398561535624495238) (lf 53331750395977) (lf 7449960551)) (node (node (lf 945840594210685075) (lf 126455380754476) (lf 945840594210685075) (lf 945840594210685075)) (lf 12819226791) (lf 48933972287513) (lf 139105067180253)) (node (node (lf 7969822190145161576596) (lf 126457259802696) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 4094009373) (lf 6510338135) (lf 3227943)) (node (lf 88521357631641) (lf 8412670172895966150788) (lf 9076870068535266164902) (lf 3277151))) (node (node (node (lf 6198790635083801870468) (lf 10201194520) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 128105521160357) (lf 14430134419) (lf 2023651)) (node (node (lf 86321931657349) (lf 16912449588) (lf 86321931657349) (lf 86321931657349)) (lf 97318457409680) (lf 123709622493385) (lf 141304224751841)) (node (node (lf 33537319477269) (lf 117661971955796) (lf 33537319477269) (lf 33537319477269)) (lf 516155) (lf 12986944728738600517664) (lf 3359031)) (node (lf 11208532131) (lf 99135754527527676485877768) (lf 66527500509225) (lf 3391851)))) (node (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (lf 55528894341157) (lf 1925315) (lf 16040943787)) (node (node (lf 1433759) (lf 125354795368476) (lf 1433759) (lf 1433759)) (lf 1053937981860438178) (lf 990910679573102740) (lf 16577781943)) (node (node (lf 100615985504407) (lf 123157785346106) (lf 100615985504407) (lf 100615985504407)) (lf 101717107875993) (lf 14967070875) (lf 3178761)) (node (node (lf 4228128799) (lf 138555109113976) (lf 4228128799) (lf 4228128799)) (lf 175926021586976) (lf 13134568226422339960868) (lf 3211591))) (node (node (node (lf 13221798021) (lf 12214919222) (lf 13221798021) (lf 13221798021)) (lf 56628540153895) (lf 15906480269) (lf 139104127590605)) (node (node (lf 11879587985) (lf 136350717116456) (lf 11879587985) (lf 11879587985)) (lf 8707709974640019669132) (lf 53332287348821) (lf 1121531562716496056)) (node (node (lf 119307280507029) (lf 15435874371) (lf 119307280507029) (lf 119307280507029)) (lf 1126004373065261210) (lf 123709890928845) (lf 3408153)) (node (lf 2214846489) (lf 117111747322053) (lf 1612349146718330950) (lf 3375445))) (node (node (node (lf 40134926016521) (lf 16644104312) (lf 40134926016521) (lf 40134926016521)) (lf 26940786663461) (lf 53331750363153) (lf 131407344877774)) (node (node (lf 46730922074131) (lf 12482723892) (lf 46730922074131) (lf 46730922074131)) (lf 3288719401) (lf 66526963769369) (lf 141304224522429)) (node (node (lf 1269787) (lf 14228774996) (lf 1269787) (lf 1269787)) (lf 103916399599773) (lf 6376054815) (lf 3408169)) (node (lf 123705863938201) (lf 98531217785703672605851654) (lf 8121032807) (lf 3440993))) (node (node (node (lf 24740957921293) (lf 123155503644696) (lf 24740957921293) (lf 24740957921293)) (lf 8560081976655523119240) (lf 51132995510293) (lf 1859795)) (node (node (lf 702645114753925252) (lf 109963377180726) (lf 702645114753925252) (lf 702645114753925252)) (lf 4094074901) (lf 119311307448473) (lf 3162371)) (node (node (lf 85837127663781805736280076) (lf 136353669906516) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 516143) (lf 141302345490653) (lf 3522871)) (node (lf 15235080355) (lf 119310502125705) (lf 136904835915977) (lf 3408241)))) (node (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (lf 125905692565667) (lf 5436448837) (lf 7315742821)) (node (node (lf 1187857) (lf 94569274638376) (lf 1187857) (lf 1187857)) (lf 90671650296583557193433100) (lf 1540279456911376406) (lf 141303956300009)) (node (node (lf 6715326495144419672198) (lf 138550948364346) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 101717040758936) (lf 68725987057755) (lf 3211535)) (node (lf 10805829787) (lf 1614019) (lf 125909316706469) (lf 3408201))) (node (node (node (lf 319495) (lf 13422362631) (lf 319495) (lf 319495)) (lf 88859811120685952352403462) (lf 647239) (lf 1067481769849749676)) (node (node (lf 1543675923) (lf 102266124582956) (lf 1543675923) (lf 1543675923)) (lf 3154468903) (lf 66526963769431) (lf 16980598971)) (node (node (lf 119307280507017) (lf 16912449603) (lf 119307280507017) (lf 119307280507017)) (lf 4094124085) (lf 139103322218653) (lf 3522841)) (node (lf 53328528777241) (lf 117111478853765) (lf 128108608643271) (lf 3424599))) (node (node (node (lf 92918464454789) (lf 92369177608216) (lf 92918464454789) (lf 92918464454789)) (lf 10920940892388331929636) (lf 123709085524113) (lf 7315726417)) (node (node (lf 29138736029701) (lf 647220) (lf 29138736029701) (lf 29138736029701)) (lf 3288702993) (lf 136903762043093) (lf 1153060609606779068)) (node (node (lf 102815008792731) (lf 15301640271) (lf 102815008792731) (lf 102815008792731)) (lf 103916332482716) (lf 1008928926708908190) (lf 3522857)) (node (lf 1008894837821505688) (lf 8486430125394151096454) (lf 66527500754985) (lf 3539297))) (node (node (node (lf 95117487743109) (lf 138548666662936) (lf 95117487743109) (lf 95117487743109)) (lf 1400875) (lf 119311307530437) (lf 991317)) (node (node (lf 17044108140563) (lf 123157516910646) (lf 17044108140563) (lf 17044108140563)) (lf 170428463505430) (lf 136904298930329) (lf 3252619)) (node (node (lf 103914386186389) (lf 126458199326806) (lf 103914386186389) (lf 103914386186389)) (lf 4228341815) (lf 8302034753247350751392) (lf 3522875)) (node (lf 24741763391523) (lf 8560262138234951729288) (lf 136904835899561) (lf 3506545))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3449251) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29140078370853) (lf 1695949) (lf 1925227)) (node (node (lf 918828891648401540) (lf 102265050841116) (lf 918828891648401540) (lf 918828891648401540)) (lf 102815948431523) (lf 121510599237781) (lf 827477)) (node (node (lf 47832447000599) (lf 12482797626) (lf 47832447000599) (lf 47832447000599)) (lf 101717107859607) (lf 6376087579) (lf 3350935)) (node (node (lf 8117288054694580748428) (lf 136354475212896) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 105015844126878) (lf 15369789603) (lf 3440961))) (node (node (node (lf 10000343173) (lf 10201653272) (lf 10000343173) (lf 10000343173)) (lf 774711505958748292) (lf 14832771277) (lf 7315693613)) (node (node (lf 5436219409) (lf 109962437656616) (lf 5436219409) (lf 5436219409)) (lf 130303739125901) (lf 119311441649815) (lf 141303956185305)) (node (node (lf 10330573015638421454868) (lf 14228676692) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 1414164371881811994) (lf 68725987057693) (lf 3490065)) (node (lf 12819095707) (lf 46734412161093) (lf 1062977070778040516) (lf 3162443))) (node (node (node (lf 1630343) (lf 14228185172) (lf 1630343) (lf 1630343)) (lf 127005875314855) (lf 1827023) (lf 909415)) (node (node (lf 10403111059) (lf 117659287601196) (lf 10403111059) (lf 10403111059)) (lf 11745452199) (lf 53332287332425) (lf 141304224768237)) (node (node (lf 119309428072601) (lf 117661166649416) (lf 119309428072601) (lf 119309428072601)) (lf 4094074925) (lf 1826911) (lf 3522845)) (node (lf 53328528744465) (lf 7822338331541218279556) (lf 9076870068535266394278) (lf 3391835))) (node (node (node (lf 110511187435657) (lf 10201096216) (lf 110511187435657) (lf 110511187435657)) (lf 128104447402149) (lf 14698586323) (lf 1657385142991847472)) (node (node (lf 86321931657363) (lf 15301640244) (lf 86321931657363) (lf 86321931657363)) (lf 401425) (lf 136903762043081) (lf 25636487230)) (node (node (lf 1286173) (lf 16644694136) (lf 1286173) (lf 1286173)) (lf 4228341815) (lf 53332689952801) (lf 3522861)) (node (lf 2617548835) (lf 44535120437257) (lf 8121032777) (lf 3457383)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (lf 55528894308389) (lf 1794255) (lf 15906726115)) (node (node (lf 1433745) (lf 116558702215196) (lf 1433745) (lf 1433745)) (lf 129204361715875) (lf 990910679573217428) (lf 16712130775)) (node (node (lf 84023517546408279781031942) (lf 13893058618) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1107989974287310998) (lf 14832853147) (lf 3514795)) (node (node (lf 8117414157133615890572) (lf 138553766936676) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 175926021685296) (lf 8634112179769926238370) (lf 3547567))) (node (node (node (lf 13221601413) (lf 425991) (lf 13221601413) (lf 13221601413)) (lf 30239321546787) (lf 13758931085) (lf 139104127639781)) (node (node (lf 10805715081) (lf 123156577386536) (lf 10805715081) (lf 10805715081)) (lf 8707709976289488486564) (lf 9076770979996205891734) (lf 1153058410315186392)) (node (node (lf 88520954929301) (lf 15033983072) (lf 88520954929301) (lf 88520954929301)) (lf 138001528610971) (lf 139103053766869) (lf 3277079)) (node (lf 14966841503) (lf 55530236715013) (lf 1062977070777794724) (lf 3293515))) (node (node (node (lf 40134925950981) (lf 15301927012) (lf 40134925950981) (lf 40134925950981)) (lf 8486285992611741450374) (lf 5436448841) (lf 7449960495)) (node (node (lf 1220629) (lf 136350985551916) (lf 1220629) (lf 1220629)) (lf 16040452263) (lf 66526426865689) (lf 139105067049149)) (node (node (lf 7969822186296669536392) (lf 136352864600136) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8389107757) (lf 53332690001951) (lf 3260711)) (node (lf 123705863954589) (lf 1630279) (lf 9076870067985174806694) (lf 3318163))) (node (node (node (lf 7379382255801213173892) (lf 13892780056) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 128104447385737) (lf 14698569875) (lf 2023635)) (node (node (lf 117108525703317) (lf 102266795671606) (lf 117108525703317) (lf 117108525703317)) (lf 97318457376912) (lf 136904298930389) (lf 17249042680)) (node (node (lf 51131384569877) (lf 123159530176596) (lf 51131384569877) (lf 51131384569877)) (lf 4228309039) (lf 12986944728738600452128) (lf 3424567)) (node (lf 11476967587) (lf 99135754527527676485861384) (lf 136904835916005) (lf 3457387)))) (node (node (node (node (lf 1597603) (lf 3359103) (lf 1597603) (lf 1597603)) (lf 88255274414894044227608580) (lf 1925339) (lf 15772442795)) (node (node (lf 1695903) (lf 126454307012636) (lf 1695903) (lf 1695903)) (lf 1053944579064422562) (lf 1761367) (lf 16577650871)) (node (node (lf 118209782161559) (lf 125356808634426) (lf 118209782161559) (lf 118209782161559)) (lf 136901614297257) (lf 9224371956933029675162) (lf 3178765)) (node (lf 6375612447) (lf 175925887369248) (lf 130307766132963) (lf 3227975))) (node (node (node (lf 7231862348606289805445) (lf 12482723847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540203047) (lf 8707854109071898083468) (lf 139104127590573)) (node (node (lf 14027071633) (lf 138549740404776) (lf 14027071633) (lf 14027071633)) (lf 8707709976289488437388) (lf 66526426882133) (lf 1153058409375531192)) (node (node (lf 101715631349911) (lf 15436636262) (lf 101715631349911) (lf 101715631349911)) (lf 1126003273486385306) (lf 139103322218709) (lf 3424537)) (node (lf 6509830175) (lf 125907840344261) (lf 1612349146718330918) (lf 3391829))) (node (node (node (lf 40134926082057) (lf 16912449543) (lf 40134926082057) (lf 40134926082057)) (lf 57727649128487) (lf 5436416017) (lf 131407344681134)) (node (node (lf 15944596496389) (lf 548916) (lf 15944596496389) (lf 15944596496389)) (lf 401455) (lf 66526426767385) (lf 139104127525053)) (node (node (lf 32437539397651) (lf 14362992726) (lf 32437539397651) (lf 32437539397651)) (lf 139100906021037) (lf 105784551419033653416149022) (lf 3424553)) (node (lf 123705863938193) (lf 98531217821735768159698950) (lf 7047274569) (lf 3473761))) (node (node (node (lf 9887797112474236461060) (lf 125354526933016) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8560118005452542083208) (lf 6241820693) (lf 137455464104146)) (node (node (lf 954846693886673028) (lf 13893025846) (lf 954846693886673028) (lf 954846693886673028)) (lf 1387141674136010772) (lf 136903762026649) (lf 3187075)) (node (node (lf 85837127663781805736230924) (lf 138552693194836) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 516127) (lf 141302345474257) (lf 3359035)) (node (lf 15235113123) (lf 8560262142083443769540) (lf 136904835915945) (lf 3441009)))) (node (node (node (node (lf 4630585349) (lf 3473791) (lf 4630585349) (lf 4630585349)) (lf 95119098552453) (lf 6241787981) (lf 8389501035)) (node (node (lf 2214731785) (lf 11274715176) (lf 2214731785) (lf 2214731785)) (lf 90673421238059478307651620) (lf 12617996333166656798742) (lf 141303956299993)) (node (node (lf 7895918115861830975622) (lf 13422362691) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 136351858475176) (lf 53332555816989) (lf 3244303)) (node (lf 10805829783) (lf 1630403) (lf 130307766132933) (lf 3424585))) (node (node (node (lf 581639) (lf 13422878792) (lf 581639) (lf 581639)) (lf 96218610196643) (lf 778319) (lf 1135037413930401964)) (node (node (lf 1812127763) (lf 13087637548) (lf 1812127763) (lf 1812127763)) (lf 7449468971) (lf 53332287348761) (lf 16846250171)) (node (node (lf 88520954912905) (lf 16913031292) (lf 88520954912905) (lf 88520954912905)) (lf 4094124077) (lf 139103053717709) (lf 3195163)) (node (lf 2214830097) (lf 125907571875973) (lf 131407277777095) (lf 3473751))) (node (node (node (lf 92919001325701) (lf 94568200896536) (lf 92919001325701) (lf 92919001325701)) (lf 10920940892388331929608) (lf 1008921229322191048) (lf 7047094321)) (node (node (lf 46730922074117) (lf 1695796) (lf 46730922074117) (lf 46730922074117)) (lf 401453) (lf 119311441764505) (lf 1139548160517701820)) (node (node (lf 102814874558611) (lf 15302516836) (lf 102814874558611) (lf 102814874558611)) (lf 138551150198956) (lf 1004422578034032798) (lf 3244331)) (node (lf 1008894837821505680) (lf 8486466157489704943750) (lf 57731273269289) (lf 3375461))) (node (node (node (lf 95118293082253) (lf 92369446043676) (lf 95118293082253) (lf 95118293082253)) (lf 32438747504683) (lf 121510330785989) (lf 991285)) (node (node (lf 30238247673875) (lf 125356540198966) (lf 30238247673875) (lf 30238247673875)) (lf 170427993604118) (lf 136903761928345) (lf 3285391)) (node (node (lf 121506572230805) (lf 136353804124246) (lf 121506572230805) (lf 121506572230805)) (lf 4228341807) (lf 9445746397716005191840) (lf 3195197)) (node (lf 29139809902627) (lf 8560262142083443769480) (lf 128108474212521) (lf 3539313))))) (node (node (node (node (node (lf 1204357) (lf 3473785) (lf 1204357) (lf 1204357)) (lf 24741763391493) (lf 1679555) (lf 7449960491)) (node (node (lf 918828892453732493) (lf 13087506460) (lf 918828892453732493) (lf 918828892453732493)) (lf 129204227498147) (lf 119311307415701) (lf 827445)) (node (node (lf 47832446984211) (lf 13087752250) (lf 47832446984211) (lf 47832446984211)) (lf 105015642742935) (lf 1558297154291458074) (lf 3416479)) (node (node (lf 8117414157133615939732) (lf 138553498501216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015575691422) (lf 15772475619) (lf 3473729))) (node (node (node (lf 11074084997) (lf 10470088732) (lf 11074084997) (lf 11074084997)) (lf 1026913085091496068) (lf 15906513101) (lf 8389501005)) (node (node (lf 82209907429036952849055752) (lf 13892911144) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 130304812884133) (lf 9076798002144061571270) (lf 141303956185273)) (node (node (lf 10330573011789929414664) (lf 14362001475) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1414164371814563866) (lf 105181121517887267174711324) (lf 3178773)) (node (lf 14966579355) (lf 55530505183301) (lf 1062977070778040484) (lf 3195211))) (node (node (node (lf 1122313) (lf 14362001415) (lf 1122313) (lf 1122313)) (lf 127005875298467) (lf 1958095) (lf 7449927727)) (node (node (lf 14161207443) (lf 123156845821996) (lf 14161207443) (lf 14161207443)) (lf 12819226795) (lf 66526963769429) (lf 141304224768221)) (node (node (lf 6789122479188201341064) (lf 123158724870216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4094074909) (lf 53332690034775) (lf 3227941)) (node (lf 6509830169) (lf 8412634141899923931268) (lf 8781695141208057757862) (lf 3178845))) (node (node (node (lf 110512261177481) (lf 13087473688) (lf 110512261177481) (lf 110512261177481)) (lf 128104447402121) (lf 14295916691) (lf 1657384043480219696)) (node (node (lf 117108257235091) (lf 15435874356) (lf 117108257235091) (lf 117108257235091)) (lf 97318524526761) (lf 119311441666201) (lf 25636356158)) (node (node (lf 18143888236565) (lf 16912449615) (lf 18143888236565) (lf 18143888236565)) (lf 4228341807) (lf 53332287299617) (lf 3391797)) (node (lf 2885984291) (lf 99135754527527676485877828) (lf 8121032745) (lf 3506535)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (lf 55528088969221) (lf 1925327) (lf 15906726059)) (node (node (lf 1695889) (lf 117658213859356) (lf 1695889) (lf 1695889)) (lf 129205167055019) (lf 972894631594852500) (lf 16712130743)) (node (node (lf 100615582834835) (lf 116560715481146) (lf 100615582834835) (lf 100615582834835)) (lf 1107986675685179542) (lf 14967070931) (lf 3547567)) (node (node (lf 1302559) (lf 136354877866086) (lf 1302559) (lf 1302559)) (lf 175926021685280) (lf 1876069) (lf 3178821))) (node (node (node (lf 11074183301) (lf 1105972) (lf 11074183301) (lf 11074183301)) (lf 30239724216359) (lf 15906611405) (lf 130307900350637)) (node (node (lf 11879456905) (lf 125355600674856) (lf 11879456905) (lf 11879456905)) (lf 8707655931444491223180) (lf 9076798002144061472918) (lf 1153058410315186360)) (node (node (lf 84122774184073) (lf 15301640259) (lf 84122774184073) (lf 84122774184073)) (lf 855787295844155546) (lf 121510733455517) (lf 3293463)) (node (lf 1318945) (lf 97926090784102505085681668) (lf 1892455) (lf 3342667))) (node (node (node (lf 22541666230281) (lf 15436144742) (lf 22541666230281) (lf 22541666230281)) (lf 8486322024707295297670) (lf 6510223437) (lf 7449927727)) (node (node (lf 15944596496403) (lf 138550008840236) (lf 15944596496403) (lf 15944596496403)) (lf 16040583343) (lf 66526963769417) (lf 141304224653533)) (node (node (lf 7969822190145161576584) (lf 138551887888456) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8389107741) (lf 6510338079) (lf 3309863)) (node (lf 123705863954585) (lf 56630687899719) (lf 1908841) (lf 3375457))) (node (node (node (lf 7379454313395251101828) (lf 116558433779736) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 6789194545579406164104) (lf 8043744303020015894674) (lf 2056419)) (node (node (lf 117108257235077) (lf 12214362166) (lf 117108257235077) (lf 117108257235077)) (lf 33538661720085) (lf 123709622493337) (lf 17249042656)) (node (node (lf 85837127537679366701088780) (lf 125358553464916) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 4228309023) (lf 12986944728738332016672) (lf 3473719)) (node (lf 15235063971) (lf 128106595147973) (lf 128108608659657) (lf 3285391)))) (node (node (node (node (lf 873787397950718084) (lf 3383707) (lf 873787397950718084) (lf 873787397950718084)) (lf 95119098552483) (lf 1053962173398220994) (lf 9224444023324234498218)) (node (node (lf 1695919) (lf 136349911810076) (lf 1695919) (lf 1695919)) (lf 1417261) (lf 1540282755513507910) (lf 2039929)) (node (node (lf 118209782145171) (lf 126456320278586) (lf 118209782145171) (lf 118209782145171)) (lf 136901614297241) (lf 1810525) (lf 3195149)) (node (lf 4228112411) (lf 565315) (lf 128108474425541) (lf 3342663))) (node (node (node (lf 73735) (lf 12483354682) (lf 73735) (lf 73735)) (lf 88858040197222780681601030) (lf 1695823) (lf 130307497500845)) (node (node (lf 14027202705) (lf 11543150636) (lf 14027202705) (lf 14027202705)) (lf 1433647) (lf 48934106603545) (lf 16980599019)) (node (node (lf 119307817394327) (lf 16643981379) (lf 119307817394327) (lf 119307817394327)) (lf 1126004372998013082) (lf 123709890928797) (lf 3473689)) (node (lf 18143888220177) (lf 112713432342661) (lf 1612345848116068390) (lf 3539285))) (node (node (node (lf 79791760605864921497911300) (lf 16912539772) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 57727112224777) (lf 6510223377) (lf 131407076245678)) (node (node (lf 29139004497941) (lf 1597492) (lf 29139004497941) (lf 29139004497941)) (lf 3288703017) (lf 123709622509781) (lf 1153060609606910172)) (node (node (lf 10404368998033204142098) (lf 15033172047) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 139100906021021) (lf 123710025195735) (lf 3457321)) (node (lf 123705863905425) (lf 127008023060679) (lf 7047274537) (lf 3490145))) (node (node (node (lf 9887797121270329483268) (lf 126454038577176) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8560118009301034123400) (lf 12544200349672429617172) (lf 1024121)) (node (node (lf 954848892909928580) (lf 116560447045686) (lf 954848892909928580) (lf 954848892909928580)) (lf 1499191) (lf 136904298930377) (lf 3195139)) (node (node (lf 88521223397517) (lf 123159664394326) (lf 88521223397517) (lf 88521223397517)) (lf 34638576148527) (lf 141302345441489) (lf 3391803)) (node (lf 1017906985415508131) (lf 7969930299079227113608) (lf 128108608430249) (lf 3457393)))) (node (node (node (node (lf 1409392645) (lf 3506559) (lf 1409392645) (lf 1409392645)) (lf 125905692598437) (lf 7315529805) (lf 7315742765)) (node (node (lf 5435957257) (lf 100066832859176) (lf 5435957257) (lf 5435957257)) (lf 90673421238059478307651596) (lf 1540282755446259734) (lf 141303956299961)) (node (node (lf 7896026205551422750854) (lf 13423370312) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136351858360472) (lf 53332555767885) (lf 3260687)) (node (lf 12819112095) (lf 1728707) (lf 130307766132901) (lf 3457353))) (node (node (node (lf 1122439) (lf 1695751) (lf 1122439) (lf 1122439)) (lf 100616656707747) (lf 909391) (lf 1957999)) (node (node (lf 10134659219) (lf 109962706092076) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 66526426882121) (lf 16846119099)) (node (node (lf 101715631349909) (lf 13422420040) (lf 101715631349909) (lf 101715631349909)) (lf 4094124061) (lf 121510330736797) (lf 3244315)) (node (lf 53328528777233) (lf 125908377247941) (lf 128108608413863) (lf 3490135))) (node (node (node (lf 110511187370117) (lf 10200973336) (lf 110511187370117) (lf 110511187370117)) (lf 10920940892388331913224) (lf 941365585509941392) (lf 1657385143260479568)) (node (node (lf 46732801155093) (lf 14227767348) (lf 46732801155093) (lf 46732801155093)) (lf 3288670225) (lf 123709622509769) (lf 1153060608667254972)) (node (node (lf 120409073885339) (lf 15435874383) (lf 120409073885339) (lf 120409073885339)) (lf 138551150198940) (lf 1843297) (lf 3309867)) (node (lf 1008894837821472912) (lf 1646665) (lf 7047258185) (lf 3391845))) (node (node (node (lf 95118293049477) (lf 94568469331996) (lf 95118293049477) (lf 95118293049477)) (lf 32438613270563) (lf 121510330785941) (lf 1024101)) (node (node (lf 47830433718291) (lf 126456051843126) (lf 47830433718291) (lf 47830433718291)) (lf 1396149973036613654) (lf 9150593986187843240136) (lf 3293443)) (node (node (lf 121506572230797) (lf 138552827412566) (lf 121506572230797) (lf 121506572230797)) (lf 4228341791) (lf 9445746396616225063072) (lf 3350935)) (node (lf 55528088969251) (lf 8560262142083443753096) (lf 136904835670185) (lf 3252619))))) (node (node (node (node (node (lf 1335429) (lf 3506553) (lf 1335429) (lf 1335429)) (lf 55528357437477) (lf 1794253) (lf 1630363545496281130)) (node (node (lf 9961593105864873607174) (lf 109961632350236) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129205167038635) (lf 121510330671253) (lf 696373)) (node (node (lf 47832447049751) (lf 109963645616186) (lf 47832447049751) (lf 47832447049751)) (lf 855785096552431766) (lf 14967087323) (lf 3449251)) (node (node (lf 8117414157133615939724) (lf 126459138850916) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 4228358193) (lf 15504007331) (lf 3506497))) (node (node (node (lf 13221568645) (lf 11275395112) (lf 13221568645) (lf 13221568645)) (lf 1026915284114751620) (lf 14832738501) (lf 8389500973)) (node (node (lf 9731940489) (lf 116559507521576) (lf 9731940489) (lf 9731940489)) (lf 130303739076749) (lf 8191327264458147414166) (lf 141303956054201)) (node (node (lf 10330573015638421454856) (lf 14362894422) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 105016045559979) (lf 123709890978005) (lf 3227925)) (node (lf 12819095703) (lf 55531042054213) (lf 1044961022799544484) (lf 3244363))) (node (node (node (lf 22541666164741) (lf 14362402902) (lf 22541666164741) (lf 22541666164741)) (lf 127005875364007) (lf 1712209) (lf 909359)) (node (node (lf 14161240211) (lf 125355869110316) (lf 14161240211) (lf 14161240211)) (lf 16040452267) (lf 53332287332377) (lf 141304224768189)) (node (node (lf 7969714099905612644488) (lf 125357748158536) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8389107765) (lf 6510338139) (lf 3211559)) (node (lf 6509830161) (lf 8412670170696942895236) (lf 9076843046387410583718) (lf 3277149))) (node (node (node (lf 110512261243017) (lf 109961363914776) (lf 110512261243017) (lf 110512261243017)) (lf 101716168319113) (lf 14698602707) (lf 2056439)) (node (node (lf 117108525670547) (lf 16643981364) (lf 117108525670547) (lf 117108525670547)) (lf 97318390276241) (lf 136903762043033) (lf 210014103650366)) (node (node (lf 18143888236557) (lf 16913129596) (lf 18143888236557) (lf 18143888236557)) (lf 4228341791) (lf 12986944728738600517712) (lf 3522869)) (node (lf 2886000675) (lf 99135754527523827993837576) (lf 7047028777) (lf 3539303)))) (node (node (node (node (lf 1335443) (lf 3391869) (lf 1335443) (lf 1335443)) (lf 29140078338053) (lf 1794243) (lf 16846282987)) (node (node (lf 1302663) (lf 123155772080156) (lf 1302663) (lf 1302663)) (lf 129205167022243) (lf 990909030104334484) (lf 16577781975)) (node (node (lf 118207768879251) (lf 117660227125306) (lf 118207768879251) (lf 118207768879251)) (lf 1107989974220062870) (lf 16846151899) (lf 3383707)) (node (node (lf 2214846491) (lf 138553901154406) (lf 2214846491) (lf 2214846491)) (lf 1441185969645944864) (lf 59930162274341) (lf 3227973))) (node (node (node (lf 13221666949) (lf 12214255623) (lf 13221666949) (lf 13221666949)) (lf 56628003282983) (lf 14832738445) (lf 139104127639725)) (node (node (lf 14026940553) (lf 126455112319016) (lf 14026940553) (lf 14026940553)) (lf 8707709976289488486540) (lf 1777753) (lf 1153058410315055288)) (node (node (lf 101715094462613) (lf 15302418532) (lf 101715094462613) (lf 101715094462613)) (lf 1126004373065261226) (lf 139103053766813) (lf 3375385)) (node (lf 2214846493) (lf 97926681079912863791333380) (lf 57731273252903) (lf 3178833))) (node (node (node (lf 40133852274697) (lf 16643981319) (lf 40133852274697) (lf 40133852274697)) (lf 1384489) (lf 6510223433) (lf 131407411994799)) (node (node (lf 29138736029715) (lf 12214255668) (lf 29138736029715) (lf 29138736029715)) (lf 1450033) (lf 53332287234073) (lf 141304224653501)) (node (node (lf 7969822190145161560200) (lf 14227767375) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 95509714816837451367415836) (lf 6376087639) (lf 3375401)) (node (lf 88521223381137) (lf 98530627489893313900199942) (lf 7047274597) (lf 3408225))) (node (node (node (lf 1155085) (lf 117657945423896) (lf 1155085) (lf 1155085)) (lf 8560118009301034123428) (lf 1744981) (lf 2056403)) (node (node (lf 117108525670533) (lf 13087719478) (lf 117108525670533) (lf 117108525670533)) (lf 4094074917) (lf 136903762026697) (lf 17249009888)) (node (node (lf 85837127663781805736280084) (lf 126458065109076) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 516151) (lf 12986944727638820388896) (lf 3506487)) (node (lf 11476983971) (lf 110514274869385) (lf 128108608659625) (lf 3375473)))) (node (node (node (node (lf 1089541) (lf 3408255) (lf 1089541) (lf 1089541)) (lf 125905424130211) (lf 1679437) (lf 1941613)) (node (node (lf 927837191354318982) (lf 138548935098396) (lf 927837191354318982) (lf 927837191354318982)) (lf 33538393350181) (lf 1540282755513507862) (lf 206716307046488)) (node (node (lf 118209782210711) (lf 136351925076026) (lf 118209782210711) (lf 118209782210711)) (lf 136901614182553) (lf 53332555817045) (lf 3162383)) (node (lf 6375596055) (lf 581699) (lf 128108474425509) (lf 3375433))) (node (node (node (lf 188423) (lf 1597575) (lf 188423) (lf 188423)) (lf 88859811084653856798556166) (lf 663631) (lf 139104127393965)) (node (node (lf 7674638256168252833928) (lf 100067101294636) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719399) (lf 53332287348809) (lf 16980599003)) (node (node (lf 101715094462601) (lf 16644595832) (lf 101715094462601) (lf 101715094462601)) (lf 1548349) (lf 139103322218701) (lf 3490073)) (node (lf 2214830105) (lf 125908377215173) (lf 13208364209916567142438) (lf 3359063))) (node (node (node (lf 84122371432581) (lf 85772107743256) (lf 84122371432581) (lf 84122371432581)) (lf 10920688686960707141640) (lf 101553310987325458780586000) (lf 7449747505)) (node (node (lf 46731190542357) (lf 13422362676) (lf 46731190542357) (lf 46731190542357)) (lf 3288703017) (lf 119311441764553) (lf 1153060609606910140)) (node (node (lf 87421711769747) (lf 15034081376) (lf 87421711769747) (lf 87421711769747)) (lf 139100905906333) (lf 122610245099679) (lf 3506473)) (node (lf 725166411895472272) (lf 7896134315035445444742) (lf 66527500755017) (lf 3514795))) (node (node (node (lf 86321394720901) (lf 136349643374616) (lf 86321394720901) (lf 86321394720901)) (lf 8560118009301034107016) (lf 121510599237843) (lf 991333)) (node (node (lf 1237015) (lf 117659958689846) (lf 1237015) (lf 1237015)) (lf 170428463505446) (lf 123709622395033) (lf 3227907)) (node (node (lf 86322065875085) (lf 125358687682646) (lf 86322065875085) (lf 86322065875085)) (lf 34638576148511) (lf 9445746397716005191888) (lf 3506491)) (node (lf 1351717) (lf 8560226109437932765320) (lf 136904835899593) (lf 3482023)))) (node (node (node (node (lf 4630618117) (lf 3539327) (lf 4630618117) (lf 4630618117)) (lf 125905424130181) (lf 5167947789) (lf 8389501029)) (node (node (lf 3288604689) (lf 102265856147496) (lf 3288604689) (lf 3288604689)) (lf 90673421238059478307602444) (lf 119311441748167) (lf 136905775456473)) (node (node (lf 1253401) (lf 1695811) (lf 1253401) (lf 1253401)) (lf 1531963) (lf 53332555767837) (lf 3293455)) (node (lf 14966595743) (lf 1859779) (lf 128108474179749) (lf 3490121))) (node (node (node (lf 1237127) (lf 1695879) (lf 1237127) (lf 1237127)) (lf 127004935774371) (lf 1712335) (lf 7449960551)) (node (node (lf 10403094675) (lf 13892943916) (lf 10403094675) (lf 10403094675)) (lf 12819243183) (lf 48934106505241) (lf 2072701)) (node (node (lf 101715094446217) (lf 13893173320) (lf 101715094446217) (lf 101715094446217)) (lf 8389107771) (lf 139103053717661) (lf 3277083)) (node (lf 6509830173) (lf 117111747289221) (lf 127008828350631) (lf 3539287))) (node (node (node (lf 110512261111941) (lf 100065759117336) (lf 110512261111941) (lf 110512261111941)) (lf 101716168335525) (lf 1008921229322190992) (lf 1657385143260479536)) (node (node (lf 83418980732527781374738436) (lf 14362001460) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 401449) (lf 136904298930391) (lf 7449862207)) (node (node (lf 120409073868947) (lf 15436734566) (lf 120409073868947) (lf 120409073868947)) (lf 138551150084252) (lf 53332690051153) (lf 3375405)) (node (lf 1008894837687255184) (lf 57729796874311) (lf 7047258153) (lf 3359079))) (node (node (node (lf 112710479093893) (lf 10469408796) (lf 112710479093893) (lf 112710479093893)) (lf 10994736874783114616866) (lf 117112149942421) (lf 1024085)) (node (node (lf 30238650343447) (lf 136351656640566) (lf 30238650343447) (lf 30238650343447)) (lf 105015777091751) (lf 1794139) (lf 3318163)) (node (node (lf 103914654638229) (lf 125359358771296) (lf 103914654638229) (lf 103914654638229)) (lf 105015911309487) (lf 15504023779) (lf 3375425)) (node (lf 29140078338083) (lf 876635) (lf 1049465172316979368) (lf 3375481))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19ec44d474190221d020ebc5770afa067c0eb4a9d8852109c36a4a9b848609ca54cca5d07252a5e3428946952b13e452b4a938d0a2622548c68712e12a3e53383f907f60ecc22f4a8d8d0a1a1c4b64a8b87aa1a3c2554a898cee238a543c67911b92a1633c896c95071ac4540c6890d160f6a53aca7514c929fe1858a7d8cce0cc253dc3b70b4d29e610a82e5047609c253bc23d061929d61fd83f90762117a539c01514e30e641cd83f894df08f41834a6d857e29ae0ce809694d31a242e14a67887e11041fd47438e1a1d0a3eec8110fb91cb6231848a8dff1bfc3964a6587f60fe421083c894c715bc383c7070fa12946338858314a21232509c9bd07211cee406873a8ec320443b047b38ade284c3d94a618d72297e31986d694bb0bcc4d2878094b713c4072814a94b319c42d349cb93961d02491c9230029295e37486b294ab13ec278897094a7210c4a8809694a3039400a4a4f88ca0322482c905106a00523a5c7ed0e9529362b2838a94971a242f586aa949328343e6470b8ede1c2c3de8549092d291e34584d90d5d291640a87ee9487048c3b4c769102a1cba520c645147f18fc51ec08708021c6440687a494770c2418681a7023528ce519876894730e842464a378ce211e42d34a3593820be2519c70f0efe0e32518c535091528be2758a28945b1ae4515c53f0db128a6299848a944f1a242f586ac944b08c44e142ef85de253434088d693870dbc4e1838a94471e1c3eac7d70fa92886351859f0919286e27986b0942720443e74a0988c212aa4f7c2df0715277632f86e10ecb28343f742ef85de235a2b2c9d70dc50bbe2b28867141e1d9433d894b0dd2251450489ef0d620bbc4ee49ef838a19ec4a582ef13dd27c62a489ea93df17ac2fc89491146190c16f86e30722275e4eb881293bb1594433867b12961ba44a281c50d0e2504507893f123a1a8c26c89dd128627bc4f3c5490f131e244f886e485df071434389410cf6252c1b0836f11e21a34185830901ee08a417786b1095e13644a18549092e1edc3dc870f0e0e1cbc3bf87cd1032048c2b686e105e2195c1c942ef8cf6252c2e685eb0bf22524451864305be16cc3ef870f0e9e1dfc12c82ef07251596507876513ce25142b2836111ae19ec343894b128213cc1b788f10d1a1ac4184830b0b9a17ac11481131292250c32185490dc2281c2d947e190061f822b2c9e70aca25124f3c6e9142515962b288d7141e1d9441d893f123a19ec343894b1282139c34584610d6217ac1ec89490956190c07b81130dc6279c47847718e1a1dc22b2ca0f1286152437288130e1e1dfc2b288d70cf61a1c4a5894109e6286c245853f110e287e1a28a1d837e0e3250dc83b123a03b407580e5002a221c2c18345037e0e3c16d82df117a228c319821d143317e42d24a178a3e28560df85688acb1594509c94b0cf6235a2b2c66b141e1d9446b8687128213cc2b285cd0d6128460df838e8acb19ac2a486e510321c1c3f087b910261c3c3f7877f09e61ac42f585f91292228c32182df134616cc33188f104520c3407b84970aca0e42507c9470d0a235a506c8151025282e16f839094131a24345868d1292250c478864309761524081836f13c7278c3714a078fc2200c40c4a058d7219ca3b2c76511ad2806500839294070e2c500c9bd0d2d27fe401880093fb119433949fb8afe17bc2e149f98342030c08c49f78a9227d638787b7092d27b6321865e936b06dc1c94765927e247433d86850d0e252c4a389410dd21a94353869d128a27744f688f1062a0c4c43388a3038a0b7c4da86cd0c5618cc31888bd082a0d0c10184630726122c3c0870581961c143b282f2936b20ec49f891d13ea19c42c085830afe26d44a486db0912122c3218337005e0ef41c98015082a1dfc05f870f0a26204c2a186e093eb20ec49f891d0b4a168c01883bd0ce61184232846308f6250c00a84150db615240f583370c2a0e4c31e87890dc227c6386881e93bb19b435a86b713b927b61b7868712821a144a3867b129627c4433831711460b7c4fa870f0efe0e441c581bf066e0d0c4f649f58ed2204c17b86e3045208c431e894913e715fc2e149f18d0e25041b781c513de1dfc387876910260be437280f70206150c4a18461095127be1c8838d05b60cdc1a289ed917a221c319853f0db527a62a489e893d70dbc4f4c1030dca279e17c89e590321dae401876a93bb1b0c4ee841493c7125c4f0c81913bf200c3dc49dd877a168a4edc4630ce527660e2839093af20543bf47678e1a1d9a4eac4610949274e0728465091527460ea8096939f021c02a871710161c42390c7950e07021c3818720939b01ec04b45238a4615a24e5c8110f01203e408880e93930c544e3c4f30d5d271640a87de93870bdc4e0c77f137f20543b449bd900226ee40187829373000c04386f5101a1c6237cc0030def1be437b49b78e1a1e224dac52b0a7610524d9c0f705f126c640887b2935f14a429b8414935b000c20086f70ffa1e9a4d5c5330da926a60ae8332934f1da417c49a590221d920e9c35106520aba0e5c1d30396025a208c4110029268e11885b2846708cc32285b29343041c2a58496933f1134290856e933b146c2a285689337266c25c84cd1285266e4ba84bd128926661db8488932f245c465899586760d8c4c9c2db0715) (q (ReplayFast.packedGroup 6 0x1e763fb87e28e471fdc3ce4505902a1412303c7eb0c0d1c7e3f486068a0b1f04282471b8f861412200c7ab0801029639180a4810f1c7c04347178e2e021a37ec71b010d000e37e80028e031c040014a758c12194a538ca7114e92ef62bf8bbc95830c445604b3b8bce2cea5b1c03716c5298e2f18a6296b30d245ac49a3888a268a0ccc093033129461cf8a5094cb29c453249cf806a273a5e3c4b51785269e29889a6935f0e7c4d74a8387362a0a288c4e30a212c7e3178b1e95df0e6c5774239807208e211ac039046908de01c8236875f0e541d745538876154a1d6c3950759015601a805487a700ec1e943d180760f421e7c03b079d115e21b8456821700dc0854109806e0422211c43f08452a061cd8a8087870e641e1406d807a01b2034c03d00d101ae01e806a88bb10fc22e445f887e117a22dc43f08b5046e01f811a823b00fc08e4119807e0462125c041049509260208248849b0104126455988861562236c39d08d90f161cc83c4878f0e641e34651888a1942329c4450ca5195622286548b170e7c2c5455b8886156a1edc39b07b50f5e1cd83d687b30e6c1ec472582f61c920d2c443034927e601f89f8978b1a3c1ea85c09787040c24b471d8e3a021a37ac6f500052f0602c826c977f1dd44088816977b1a443394bbb850a0aaa3bcc78b0ef11dce40a877294db02c45364bb98a86204a5dbc2e7012d2ed6141832e97671aec197473d850a07d237bc15500061bdc39e4bb1941a1ffa194c32905512ebe3498117061510be216842f055d2eb608984a69757025c5d4c03f00820c1a5d3c6710cde18525d2c3510aa31aec143832e8a9f15442a78a3c974718f42e544ad843a16aa253c4a70cd612b25d0c22905ed1fb634783d509591e36379878c8e3b1fb438e44238846117a5cfc20b118d2e764888549121d0f261cc83c89737043c2544b99822612a25cbc44508821722560c30b061204445604b958ba2178c4a44b938422080c4564b918082010c2e44b8f971e17a42eb88ae971f228c2ec8948971b044c0a64b8b8afe17025c4c0f70a8612a25c3c21f0b492e1610a828305512e0e14181f49703151424a4b7f80f6073c0c5478f8ffa1e3a400c80110061fca5bec4fb0bfa019c1fe47b98ba60f341f284950f6e1e5a383c5690e0e1ee25bdc4ab095a119c2ac4b79938a1d3a5bbc9b707191eb63d6840096eb1bb43574b738416177c12e4b7196420e4a5b7c6170db52db6335848896d714fc2454b698a6a13a42484a6b861a0c2c1648a6a94c7113c34b8a6310012d9e27d85fd00ce0fe25b2c4f50d652d8e07f80fb13712d8626f86ae96bf08f451d4b5d82060be239cc4cf167d1cce40187328e1b1c3439c4b5b85b6280238cc719010d1e6617989a50f312d6626882db16952d5e1e685b0938f0c5c4e349a78cde269a5aac66f0912050424749a78afa1084244470f8e1e040c4d34b538be21aaa5a8c08105611d5627d86ae8e131c243aa4b4f810e1ebc4058716969b090c1844b4b837e28025a4c9bb04b91d4e4018752968f288c2b74b4584ba0e444ddc9bb0ea52d0e22781c507d60e445a0c9bb0f352cfe227856e967b045418647b3867a1eca3d3c7a708011ece0db838c874f1ecc1d34b3b838a0b7c029825d02522ce63aa87f70e692cde08984aa966b131c0e28122874f130c1d3847496670d841844b3189ea2cbe2fb86aa965b1324029812896570c5427c86ae9653044c188830a964f17bc2d24b25847a0c22591c3bd0b511ea619d838a8df7100437d87a886eb08b41ba82f68e6f1f5c39b49af8cda16044d786d4964326ec3994b1f86a60a1c1584af98afe17bc57c49d1839a274258ec5e7089e0fa258dc11306192c662698696962f15fc34783d50bda171a288c6890be2144258ac23105ed2c4e01b803905f52c462f585c293870d0c4e14b0f8ce60cd423181a102c12c1e2958b06961b14cc27584909617190c2a48663092a1fbc3dbc8150f6d1c9605f850b8a160582378c5f9043e09ca06fc00301be1bc440587249613133434b4b0788c6123a582c57f076e17b42d34b03843e0f042d34b018aaa119c2524aff835a0e3257ec36f07152bee231848895f3085c2d2460f8c1e19ca57bc5810b452bd6076848c8f470ec424446f38de61e8c2004af38c8615243734af185c611543324aef87b617d41eb49a38c12194c16682c7065d14461ea8a8b0ce2171a0efc6430baa268a0ecc1d90112077a0d2c1a50a221562576c8e704162622575c2cb058209d2574c37905f12b9e56e809715cb05641c0833095bb0a0456e4ae38d0222ca570c3b70b452b7e321865c949f056c52747a58f4a100256ec37f065d2b6e33a88e895b31bbc36c4ad785060cca56ac0eb15a714fc230848a94ff05641c08a7e955b1524372419983322ab2568c67b10fd2ab61988333033a2ab2567c3550db1204e38788130dc92b36120837f060d2b2e1db8490959319c42454ac78cf62172562c67b150d2b0e1a183391171291613a81e904ed1f7e52287de9583090404b4ab989e62ae255fc68510e52af64c48abb8d0a239a55cc0eb02952ade34686b0956b1a1c340897295670d0c1a388cc95232a444734ab1951a2374557c68311c52ab616280969557085c1394a8380862a0a554c67b11612a9e2fb8aa58d0a22b2551c57f0b452a8631985a4953f) (ReplayFast.packedGroup 6 0x1ad435b8be4990718dc3178be4990308a40fb825897fb19945fe84550e31287619e8a1c98ff145c2b44035806e00d40934c7d886e10f433144198836106423a4a138bca0b7c509869698f70e741cf867298f310dc21d856c98ef011c010825c8e8f1bd43a34c7586c22fd2607c68f0bda303a1b2c2d106ca0e2a639c6330db5141602681c102510df62ae86ee814b070c05241978a2e151c2824193832e0df20c8c19103261b92638c43d08761b82052c04d05c211540524c6f8a9a0df25fec6650cbe11345fe437b86f6191c37147c1914a1f025b0c68b16c131b6343889a8e9718f42e142bd86c60e343bf89bf0ee6283457482f706420c8c63386e50dc603ec07f82bd03ce140c0aa82370e961cfa635c89b18d31a1c45347c18012004c00887c098cf0da45fa447185be0714238839298cb30743314c6389ea2fda630c6430dc1317e2b686570dcd317633185630dcd316e32086190cbd0df61be86e498b31f543ab43b3876617b42d149dd8baa190c4ee4c578c862fd462ac7650cbd314e022812898a31ad431586da989f0da43d44837801220da626c3690f65312e3bf8c49941a30b2623c4550ad91e365ff896c875b1e341d64c45845203dc1874b3b80122cea5cfc203173d310e0298b7298830d5c1f54c1f983e12aa61fc3cb0c7a170261ec77f141a1b9a5eac64317a930ee56188b91873080c54c4c3786e20dcc37e4c35921618cc36d866d0d6a1adc2d185a516c607dc1d98c33904a241a618c6310c562f92617c8df185b0da45564be591b62f92615c309061a069c614c0bd0235309e0e281b7111d30964798013001200443f54c2385be0714238839098431edc3974bd5889e198c3fd87f30ff21c345ea4c1f822e15642524c1d8faa1fe260dc57f0bd6169260cca0d17ea260260bc5f709c61ac2238c7870faa1e0c3cd873308e12c5e2f5857f17f2138c1ea8b170b8201041818247048a2a2c32984690822182460ac3bb0b45304e55688f6982317042e382cb0ca5303e1ea857f162e17041658653049218240f485a4981b1b84605c9e10929302628b851d0f59301e30b863d0cbd30161b48c03871630064eb8bf497ff15fc2f58aa097d711442248bea97fb19043c54bfb8afe1c8c3d586650cc6185c31e85a30b820e841e583e497f3138c5fbc5f10d612fd632186e297e71bf43c983d097e31e6c3f94bef89c62cba014c02903152d8e0048b6297b317c42e14aef80122bba5e4c96317b22f225f6c0870e3a1d7439f827f02aa0c925f5c5470a9a28f25f4c04d038604a25f3c0530bce09723d2c0090f492f96009801100121fa23d0c7590f412f8e17b89e50dc50fae48583ea97c3138c3554b4380a60b7c2f38b4297571e241c843eb97b22eaa1d4c5e7089e012c1d483ea97bf113451e4bdd80061d7413f4bdb96ba237a5ecc6d90dba1ad435b863700112f5e3448b5288e3071423847a58022004c3d24bd58f361f542384bd38a22235a5e8c671094911c626380530bce113c59683eb08e215ba5e7c6170cc92f364df8b148f530b543d44bcb941a1b8a5e4c6d90dba1ad435b863715dd2eae36c86dd0d6a1adc31b8b63802600444824b3b802600443e54a8f80a6133c58e4837802620da3e4c22d151d154e3e4855295df004c00887f48f631ec43e68ae788ea15bc1d0844707f92a3e1158b6295071dbc3de84989503150c3724a758d0622b2538c6890d1625e2531c5eb0afe24ee2d385a508520f0a49bcb21025124ce07b82290a2124be11682f6925701c422980a4924f0684061811c92470d4403d82a8923b19bc245413f84e204fc13742e585ce0b945d548ef8506085411e81f50cd20c34184811106fe025c03082e704d923561418bb3002522ee2a8801091431af428948858d7a057c2aa851290cb129c254868f07b121362c08672885f212c21782af0856123a425c42d0852123a41fc6bd107e0cc2424c15907020cb2423c66f0919210e43d820b112117162e286690b9120fe0af840e907725441418287001220de008881090530e642474827951e29c2412c4cf1675208e1a88ae683331334531408f811e066240ac4411505005642480148ffb21543fe47f790461fda3fac8510fe91fae41887ea8fd320b43f448119086248a3f1c8470fc51f5e42687d68f9720943e547c390961f0a3e0c8270f811e9641487a48efb20ec3be480d88822bba20ac83f08290e6e021839a90170b3453a480388822a021edc44107b50f5e22083d687b311041ec43d388720f4a1e8c43907a10f3e21c83ce87a70e5c1e943d1872e0f421e7c397079d105641b84148027004c20a400980121052008c0110829005649580148ffb24ec00a47f790ca00523fac93700291fae47780148fd3235400a47e3924e00523ebc93300291f2e44280148f8724bc00a47c1914200523d2c8bb00291df648e8014881f103c00a439b873600521cec39d00291016202801487330e6400a439f873e0052380c77d0e0110063e58400810f1f2c04340038f96000a3a4c7fd0e911d163fe87448e531ff439447278ffa1c9a3c9c7fd0f251e2e40687a48deb203437a477b901a1dea38ac80d0e291c5e40587168eb31e2c3ac47638f161d8a3cdc8030f351c7e408871e8e37204438d477590221dd2052c7d701491ef63eb87bc8f3f1f5c3cf46078fee181a3d5c7f70fe9))) (q (q (ReplayFast.packedGroup 6 0x71461d476f921e040c17d8d1d17861dbc66f4bc3921e040c3cc889f0b2e032c39b87bd024a2f0c02986e9120e13d435542fb8f32227c34686890d1623ac48a890f0206175411882fa9a3b33dc48b8d1d120e12bc08f8007001e165c690890d11a203c434086851232244c29f8583076e26642d184631a05348633f84c7096a2464488890f1a3f1ba465e4d1d89a6133c25f89171222243c65e86e91a37246434088d08f331e6468cccf7122d31d663a8a6e9a2f242c35b86b51a062c8c5b147998f3217e468247998f323412534c66903e21ac4137827309de02b403547998b2e032c3cc83170626234443088eb0d021a1c48c890d14d215fc48a87b9095e136427584ef121e24444838103079a071468ac123184212623dcc58119e6165c334857f122a160c33888350d56266424486e9120e0f641d0802f12220e7c26780bd09561ee2679c90b0a5633ca534c79911a20c4c4758d15043a29a268ac79911a21a0448c831311d616943198a6991722b0c16d836f13862934114863d0c8629a448a47998f32344a585c36f14991e663cc86ad0d16243c34688eb0d6612bc3348597019613ac24284f3160624442d38861042e040c5e189050f7e039c38688830372048a3ccc59711a21a043438919121a1ba44888d171a2a18cc3668d031172118c16d87990912169c25784ef09b215fc483890f122a113c1e685d316151e664888597074212141db86b1120e1a2434589150f32243a68bc0cb03ee00b410e821711722b0c48282db01ca21840e28a989a2b16942d58669090a1ac22cbc5971a27243434388d09a2328345564cc7879a331a4e0cb1513820e4266dc5d505be190c66d4d0f8f7a1f925eac5d505be07145ea437786de0dda686c44f0d16243c1e68b0a997726fc1b78b5c96e32dc465d4d098a661ba436c4b3984ba2ce40934d07983a19922cbc5971a0b244c34288d09687133c5a147238e461f4a677c2df17cd288667483928f3312dc3dc459799ee245c468868112321e641d083b7120e165c231852b145e122c25784d9144224543dcc90f1222113c5ce87b89443234434089190d6e1a242bf86728b2f1e641db8907077a0f041d088d10d02246467b8917121620d46818b630d6a16042cb866b08c2119423d890f07ae0e6436a86e9173a244425b844f0f7224542f58c1b03d2171a2cbc90b0f320ef45b1858111a21a0448c86b51a060edc4838cf7122e20d451785970b4a306c2fc83d9113e288428a84810a7e15ae4418911089e0b7c0df834507261dfc3c38a0d0faa33bc2b7856b096e150c252890e9443341c245459799ee245c4688681123228bc4858799077a2d8c35a8d03144214fc628848b0daa1a9c34d85969443167c0fb891112160ef45b1858111a21a0448c83b7120e220c51084f30902218462880d506b2209410e889e944307dc48881bf068a288444f821d11720b6c1c98a990efe0354506886119de0c5c3584a219222113c2f382df07261dfc3c18785141a1d4c3d58cef04b2198c114863d0c86170c48a479991a21a0448c8cf7122e242c5868b071222340c68285a90b4607dc2e685eb0bf217dc48a889f120e342429d853f16c6220c35a8d0d091a288425784f309b21b5c430890f066e014c06a83cd0f322c72686c44f106a1184232890f096e0f3468588b905ae2c2a685c21904421042684c48f092219bc683c6a30da93416583890b0ce21604679848e9a07242c315863116c532e61e68cb89a0326ec12d4cff8dda292a67ec57f0b8d33ee07b8cf98a8621925a4cb49072533de33d88d099eb13345a54cf38a762d8a5e1c90f173a2f0a678c4f10919165e33985970b321ab4368848e99df1a3434588eb173a0dbc372436d86da33b60d9838c99870cfc6614ceb871e1994674c7ab0f09339e19c88e899cb1a2c26c89d4926f036454c8393003224da670c2c319c1338e0ad833099c307bc1484cdf86de0be266ec9d718cd0f863bf87830f0a271439987ab0b6204a41f0866299b708c41b783910b661e743c24cd98a8606b42bd419582de05cc0ca80750e2a1c6266bc22916650bee32185b30fce1dc417d47218b6616c41178721079d335629a80eb0915334e2db879d0ed933462448ccf8916333601783c481a7011c069812899971a4c0898a0899930a3c0fa40fd820203f44dc4cc78bb608c42da87e70ee22c52662c3b70b4e19c42464cc3868e2342660c5490dc130fe3db8a0d092a30fc3704cbf8d12171c2e082cb8596092265ec68b09be1aaa65dc0d7036e2cb25b2c5f716c932e654182fa996f1d943314c178d16305a65ac437087231f45f883e8936b0b7c4da4a418cca197c22a844d148132ce46b85f111c932c61bc8377962a0d9e4f28bf4831f0d9c1c6818f064503fe07f8376995f05440c24cad85a20dc41c54cab8d22161c12285c29953150c2bc4ca78c7a09142e54ca586f21b8a651c2dd03820e4a63bcc77075d328616d8898993f013c09447c985ee1f2417c4c9d83821bf264dcc45024d32662c1839e992f160c2d4420d808e083412e41e384ba078c12d4c819902170a64ac23904b5324e34b8809136e313a622cc4504b50dde1bb82f8969f2d3c22b4c9192ce004c00480110ff9323e0e2838c991b19ec46e4c8b936e32261b482df06720e2a41bc951106d06d602681b50251321e11485b2990b) (ReplayFast.packedGroup 6 0x1d2437e4ccb87aa332a04dc09d013615b26aec77f191d356e26c86b09ab3118426c848a9aaf07141c94c578b9e315a4dcc653011601aa39ac9d7191d070e0e182e1024e19943d58734845b08b411589b897f31a245fc4cb9820612fc65c41df8dca206c3ce81de9aab04642b8848a9a9708c46a58bf49aa71c3440f4d518dca29242b44d4f88c213643458ce5141204640d4848b1a9b141c2ac4d4b93ca0bf262acc550dc51bd606880db0de935261a3848297c7171c2e082290c7a2f8a6a3c0eb092134be3458d2e9a8b17e43584c07980e170a6a1c6890bd61ac22a5c6431a5115162a585451479272634689c89a831a341898d3f8bf21ab2691c5df1a4534f61b88373147934ee2fe8d3989de1ac269bc6470c8228f269ac5850ca534ce1c68b21024d148e2fc821d04dd06e60dc85228b9317cc2e44d31859a0e0a697c4e31a5b17f43584d2788c226625f8c05108a6349c5f886629a57190c1b8822f1a532fd450385b6987f15fc61f4d278ba60f341f44d2589520c3416481ab0705348e10582589a43173c68ec6430b61346e3218b569a330b7c1c94d178dca278424d4d1386960e2a686c691048a0c3a682c3c30c62109c679c6db0cda169266dc5830b4e169431883c2996f113c2b64a4394860be208cc4ab094a06a405e811898771f643e889b717be0e4a61ac6e70eca1e62619ca0d17e9303611482db1385195e32b86e297ff20645564be18f7a125a5efc7530e6604a4176825c97ab0e4c5d7ca230ad92dee2538b7b03562eba4f1c309061a0d8407b89e2906b15fc204862b0e27306c41a85a280e71c5c389807297870e0c1854b538c662d4a5cec3710c8e0b4c65b86e696e3190c6604b6386de0bda5a9c21d18352cb61b882d307212c7607b814c8ef71184244434f8e321dec1a74a358fc220645fa4a25879a302a48bc5850ce5244e076848d004e052a487c52b09151b863f088190dc1242e1dc8af4920b11545ef49038976323c4fa877e906b00c41e148338d1217cc356456b8ad6198a3efca3507211ee651183908f43084454c4799889e179c3314751889e1d423b7c6230cbd1d5634484ef16a50fae1f588b88ea3130c2b74597862a1d522b5c7df0b61121e2d887e50f7a12521d3c0d70372147c1d344858d162f82241c2df144911f616f81b716e10bee67b891711a21a04343868512322434489848505f619b433885930b02165467986d50d46122217dc8d10d0a244c343890d0d02246467b89171206218417d8799113e165c23e81f70406345c45c86330b5211fc339447d91a21a144898cf7122e12142f588350bee0f644838687121a1a0448c8799113e165c24388b90c661d444198b9d06ae145423e8533090615aa3a8ccf7122e23443428913090a17dc48386811232240c4308799113e165c06586e91659121e67b891711a21a1448984850bee241c3cc889f120621842cb80cb05ae2f9c3a889a506860bca242c8d10d0a244c343890d0d02246467b89171206218417d8799113e1214681863308c61adc45c820305ae19cc34289130d0e243434089190f32227c481886119ee245c2bf87b9122a12bc26c84eb09de243c4888907079a014c5f387a116391216468868512261a1c48686811232240c4308cf7122e1e6444f8597019612140fb84870f7213ac2778c331221121e2cb84870d0e243434289130ede24140608681123233dc48b890310c20bec48585a30ce60ef435b86b516c5240e243859711a21a1c48680ed01ca2412242c8d10d0a244c340891919ee245c2cb85a50b5612143dc476f878200b42d544879a32121c68d46cb89d61aba243c76f090e241c2fb8d04890f121c37489110ede1a9434c844f0d9624542f58d048dbf133c36f46cb8f32227c16f876f0b9a190c33187ef138a28340ef85b30dc6335c47544879a261dbc2e6800f0f32227c2cb883511a21a1448985830bd617dc48a890712062f0c5ce847d090e14cc3658cf30b52244468588b90ce60b5c3458d0d096e243a5cec5f7120e17ac48a86d50cde345c321859f091212bc26c84eb121e2e741e68c0c97871dbc4688685122617dc4838799113e165c06586d30b36340c31984631172122410184f309d62184596c8251221240e419859d0c56345c67986d890671b5c36e86b519e51dbe3b788610b2e344c468868512261a0448c80eb11060d143cc889f19ee245c27982df10660c54475890314962454484c6431615240e3b7886119ee245c68984f30b2e03ac4418799113e2344340891910660c5447582df0d0a244c06586e9122206fc66d8c3b122a08645ff48338f32227c3588a570d1a1a2448888eb122a06fc66d476f9a32346c68e876f10661ba44888903038a1e6444f82df023e001c0078597019623440788685187614fc489835718691b7e0e282df00a6113c2f381290e6a1ccc3d587830fa2198c1c886df0ad9240e08f8007001e03cc2cb48338f32227c16f82fb0b2e032c3558cbd09b2138c488890d120e0714341844f17aa179c5968913122a2fec39a476f921e34740f08799113e165c0658833120624243b788eb17861ba44888b9d038a0b7c6208d210dc2207c4db870d072204a42828371008e03f2690c63d0c8632ac48a4c41892e30840914bc3823e0bec003800f0f32227c2cb80cb0d56234407880f30a7e13ac16f8c411222)) (q (ReplayFast.packedGroup 6 0x12242d4853d0c5a004a0bdce230506001c70183511b4e2d44244853d02f637dc0094b5185060d440068007078a10a4213842b16a20abc0f68a6d057e061c19581a30ce61a341c24e239c060d445da88d50d7214f424483bd1c43363c70fc8e91c3b1a144c54e1b8bbe179c4a34e19904a1a0442e88d70dbe226a412c8b310f220944a64e17930a385634088e09c270ec429e84889c230ee4077848c9c1f03540db8a989c1b139c27d83d69c1703f4091442d8dae10b436c40a9830a062405480829c130de417b4e078a5614ec6124e0586ae18cc35b86da9c070d440ae86bd15ad380627789989bff1ae462886db0c6230926fecbb1155937ee0ae81869bf301f41594df78d760cca6fac6bd02ba0cc25d9c60d176537ce03b818a973711a45cd4df18cfa2402395c71d0e56042a6f7c36f11f537b63c48c8e9bd72c5c4b642c5834e0c240fa82c5070537a66738c049bcf08240fd86f89707161c10a8b829b53122c6d48da68ed3049c3b482fc9bcb02ac1384de384521d2a6dac1ab0ab136060ae88a097e319c42d147e589621f920e1c04d0385183e344860e85c30b845f84a69800e29a2477c00d11dd34162f98d8082bf002c0af4a2988c228a2113c691044d33262c48cc898fb110422285c487c3174c1f041c388aa070a520cc7d14812c5e3488b1697e3179c5f849038a92240a534c1ed14d10eae1ca83aa97d710ec5f540c58d2203121e3cd05078d34de21e8d36920b10dc482454588761512116c039045903f601b80fc8a9f10ec2a7405f843e017a264c6711b690e9e26483a699b7001c66d4c1f8d26307a477c31111dd29ae6d28a6a9b030c4c6c04d7f8bde35fa5afc00d16bd346e2e78d1a977718b45dd415f8d7a057a5e0c2e7178137861898d769b3317ec6cc42278626089a59bc693166d172634485c8876715fc1d94c638d12318a259c4b3092d339e19f8ce6910b11a4442408f8112023a66ac4ed19a9360e3468d82967b1a4c59e4bef8d162fba3d2c8bf0f492bbe4b18aee95d701045754d718d7635c2406c0431019200e021880287b7010c1ed43d980860f625ddc2191775377e0f7824a9bbb175416f82589bb703dc02280cb029537660cd811c9baf02ac0364dd58cd217dc53d4a39819628e26e9c287066537461db848c904f0c5c2fe8067029e209c05983fa9b9f18bc36b4a3394660bda6e6cb21024532e61188cb89b970224030811d029937262938531002534561e684bf1a2933563358cd49b8f235c6d888de9b8b251c6d889769b131e0c1c8483f92e211844bd450d835614342ac415f82be003c0028413107e36241994dc3879a1edc24c4dc18cd2169202fc5fb0776017c6cb85aa9b7f090c34882ac9783086c5e04dbd8bf6168a67ec3b715ef17ec57b4a3b81de039c3f442ad8bde33f2149c29305591c4e6d28a3a8c1f15fc2e08c110812182438943d780860f5a139c60f00d609ca6ddc24106fe0c226dcc7d5196d36de2c3839e9b6b1224245802f017a0e7a6d9c549196d321e4e28c87061136c62e98643090d36be2c3823f0b85356e3458d5a96bf003c5af4dad8f6e12526c0c68d1b021ac24d6c4510ad90eae1d283ab1359069e18681a7061136ae43c834710b933ae0e2844f19d50fde58183c107ee16046d4c53d0a5a00226d3c48d0916109c1e24da5807e010418642e984de183c1744d0f9a1e12626d1c26f004a09d21fbcb0301de19c4247405f80be0eec1fb4da184860c326cfc447008a0fda08dc0c302350fc612185c307e20c226cec1e70469366e31982909b33017c10f82769b2f109422f4a5789ea295a62bc61f18ad0f2621483c89b2b0b6c46147e58a921f94321822913c5364e16d88c09b230b6c46347e58c86361c3f287e101ee2064185836115e5363e3408d8d8cfa238a6c5c5151aa136261628290849b29141264be18a3e35423f2c5490c86361c5f087e49b0f173c2d94d859b0a361c4b584bb12d1361e26384b512e936164368871096221ba6c1c6930a9225ea5dbc1c51ae5046e0d0811a972f03ac2788490809303640248128945313545144b91848a0c3259dc14900460532575c5bd07b10896002800f0449183e13780ad04e50fc618681a71a61089e1218aeb044e0c242f986b10c1e090c1668d350b8e010c1f8460f848617cc2e48b9107e30f5c27d8a3a844f2bac2f986b104862e5c002800b001e0c3418481a70c1e17242e183f10afe09cc13a8227057e2eda307c243018b0c24166830d018a34d4307865295d7090c59e85f30d62360459d8aeb0486128e69a84a30b8d360612184a30b9135fe2bf821f042e0e6c2e34b3b8be61ac41218b3b0947128c1864d7d92d635ee34388e0967700f412185f3172e17242e3866d0b0e0c341848c7b034e0b3402c809687e30fc41eb488991122cea063c6890afe17ac2e38c110b82091435d86090c2219cc60d85a3066a031c018839c9af30d1c4f74d778d1217cc3584487879a12dc2a4848699a3118426a853319a135d64b1862b0c622bba6b9c053099e04a26b8c6b90d7a32426b7c2c5059207d26b6cb1516ba21d26b3c0131acd11ae23580bf0a2535ae008800901e135a645b82031139359e0088009082a31ea28dc51b0a8e15a26b2c44f0acd358e089869309b628220b4c16902d615ba54dc3111535358617183928337053c0cd814a9abf) (ReplayFast.packedGroup 6 0x69400684890d4e1a8c2798a68801b0d8400683d91af2231c6c888e3130e25fc4a389f90686174c67584a509ce21ca006c00d000e003c2fe8b7d01e6062c0ee8a6d1bc9023e007808f1b5634ec697846c9b57352c2308d79118e36444718987128e0d0c32185d30cbe1fec4db838b06c22c946f74d798d0a1a0c46e4d3f8d0625ba352cd3f1185023e18983170d4a1a9c047846107b60fcc6a5c9f918ba34e269fcdb1117934e634288e498bb1a146e388e093f3261c6e2897e811f001c00780f308da062c0c4808f03ba06944fc80ab094e0ff41ec40a9854e0d5435c8007001e004c0ae852f06661b6c05481ef051207cc31c89ed13b60c5c079463b92ce0a9c47488cd05b61a144c58583042e17e42d285a7085218ec6648229047a270c48049ed842e17e4174469f842e286232ec62305b627b224fc5870d3e1a2411f85f318fa170c24f83130a122334474890105b60d0c31e8b0a8a131a242c386b90ce60d5435c8508893f1a242c3823f0be6171c2e18c7d001e315c32e86b906aa20543398e0d093e1c4c284c9a30a11315e6ad8d3907ad197611f86890b0e17cc2e389730cba1e843584c29834e36ec04b47a189ea137c1eb465d8d3e233416d86890b0e08fc2f985c7130a35dc7068879038a1bb469f88e913160d0c06e87a08c9f113c32e45098b0e19bc36d85090a82004c1478df70c2a193c197815907092f662f88bc4979725b406e88728fb72f2c3ed4b8589ea17c41fe4b238aca35e256fc691048a3434097830894f31a245ec4a45937e283466f88d597121b92412c2c10ca51d96346831516351bae3c187f318ba0e42153c06b06a2380c14182a7104a2ac2153ce0306a2020415388d48d3f08fc5c142a9953e22c2035c35100d62ed43368e0311aa1a84154406b8d3e1d9403586ea8d3f0a9c1a88e030506209434f480b8cf6238a34fc351145a38821fac5f11016170a0bec5350af101ae1a8806b09de05f4141866f065e0a9c701882505531d94710418787fa0fd42f883da82f711fc23d818a80d70a0c1a8800d00d613ac0bd86710cde0cbc19982a70346061c10a8b8505ce35bc04b418786a2380c141806b09d605ec337832f054e2094338853515be1d9434f82a9030d209610c86ad05610aa6141832f0666068c006855b055229b415f8579016a025a154c283055e0aa40f48848830f061c217caa51135061e1b08187131e19f44c3418785be061c4718c5711d1061e70e8c011af101ae56f87650d3e0a0c0068e0306a201ac07584f302f619c4337832f06660a9c0d18187015a0abc15486ad03d210ba2cec2df113510be27988490bfe0c0637686aa815b068c53682bf012e02b40a3814f0602249a0c3c2a706a22e144778e2280d70d44701806b11aa2ed433686a10d3e2b7c141832d023602043b28187085e1672350c2190c6a2c8a2cecc290b3a37bc1b78df08b3b1a843bf8a0d155a2912217cd0d061e07a415886ad1a95061e3b2806b06a22ed4141866f1c06235404082cf085e2e1415782a901961ab40fb832b030e2092195c2df1155061e16f867d115901ae1a882a7050629e415881ed043207dc035800d14da061c0d182bf012e0b9c19582cf15be1d9434f859c8c3f217446b8be71135167633983610dda30a43508e190efe032c506818b08ee1aac2e68aad12fa25dc30f859c9853261433e897e94f3003470186ad0c2e01ac1538a6d030e068c15f809705ce0b3c1b0876514f235b256fc46109b205f253cc6a10f0a1eac507844f12461992350c6a10721248e70d85dd1159061e1418e0306a2061c6fb853d00251ab63168ade8d4307146d5838a8b3b25d44be886f12861a8446f406b854e1a7c1418e0306a201ac35682af055216740f481ed0bfe248c009853d085229e4045808910921a7c337817d091e0e1426c86a918520c3253cc8490656061c0ce81dc909319cc4d1884892471aec30486731093172c23083d6854f0a0c0068e0306a2020403d80130b1237dc35d81a310460e146b782cd054e1852356c283001a380c1a88215170a248c04080130b1237dc6b7884880d70a0c00680071c060d443568215170a248c040806b002629e46fb88498346025a356c7650d3e0a0c00683510d5a21241bf8097124607a410c81ed0dda1aac26c83d70b8e352e5228d8f130a25345ddcdb1131d29164be867d12ed1ab63b283190d591d9670183510d7214fc36d86370c5e004a356c69f0dda1ab2350c34719d51a7e1418e0306a219ac333868d02fa0cbc19984eb09e613bc350869f0d360d840d18a2b1c462eec52287649a2f22ac45188a9113a22bc42c8549079a040c68b47658d161a243b289cc948b001c5228b85014e01aa5ddc2191776370456fc63500251d9670d8d4b0eca25f430f89768ecb352c4ba8a711286113c5fa876515bd352e6a58d6d92fe1a144704d4b8d121a342a48d4b11fa1b9440f87711ad9352e3468db110ce352c47849cd9156228c4548db1115d05f61418e0306a205ec709801311aa16246fb86bb034619cc34689cd1c4605f4157862f1c4138965fa88e49a97040c6a54c13982623e20bec17d02ee122a711c2bf0709369e6d385df0baa261a6d3c8ad0b9e22ba5a8cae3113527361db8b5082f70a0c0068e0306a2388c0bd82190b0635bc5a883bd002618b46fb82b1034627325a8c5830432)))) (q (q (q (ReplayFast.packedGroup 6 0x2202220c96f088225a2221c04314e511064a08deb11e910fe4608c7312d910d64b888950a7e264220dc569083615b2085c7290215109629f852b0a762222206c97d1ab225ca051c3690145102e2c3867107aa135c54589d5183e00fc28384c887930c4c41940dd866e0d1c1a283391322225451682fa81470ce41c6408d811a102a049c5e30d2d023634f8967087e110c04689570dd21c4c4a884eb08fd023634c808d12be0f244ad809310d602542824093811a257c20688f30ec612ec0818092812b17cc34483171435024e046895f081a1a6422084450b9208a43b1870b164502363b18699088210fc6d8893f0bfa109443581c5011a12ec4a884ef07f6254c02288f302060dbc0938d5315e502363b18db1127e109443581c50c861524046891f107a10d42588ab7012a2bcc049881f103a206c30b89b70f7a1f543ce8391165a125c2b685690146196c08085170dfa24143a486071b3a16ca04ac7631b6224fc212886b156e23cc3468699062612c40e2854906c20c2c07b8c4101ba236a049c7631b6224fc212886b156e23cc3468699062612c40e285490d3e259c04a809315e6207c40e89b70f7a1f541c684970ad20cdc07b85150db61ae45e14ab78a920dbc5e389e115e5254e1898ab6884b1a642fe84fb08491d8e3b189528c7718ec1c847638882110c672876296472d8c4794a7d89f229a637486ae94cf0d4c36d496386c60e2a484c6ef0dad22fe0df8198914b1a4c59448278686264a3f2c1c71ac11f6e00c89ce8dd71c043ca469d920a15b234cc08d114910c61e68494881b023445282430be631f2205c9630cf6236a046c8db011a19ec4b1408d91b6023421888f2811b236c2208443011a33943ed408d811a254a201c6b90db509ce0e282df0bce014c61d8cb6811b236c13986eb049e1104046843f0792257c206840312ae36c434e840b127d100e46d84030dd21a62206c4030fca255c37484eb08191f9646d8db1127e13bc3edc68712a11bae37584f30ec72544389c68711b51bae18a868d11b6100c34f89670dd21ac44ab869d04e51a7e34088da8d3b0f242fb895f1b6224fa34cc68112cd1886232839c8b2f0b7c602447990321baa201c40311b510364a8867f12cd102e1f98a67077601a2201c2df08061884321840b1646259c0f688bf08f20ce4206447985be190c0f688bf1646259c2018c05081b0bec6b8869c8817188432185d50b5a10c4479868d05be093c2058095081a100c1b0836905f61a044b38d7108f2377c184831510d6165c32f86170dae0cdc1a98355117e22241018e0e8b2f10c4479868d06c20da417d8095049e18842d6868112ce11e46ef8309062a21ac13c84031ae20dcc1b885d505be20f421a87fb0ec61d6434c8597008e1a7445f834304060a6434d8e0f00e51a761a986d70c6609ca34dc3430c520a6a2cbc68d009a01444358597127d1a6616f8b7304ba256c10188bf06a6297a31dcce90cc518864af8273079317ac1e444a58c421eb2218c24f05ea12944af84310bd609ca282c68312a112961b782df0816103420185d5090632c43218d49162a0cdc1a282fb12ce35c43b5888901e620643758956894308a4680449f86c6287223fc5330aed11e635c840b012a024c197833506aa0584061800f04960c3a218c441012a111434485c118fa161c124442580ce299a1e4c441088a1a245c5429b85aa080c14d426f862609ba174c5051c1505d62a0852f002502a631d86b906aa03cc24f800d0d1a1a2c0548093012a236c4af895711e6254c1c2836f15e62ed440f88bf136e0b6c1a18afc81530034346866b0cd205d4054821702f635bc318862b070a004c0d5852f1b0105d615383550d7229f4197815d03d607bc1478289002610b434e869905d102a6153800d10061a2c346866b0cd21ae41aa80f3000e0d8405486db0db2185c34c869b079212241d084290c720a3c6fb8159070a35bc0fb81751a72190c2e787db0b210f261e489f918ba34fa1e4c3c907e629940578d96815314fc558400d8d720d5400686db0a8205ec21280a90b120a3c30a808f065d109646d82738d0a256a0bdc5830d3d003635c835501e60034201840d01260254205895f02f614fc366895104e60e146a0868312b509ce0bb86b9001e2ed4197863903e617e466d867317de11b20bdc6430d720d54079895711b6102c04a8093081a100c36c817b184a0e141b78bb5117e0b6c0f6c343149905ee201840d02ee110404a8443000e0c4c11e817b050618cc0fa895b0ce207b44a98db10fca24fc69d895083db0c4c25287651a5e1a8c139417b847a0c4c4f6863882ef085c10a863881e71ba429c86d8811f0b3432a400d8d720d5400680a9051e0cbc1b085890ce6104c153800f0c2e18ac047846d01e635e40bac8c71b22238c4c388fb06862422079c313047a0c343b28d2f094235e435885cd118e3644471897f128e21cc1a18cea811f0034054862b051e0d546fb81590d720cbc2c4867308260a9c003800f0a7e1184515808f0106029c0ba817701160e14189823d0e2613cc0a7408f88c20f6c30b808f1b2e116c03280b30bfa13bc0bd83f8811f11841ed82a7000e023c1e2847f02f611e42fe83fb104e01940ee400d854e0d5435c8407085a150437486db0c2e18c42188429084a023c33981f103da07cc197833302b2) (ReplayFast.packedGroup 6 0x26f419b8e7d1136235c43f85e9037e1a5c67a880905aa26dc45a838d06a631261b488d0937b28b40a084af189219ec44d88d711a221fc2f483690d2e26f450e4c49945a050434886b90cf621fc34a8c9318922372649c8d7037e147c0cc42d18dfa30dc168839098932b6423bc52b0a7611dc48b8673082a00240098011073d2b6e33d8ada923325f46168918945b28b40a08e7d15b52d5603e8810945b05042578a2d06ae0d5433d889b11ae234445a85e9192522e64618c2d117128b673d8141095e28b473e889b11ae234446e85e909b61a5c46f8c490ffd01fe29f80eb03161ad435b807f16aa371421583c4945b39ec0a086951cfa28b446e4e7d8cf6050227eca2d09f939ee33c81409cf319ec3f4434b956623a41a588b49cef226c1a388b295871bbc36e433b9586234419d88b480ff1adc35a80090a8201fc0c54e67836615a269accc31c4e23a244fc89f1135340e6188c891a05015e1c086b9012e015c0538e6718f505063488141048634d44738e7709b613c41eb82ad152539de69a8a909cdf171c2e28585104934d618882430d2238342f98d34828339bc0a04e75837e2e4253ac60f14e939ce34089849ce31a1c4b54e6f89e6383427d8e6d8c1e2ac2734cc2d1917322c40f4e5f826a397a657c0e301d21ff20a0ce63095e239c4c188b112f60504736889515221a042788991129632bc46583531cd139b64bd88e71cda0bec616881f136e38ac7354e6d86aa39ae34089908283260c731897b0a92239c45884af028222541a281bf152213c45c8894a9cd30bec71fc3691b73312c50e4caf837e0d142a482d51c7d2e4668c8db90f0d0506657814102622e42657c8e71306398c4bd868113222a4429f8a2d05f60ce41b48c2d103e26dc3bc80a3064606b46574a2d8dde28b2733c15b0301399617d8369185a1d963b2881e9cc7139c26d8a9097231a4407180e917221fd261cc2d51871091e348824706fe0c3a730c6ef14bd050e0a18e5f839e2742591c469022a2c8c06449178d6a245a721c5871c8539760ad80c89cb7044c26d8d6312260e6a728c0090026394272cc4610952150c24585150ad122ee20a88ba961317a45844e578622090c1834af587822bd272ac3c11ca708842d44aa1843a2a82728c0110fed0dae1b582d307151f0e004801100261f0a727c62f16f539361a986d68e130b7c2f387090f5609646f18e369c9718f471b4e4986220c326a3c53f1a8d391e2988aee9c8b18cc2d44e43848a171a720c4f11b212aae11e8aaa80ef087c03b803283b7022c0ed4e3f996e288c1c94e3d9c7a12c426189429c7b25a425b894080c7018c71c4e3b80c6025a71cc1cf029d38de16f87989c6b139c1ea85110b8a171c08781370b0a161c53983fb07f2194c1da8e338116117a6d0c3111b412cee02d8b3b029629b4016826c9c6317cc2fe83d89a6b171c2e28309059a34d2717c6b50d6e3712716c36905f5298619b83430672232c53082fa9c570d541ab82fb189e232a2dec5bd1ab51d964db89ee8b7b358c2de87648dd70cdc1a283430672223446182fb01d614fc5bf86b91b4a1baa61dc461187538a62a08402901b172c40685c29787149c5e14e27868e389a441c3450672220a713c3391231243619c890c9c4714bc2a08aee9c3318ac2d44e138482025a705c3550661380e23084d71c2537de2348672978714c426a8bc3001200441cd89d49be313546e2877a9bd7002400880130fc5379623086729b9f004400480130029372600482229b8b0f041de8db5882a004400983989b57160c3394635877a18d42d54d278a5635d21dfc53d077d137626e85331a4d08e63a682389b3b0b7c6ce4da98772124244fc339113d11fe35f8345086a11fa6cec5e5140136462f6857f15c235d4231852b133135be01f8043095535ae36c862f1acf14bc41b4d618afe08742d34d5385b6355a6a4c2ff0b8d34fe1ab8a5e9a73269c3e04d018a6624fa5d7c1c5175e0e3266dcb93173e226223dc67108f616a2666c49118fb166c36a4bf1876e2fc47004c3b86ae14fc36d802f091218dc1e24c298a6a05d6230886a811b02340ba4509811a14225e4c08d18512f1e0468da88d5b023435640ad811a02b25e1c08d1b910a9e04682a680d702340354b8b811a35aa5bdc08d1acd0fde04683f6958302345bd4009811a0022008c08d00210b9604682e491df02344774013811a004a536c08d14d929ae0468ac093a3023453549af811a26ba411c08d13a11bae0468822812f023404b41cb811a072a1e9c6eb07a52df61a389009647069425443bf81de0efc2484ab7868a0d1c44b40f38db210b436b80f30a522224317887c917702342a888bb001231ea54ec53f084a0a1c43e4967804612424afc57f077a19cc35d86bd15dd144e23386b70a25256e1aa8a2c805f1224017848a92af1ae4339857f0b0a161c4a88489091600bc3fa83c5022a101c2548db5061d2546295853b15dd24fe244848b153a3332251c243062634142f98dbb0945247e2bf8c51182123ce05780b504e9236e2f985eb115920ce20583d5106521ae26b8998907b1ad435b8aee9067282418185c68ec701042e347138406232234fc4671b011a665e485370a522bbc35a8dce8cb71364180460f8bd6183a282c3bb073111fe19b833906860bec46586b918e5111648088f50a7e)) (q (ReplayFast.packedGroup 6 0x1a4c23086730b062a22021c67b1136176402180f70226237c2a484b90d2e27d43ff404395b619ec44d85d91d3223742d680050d72010c46f84b90d2e202474a8139136e21fc45a81bf06922f02021c69316462824230867300860f64254848b091a141c29d83b9073216245f2413986a6201c3ea8e990b5a3a442a48141027215447498a15028b1094445414186c237f209cc6b906a6092a09ac54718fd04c650386e680ff0d0c5e040058dfa00142798d7c801b12643dd879d0017174c68e40058dfa1a3403f8311028200140988a7709e6384c27984fb09ce12bc005800d028a055a006c0e901c62b32005c4e71d45001600286fd09e601fc0a0800b1c2613cc27d84e7095e055c0a281390222043427d868d09ce1a5418884af1d2e250c44681bf0a3e00340ac8b250fc60afc13b82cf0ba6113c3218c65167d00362798c5c8017001409a8111021a00fc07b86fd09e613ec34684e700fe0c440a084af001625bc4a4897919ee152424b87b713be1f3440c8c2d05f636ec1aa80971aca003428a8df30fad002e00286fd09e613ec03f800b14c213ec6d8868711ad002e09c8111021a13ec34684e70622002c0ac8b250fc6250c3468311061208a415f826504ed0afe10f8a5484cb0b3c2e9844f0c86198c3f789c50b65056601f830504ea0afc04b82e714aa27b437887e2801717e452a40058dfa13cc34684e700fe0c440a084af02b20c2c1b08005001625bc4bc8be11125098627e82fa801712bc27384fb09e60014005815791be235c46e887f0a923a02005c4f309f6139c34a800b028b1a1c530400b8d0e3a5a002c3110d1a0c34120800b000a13cc27d8e9d14fe025c0a2815704c20994064867112762ac20acc07f06221bf43468a7709e63a9402d81589d4b1fa434388109d471a5474b83838d0e237a0edc19d03b60e0a74fc33d067221fa0acc07f062205140ac86fd0d1a29dc27984e7095e3694185836114da3a7c3f188110f962f862a48be09d3f13cc74f8c5d04ed3a7e279821f1561397e46f83451119056637e84f302820564709c8e50d0e25ba0acc6fd00fe1a340ac82fb062229dc27d84e7095e384c02d87e309fa1df2709c07f06221bf43468e5f028931762fc8ab0959b36c43be4a5598ba25da0acc3111d3a2b340ac83811b4a025a37eca5500ef1bf44c1405f877601dc02f401581d2005253fce9d14fd0056071801494ff072404b4a559d3229fc4b884db1d2e05044c68a55181736c44a544fd8a9213f23dfc549079a302c2a483cd092a06fc2a487bf0f6e26dc3e6838d1926146c0de841b06e228f43248cc094ff3a7c56d4307941a31820acc3111d3a29bc5d483071c260c2c0e4815914fe199c0a2833506a2016c2088ce09d43371c4724e9f9d323a7c2788c8c9d3f3a6474f85490cf6237426d88de9d3f3a640a084af0cf620ac46988d911ca235c46e85d709b6237c74f83cd090e3a5460584950c92193443f86e50f6e06fc1b987cd0836146c0de8a3c942b145450a4e9f91ae234446f84fd879a13f2414c39d10513a7603081cf0289384e5d48e13060d3a6e32186e69d3311bc33c8a909d030f340df851f0e0e2fca5f0c1bf17c113f66058c2c80ff01fc27e88e11d02260a744c32b18093a062798e7089fb01fc0a084fd11ce239427384fb1b8d13f603f814109fa1a1c74084f315693a0652a89711296263426d8e659b6225ea67bc67f131d13f603f814109fa22c427384fb139913f603f814109fa1a1c52a8e631cca139c2798cf71d2d393635c8e4c9ccb0d140df8a55095e25c44a584db12f615245c849d793ae028a731c89509e6222a27ec07f02823a2473186871d2e399452a8e8106aa13f274bc97b09e625a26efc32f06120b0e1618dde9cc701fc7314e8982821eb43438e8189e6139c52a896919ef25bc530cdb112811eb63778a61152512ce143861480ff01fc56d449b872e2fcc492407f8dfa2a7c03f811301ee0504257867b11ca237c2ec85490d2e1ffc3db849b09660f3446e84f111ad01fe03f86fc84973a24125407f80fe3a040a084af158a13c45c786970ffe201c3db87d51d2215245bf8dfd06e60dc433d88d311b2239446b887f090e0f340de81bf0c922e04381841b0f592d2e1a482d516952dfe01b803b093522e633d88e4828719e44b4407f9d021a540a084af158a13c45c7869700fe2a7c40489b70ffe283434a8e95117101fe29f80eb09e20d5c5bf8e930286062c03e806d028a01fc56c48b999ee22e274ac53f0d720d5456c429b86860a6a749c66715b13a4633d88de99ef313c67b4e8f86fe0c1c161832e9c7700f471d47258e4a2b62746c67b11693a2e3198c969d130c3c0f7832e9d0b06fc50e838d1107220c4684b8397063a1445a8e87869221fa742ce7f068a21f2741c52f03093a0626d8ac49cff0d0c16a838a84970c3c19782c3049539f6166880c9cf72ab44bb4bc185aa0e4a5c1c38b071a0b540df887c82cb05941914a878faa2cfa4dec31104861a441a28343110621f41868b831b4a2f240868bc10f9505060a089bd04861a4473e8e7b09b62a1a73dca8709e226b61eb82ad151106f60de89ac937b05044de86fd8cf623820d7c1af03761bf2676c35318e526f60a089bd09e239f45434c9386e633b25f9c549092910e621c8bf2945b0d8450949bd82822b6c5168141095e) (ReplayFast.packedGroup 6 0xafc002828311361a3418a8a1b154e273215fc00500861abc141868d062a286c2e682bf0b5a350c37588df196616744718549096e113c1838883103a206c3ea87ab196e19940df86170c4621fc1f788b4860f16b43468315143632cc227828311be12dc6a188e30b9a1ae4183887f037e32dc3e987ab1c6e199431e86170c4622d41a984030a5614ec5f2858509651bae0028043062a1abc14182bf1a861eb417d83690dd6166a3d6c0430d5e001414182bf000a010c1838283062a350c3468a1b0be2166c2a482df0f5a1a144a38891096e244a183c355060d1eb618a8d43066e0d1453083078d1a0c546d286b9143617c46a180eb0a7e351c572848b1592100c3d68463085221241e283051766002215fc68d062a286c15f88e511be16746e385490bee238c18382fb11060da440f89dd136e185c31188b507de21fc74f8a10860f1a3418a8a1b11ca371c2fb88e30c86167446f85cd0d7228b443f81bf060e2b043bf87ef071e197c1b086231bbe2b5e1a988b49583190c4e28a0d1b0e335c5794307862a1a344728dc7145a21fc35c8a1b0bee238c321859d11be20b42e683370692377c45a836106fe0e045798e3b10361e743d58d870cbe198c1148617088e0c3436d8187021a142c1dc8ad707310afe15f82fb06d20ce4375859712f10afe346831514360afc2fb859b0a9228b45608685130e0c1c4484ac1868a29863428890945b369435c80eb06aa2b940318ddf06fe025a2cdc68512ed0afe4e4868d062a286c2ff82bf0b3639a417d46eb99162ab21f7c0eb07dd166e2a486b90dd6166c17784b71b6239d44494913889e06fc5ea459b8d720d542cd46eb866e0d142cd85bd912636c4443459b8a7e351c2cd86da857f1a3418a89790dd6250c16f85970c860bec71b86b90ff626dc4f7839306c206fc6ef835511190a0e18a811308c216f415f891301ca07c414146af800a010c18a86af1a862ac24f6c5f10d1a0c54002811313222bac18646af93da384c34683150d5e1ac455885f705de371c3438a159b6225a24fac3390b2d27b634683150d6226441ec85f715612646346831512af044c560405786ae1ae41538ae515ba36946ef8097039e015c0a7491581960bca021c04300ed20fe33d89828b6709e40fa415981d60d5c29f891d15b1010e0218159131a1a44458800511ce245423785b3112a06fc340899112ae0bec1b480a30efe283461686e512f620fc2a18b9892af11bc34889ed12f620fc0898a09199628142df895693db239c1a281bf0a921a144c48d91129612dc5c845b388de239c002816313da0bec2d98e6a93db3a54735491582b22a4237ec3430406297473f4159953e2b6c37e8159008619e464680eb01da039456881bf117219ec3f488df15be12e451647898c7a1b9a37ec159008600143498113158a03ac07680e5141211841cd84a90a861bf448a8ad10f123a1248ac36106d22b7c48a46fd940a161c45c4159953e1bf40ac804313da2b6c33c8c8d161219ec33b88e51106235c471881f076e15fc2f689b7160e340c2d149ed8dfa0564021800511722b6c0898693161219e46468ad308c2332c56884a9120e06fc27e854306d21e241c646fd901226dc0ac86fd02c638b474246fd8ffe28340ac8ad10dfa19ec441cc2f11a11bf656d800515aa2b12262c6ef1a7d056602180050dfa056433d88e50cf2237458488d71996220c46f4159837e001440387d515b61ae4262854909720562262c8070faa06fc33d88e511be1a4408984c511ba282472c83d5099a235a262c8070faa06fc2628a170a3e150c3f68b3f11ad220e25c87d78bca1a5a37ec6fd15a1051623781448dfb2b6c74a8ac4828b245c0a2848a833f069428683308087010c03b41398836267451e4043833e00143dd8043027222c417d83690dfa03ac44a82831b7225ea37ec0050b5a11bc37e86f08273010c3dd819f000a0a0c09c44fd867a220a141c69302261184692830a827319ec46f88d10fae226a021c7bb008603ac07680e5027222c414188e683e31ae4349811308c20c346d28c7b03e22812021c0430de200140cf8725008613f249dc26511a11f5e2ec82648f7f19ec73547bb9d3232344b847ad8296052474780ab012d1c9634981130296052405589d087df14fc1ab891d0db5067e74c800507de22c44b8819f05f60da4392812f01d62254742877f141a30b4372897b107e150c6c184a88e4b239c2d680051cd61bf617d836912e2239c2d981631d0a1dfc5068c2d057e25ea2d9c971112a2b54734897a833f3a641f7897111ce22c40cf80eb01da0394141c8950fea06fc1a28e6b11ce032c61c88cb05061ae41a98bb506660e04392419f87de067c08985b2833f3a641f78971000a067c2d9c5b30de3264434088e68b670fbc27ec97b0a923a644b888e711621eb474a8895060f06fc68c83070efd126625b87be833f16b40cf43ef9d32001409c83ef025e19ec44d88dd11a21764075836904ca21fc46f8e850d2611843bf8bb909510fbe09c8e990b5a001433d889b11ba23442ec826511be0afe089819e84cb12e46168bb10d2d067e3498a0908c20f64254848b091a141c1f78559033e051a09cce990cf6226c46e804301d603b4072887f0fd22b6c0df85d90d7204e446f854909721a5c40387d502b315a428a8d9d02830cdc56c41398d72))) (q (q (ReplayFast.packedGroup 6 0x235c4d4c4c3060d1bae1b781de860f0dbc2f387b9089e30d40d981c7173a19043818c09060e35920c0c6b906aa038c0ad8ce306660a1c14086eb03020614040852f002120364f086e68f5b2034422446d82b6374c00841ef8a1219cc53c846d03de26a2110c6b906aa31cc297854100fa088458f800885fb001417e88f487071a2c5fc85f11c690c1e40987cc85fb00143d642d98a920c1a154c1c705b20e420cfc9bf13661fb204ec7ed033e2a2a046c09d0add0056071801480ef0e0c2798077070613cc1548005095e0e0c27984db09e2023423789e313ee06fc17e89f9095e06fc1b78a0b8a921ee616f87b9196d27e61b781bf095e284c4bd42fd85fa252a4fbc8ff13db19ec46749e39102398c43d888d110e0dbc6fe8b0883770b740dd839093bf06fc50549bd9742170a17ec36f1425099601b803905f90236046838309e601da046c383011a13cc13289ad95b6239a132c4f30f7d02361c184f305520e0c27984f101d614fc4d68355011a26f433d88d711a217a413249bd86aa0bec6258e2a811b136c279808c935b266c4d080f581ea238a4d0c67b1525266e56c8c510cde1adc6e2848e93231ae456c402b80560f121c1cd7d0f76383427d84e70706229c53a89cc87071eec002838292af2444489cab511b9244634388db8cfe23a2405c6890bd616121c1c80b1c1a13ec273836f095e0e0c46e8921129e25a44a08cc712de183c70d896d05be2ffc10587530ed6277c12e89a100a2012c13a438386de0e0c34388d7198e229673688e4901b00dc3858b12901723d43d6c687119d005608780148dd706741c246a5971e26342ed894a878708841e1464d85aa344a324c15d1d050b2e2e385c103d20b2a2ccce4d0d7218dc6b545858afe32fc2e3800703d2298a221c44311ed14163198e4c888723f46d888f084eb0bdc17c81050459098611485c4819319bc064405f86de017a0d3c36f06d223aa02fcbcd0ffd00562348e5c800b001400a805f1bc2069c47083110d1a351402b41a7834e0054188805f0d1a00142218d2d1d41069e00a831100be1a340028d4504c234ec0d3827488870c4434689911c621ac213ac68513f10986002801500be0c4434681db9a8a2ac202fc05f00ed069e188869302261c942308a7701ca396a02fc05f0de2017c56d40c194b603b41cd405f83b6001400a805f06221a446d280c1034e239c4bd8895137a06fc5488261096e252c7208a9284c325ec2a486910486392407b831113ee1dfc3e683090ad2145434882431c9204441888361071e0b3c1308061025a025c5648e7c84c3090c13a85f5196e252a0f8c2430d2217bc6bf8a9a834f001400a83110d223694060867b04861a44188830d034e0c2408681f100b601843f480970b0e39f20f8c3110d22090c186810d135a17d454d8d7f1511076e002801500be0c443488da50182090c35f816303b639244bd80f7021a04440f88971086a03ac74a8ac9101a34c418441f18a92090c34883110962125c4ef8819185a0bec5e489e300c2073c31e814f101a03a46db41db84861a441888ac501d614fc564880d034e0c24166809700c238e2060c2430d220c440898957167a395c53b8b3b0735017e02f8abb0cee017e02f869307b6005400280c1131a26244bd8a911b62252c09cc06703790306060805f0d260f6c00a8005158a04e4033880b037b0edc2fd83f882731a4c33d813911bd030602f866b000a050c6bc805f0d260f6c00a8311000a03040338443037a00143358143158906f642889890bf60fe455585048183001402f866b02861a4c56280c0828703ac5b5405f80be1a1407ac67711cd03064c68e651295017e00a83111b4a001402f81bd01820f6c0a18067062217ec55583fb07f20eec539810d029a02cc4e840c180ce0c4400281130e4a29dc0608989150a044c2308a5b1cb503061888067022605346d28b2903b629b40608d9914b607c2060c5fb0622019c089814d0d7222944e88a6d0166366413b83fd01ea16640608672837b0054188800507b2255c046826102731524473882b11a6236447288d710fe266c2eb83cd144a06fc2438dad0c9219343e686e5037a0dcc09c42618cf6302c4c6408d9d2225ea02fc01506223694002808d02860c4403384430bf62aac539826101d20f6c02f4443821a038c0a542618e4a255c07480e308850236046814390162622046c005002a0c441ec89570dde0234075853f1a8e122c48e84630daa18ac6e2408d8dde02340a186b906aa1b6436b852f172a35d20a1ce13028638f4562826112950a0e48e8ccc811b050c70986ef011a36c44a58265120d023635c835515b210b436b852f0c56023400480111599050e0a1897a80871a944644015802a010c3468315000a2dd200ac28300861a3418a80050d62238400a85f700ad005614188e10086001418a858512ea00546a180578d0a25fa00ac94511561a3418a82df0d6217344c085ff0c860f3400a859712221a1c4b58057118a1abe10181ed06c20c241148ddd16f216da02bc6b906a618cc6398add0a5614ec32a8dcf050e160430a4015868a223c19c83431222231402b82a700291616021868d062a0014358899113da0f62183c4b1142d0a0e02186af13920a0c37642bf8cde1aec5e342838d5e0afc44d828300861a3418a8a1b0d0a236a141c0430d5e) (ReplayFast.packedGroup 6 0x212200ec0e900be00a403b8005088a007417d83c30f971dfc644401d86de00741e1877f1cfe2e0c50f87ca87871a141b789bf141a2d8c58a8aad0dc608a44bc897714e20f0a3e5c88d0a921bac4498689053e1c243eb848b005e03943e547d7853e0d9e48b8424853f0d4c35c846308ca037c54e82870db618dc44440df865e0d9c199401d8d720dbc237811f02c6050c6a3853f06aa118c36d86170852060434287a905aa080c73f83430dfa270c3bf8781007208ac4df8a0d0ec2337c556829f0172249400e80de8f531e9462888c68303351c35c83550a7e1b6c214814308c606043178414888b03a4014805f00ee00142228361034e1ea444081bf068a1f5c47e82df0d0a23ec23c85eb149615fc1eb8a7b15c20edc0fb86cd0fdb12440658a988faf06fc1a28d190efe28345b888f68f531ae441881431a8e14fc0c0835508c61b6c6ff8bb30f2710a431c444591ee1afc23787d7116e1e4c47e86890f52220422280eb02860fbc48e84630c6e393a3d4c7a9143d06060a183ef00d60604231839d0c6e18bc00447938f2627d417d47d79cfe1ea63bf8a0d18251e4e2a4883104ea36c40df88f11102050c6a3806b03020ee41ce40e9805201dc56a805f0d16118400280e9119e0dbc2b1877f137e28345e688e50f26356401780e50fd21c2417d88d515d11e4e23085bb8a5614ec48b8be48ac721fc0df85ba81d300a403b805f0d161184002856306de03a43cf877f143e1e4c64482fa8f3f0dbc522479395aa1a2c23088930e121e4c07280ed0f951e4e230868b02891c262c38a048ac72b54345846111021a1447d8af50e12069c2b1877f141a1b8c372863d0a8612a45cd87eb0b062fd447e8d430bd6292c09785c31ab207a436685a48edb17dc57047098d721a2c2308af50e12381c6ac80e51b561faa384c6b9109915860df834d0719017e2b0889b0ac2239c3b6805f0ac20dbc46f84b90e122ab23b6c561000a233a384c81913fe1f5a02fc05f0ac226b22c2c9bf141a0be4168ccfb0dc906ee4d98a8a80bf158444d802900ee2b542498561000a239c33b88cf06de017c2c288e30e122c24390405f86de08c42ec805f162a2c24568876d137e1dac0df879d0efe20642da81bb18e21b9401d83cf0a9a1e4c168472191ca303c46b4709837e20244db85bb8b3a0e422c2cad510fd158e0d38a1d11d515863df8aa90ac200a403b89a108de0014284836f0cf611fc4bd8aad103e26dc73f838d119606fc0ac88948ac31efc55489a1000a00a403b8ad50a120dbc230846f0cf6225423f81bf071a28cc3bf8231137e28344c68cdf0dca1a3c5c445118dde3932284c67b11fd11e62f5857f0d120b2c608862b1835109e38582f8878718f41dac5eb13e50ea66008a1c870734dc37140298052226c0148c68833f337c4998b6280531eec03b802905fa0e0c2a18549033e25a446e836f13be1e143d5877f137e1a2c66f8b1516c61a1407b896f045225b43f685eb0afe250472585c2833f0e0c2a48543037e147c343837706de239446f859d07221dfc3c3819f0faa1d4446b438386de06fc16f8baa86eb240434088ce86cf068c0b0430785be130c3cc8c1d167d0b1e32182df0a9215341c8863b0efe113c22a89c50e4109d616f8643187a0e42014c02911161a1c43f41df8bd615fc3198c73181e16942d18427078500a60148913005224420d9ce0913ca1b920c3ca4b11c90176340898e80530bf41b787bb00ee017401482fb030e207c3728c2d0dc6150c4b488dd196225bc31e836f19121dfc55889bf033e06ca0c3c9b719122372014c05d0f760bf400280290a9225a400a88dd06de03a413a896e80530bf402e87bb06de01dc00282df03be25bc1638ab10d1223741aa836f049215fc2f58029060e170c2e08229138623040c08186860f237431e850903da20440c088c0858f0dbc46e81df12de005413acab10d1215fc2f58c0f0b0a25040c388c1040639fc384878480bb1eec17e8077000a017434382750a92237c558854905f632c453882df0a860dbc18382c70eda26fc3bf83910ac2158c0afc8e511ae17ac0af42c785f60dbc0d982c70c7a15943d44307981e2392163c13705f62ba407b84a908ce19bc25381b307b216ec41a8b7b104a194c61888b501020b1c15742758d0e01743dd82fd000a2ac42a488df0d1616741b782750eda26fc3bf83910ac2158c1b388e50bd6303c0af88d684eb1a2c1aa86b904ea23942bf85eb181e19cc41a846717ca30c4714427586de2c520f7c8191c4906ce3458ae91c1203dc11484a709520f643388b10830f0a9c110839a82bf179c5fd40e985be0dbc58a86430baa1dac23c405d8f760bf402e80e905f504de1ab88b481d30dbc372881f0ee238241148ae901ee2c541ba8265103a1ef43cf89b705be32241c881b3038e234c46c80e911be12c45f98275075210e2074c8e501d2144426188d681d30b7c46988d911ca0c1c5e9405d85fa1eec03b800506aa1a1c37588e5026e2ac41aa857f049200a402e8181001e057c1118c311835017634483550d7207bc3f440298bd615fc52580e90776017455181870b4e1b346cb80b3005109261eb880a826f1ae44f088d911a620ac16f86eb1352239441688d719660f5404e838317f204dc53283fb07f2001c1da8e330491278646c88d31056167437588e5181e)) (q (ReplayFast.packedGroup 6 0x7240cd81850306016c1c2403d862e13cc07581430a7e2ae40a486710cd6119401e805b035a29fc50d8829071a08ec13581f50efe09e4144877306420bea0c0c4f3062e02544bc888d028619ac6a28a5482af13cc1a283430672010c17d81810b7a397a0a3c31709e6019c2fe8b6707f60ec412640a7898611843458d2f19ca28246a281a90ab2101c2958087999e1dea041c06302ae0dbc0438083028e19ec4bd84b71296029c44a8d47076e2a4a0a3c08702ae0dbc03183c30029020e0e7808702ae0dbc0318015094e19ec4bd842701ee029c35f846f112a10d40758d4702b2247456c835505f630b440f89b70ef20e3419181ad02a2051c0c1805b00c2020a253c36f0787118456a867b10a2225450f877f137e283466f80f70d0a1b9452289890a8619a443283b71332349c6de41cf839e018a154c62f0a21021e0ab836f0d7e018c2378015049e12bc26d84f10f5a073c33d89611d2e252c2a48427020e0bf4731843501d61a145568989103e20741e1899b136e1dc43bc87bd11960d541c582a916c6125417d82b7010e0f34190874d04fa08da17ec36f014d073e35f846f066e0d1419c867b086a264417d4157800a1422064c855054e32bc0a5814900b629fc3fe828102b60324199406382ae00543dd8317039e12bc6bb896f0c86130c17e836f11ba129c00a87bb062e073c2578d7702ae001444584b100c5129e50f877f137e283466f86e715e603dc2a184a712d1117e19b835506ae0bec6c98c04839f0bf40ab836f0f76005418b88dd08be35dc4b78643039e287c3bf89bf141a337c3738af301ee150c4b484a7098738c440a41cf82ae00543dd831705fa117c6bb896f06de222c258896907b6109c6d880f71282019c2fe8b67039e0fea258c0150a7a1eea22fc4fb1282139c4b48e0d1b6239b44b7424d88be022c05a824d11e5073e210845f039e05320abc7bb002a0c5c0ab84b109861a1c0edc8df1a5e235a031c4af062e38f41ed806282af0bf41b787bb002a0c5c296868702ae35dc47281db11be2bcc52482d882af058c27384fb1c1a055c452452d85fa0dbc00a87bb062e14b46bb868711ca21fc29e83db11be3a842a48af300ce17f45b3881d07f61ef4210845f092e073c58e453d862e076e34581da80c7019c2fe8b6707f61084031845e8a1b1ae425584a7034a1434705452d89ce13ec70686871cda3a82262c77f104d11e62fc8633043a08841e3c3c70b5511162c0862b0b4910f65fa898c8863153473343b5876a0e421ffc7d50ea101de45a807710fd0f0e31983571586388c35a84c4877f10f421d86e6876b195c2b7438f86aa1922071c68511f5018e0e7806301c6372a1b2c23f0b8d0b266a285f90c6608746e042bf85b60e3c543878680ef06fc1a4838c802b005403b88e083a7171434783d6815b0ddc47c4077802a39cc0e980ad002a22ac00288f906de01dc1bb89810d120cac15f88c50d0a25fc31985eb0afe11e41f78ae1111e0f5c1a2846104a20e2a15fc68906de270c0f68685045218f41da897e83a7005441f40ad802a35f2035c9bf136500a640e87bd0051017e3458d59091a0edc1ec8ce5095606a46a64029896e10c200ec66b0ce22cbc1db85f715c21b342484015802a00745a84015803a017c0148077000a02b400a88cf06de0afc035836f03a50afe00288cf06de118434581d304a329143bf41d391d2158443f406b8efe283455688de802b01dc02f801d015a0014467836f002a01ac47441bb8d122dd2035c8df155a207c3b88d8f162a33fc4724015800a01dc014805f003a02b4467836f08c21a2c6b788e9002a1dfc4df8bcd11ca06ec2c240158d160dbc32688b513de03ac230848d1ade330c00a806b07322bd46c740ad803a0014013836f000a0074056802700be00a403b81d30efe0f0c230868b0f3d074e50f8681112d02b600e8005059202b20d1c06b06a219bc2318465073a0cbc1df8287001102b615f8029003a017c03b8005088a02b41e1877e815b058c73f868110a625944be80ad0a920bec713891903660d94051838b1926207c1158251038e1d9c3b8877905e61c740438cdf06420c8c05c873f0eba05541ff827e815b068c035835101d62154056848b091a14f42968d7108da0e6457a8e1c815b2154035835101d619bc2318465073a0efc03e8009050e0cbc19980ad03a618b470f444596fa23dc3b28aac857f007400282bf05930dbc01342bf805203ac02f8d590a5a14f403b84610d160074002802705920afc17d879f0f950afe0758461091a35bc00a835100d60e6457a8e1100fa002401882bf050e0ac43058672859303a40d1ce7f0d022332013c68112010076002801d113a00a402f8077034622a444d889d06de009c43d80a793ce287a013c89d06de03ac6a3853f05920bec44f8c2d103e26dc3b887790146337c19181ad01ee05440a381850306009c053838586ae020e21580828593050c231866f0a7e351c1aa86db08521f046288aa483470dbc230868b15aa21ec44d8a1f01d31e7c3bf401d81d2017c0148077000a00740d182fb034e0b2446f8db910fd0b2617d814308c6220c40f89b7189e22d464183ee8347237c467854906de068c4f385628347233c35c81431a8e14fc1aa81810ce219ac23186db1862268c21486eb0c7223945d9860d0666068c1c282c914f2) (ReplayFast.packedGroup 6 0x2ae4458a1f0efe28341c240738d0e1eec03980ab06c20dbc1b488f505460bea055c07302c61a1c4b5800510da07143dd80ab05f62434051877f141a2ab463386e312d225bc31e8131114e0af468288f4826325ac0e280a30efe2834633896f155a25a43c18753137e077c6778131033e25020efc1f704161e32098c96b038a028c3bf8a0d18ce1e0c3a983fa8157058c343896b000a21b40e2894f1242210435f80ab191e1e1c3ea81311b0a25a42a48c47030504c609880050d0e21b44b580ab191e1e1c3ea87850f561eec03986b9039e077c16786850555077e4b5829904d623d4116894082630014343886d12d602ac64787830ea61dfc50687bb00e61ae40e788a703be0bd456e8ae514a601ec14d8cef058d02ae343896b000a21b405588f5026236144b4819b8206109a098c0050f761a1c4b580730d7202ac0ef88f5039e21b43458299059e0b244a084e30556066c36d862f106e057423388a10a86155c0ee811907960f544b78643026234820eec15d071e062403d81dc83370a9c35c852f033611b45aa42ab8d720a544b6843f0c660874297883b05550b263dd8687000a01cc055896b0d72077c1ee847915190a66345896b038a0e443ef877f0f0a1e1c07b89bf138a28343d587d504d625042fe819f09c625bc286864307961b9c690854312da09de2548671154109ae35c81c507ba133c2278b3f08f214544b686db0bba2f3a0efc8f510da0714453831905be27644e087df0f0625bc081875312d2077c5fc896d18862502055c7bb00e61ae40e786870b3225ac34682a315ba2b94529807b0532229c18982e703361b6c317883702ba0b2419980ab054209dc135826d1c6217f4351896f060a25042868a14853301cc34382f50f7625ac002886d05be27643bf8a0d0532133c163cbf506590a6e35c829503ee082c58f8d67087d0a6616f896b13b21e0c39986b915ca2b74529809902c607144a7892110821afc0c1854912d20bc409186df01ee2504271809d12de0a362ea82c683071e1c3ea877f141a106c0c1856880e71a1c4b5800510da07143dd86bf1182364c1a18d530f0e1f541b2836106de0da41b9837111ea0bec34686b915ca0cc4197815d00e6229c05483131b760c2c148811b176634bc20189410a2a1ce2039c279068625ac6a987810ec2058c0e2894f1082080c61c829b0d360a6406c861700e6100c04c854114a60a3441b4365800a1a1c43688c1068625ac6a987830ea61dfc5068d9302c607143dd836505f6301455686e312d218f41e1c44111ea0f0c12782bc888325ac1a18d530efe2834556896912de1e0c3a982f51a0a229c10183fb99de0cb21b2c0050d0e21b4460834312d6354c3c187530efe28344df8d93038a1eec1b288f516ba28cc4b482290d160f0c1e3cab1149a2fd431e89fb12dd0f0e47a886d114e080c37e8cef13821a144a0896f181e2f2a1b2c0050d0e21b4460834312d6354c3bf8a0d0f760bd41b288a7070b0c4c3468ab1155a2fd46a28969094625ba1b2c8c1068625ac6a987830ea61dfc5068d93040633bc0f68643065b25ac3428aad08810a1e317828705550bf62fe8952859314bc6fd42af8e060aa45fe8c5b09490aa62ee85df139d0a8e35c81cf054e1a345d28e0b02ba22ea137c51d089a15ba135c5f3048609ba126c3910706153462f42318a9a34da116c3131a5d088631e8d04842b28f469b871e839f150431b86da83931ae41538c7304421504297846d0fed06a60ae838f031201ec15181dd033a0cb20c1c1830a4a1f1c37d86e50dc61534325871c833715042978837107618bc15741838a8e1b920acc5f70b5616941dd8c9882af03b452841438be6161c1b2405184623772013c0510459001601388e1004e00147394015977e0c82002c02711c2050c013800511f20dbc00a815709e60c5c04a898118661dfc41388c50592015a0abc027107d051e10a823f04e1050e01388e1004e39c20a0c5f90c6608741e340c985b63012041c5811c31018e2c0862b170d00f6231890e804f00f40318015000a020c18b809502860f6c0a080630106005401e83170286001401380c90d0202541ed831709e6051c4be854906de253425b82fd084e204c44b80f70efe03ac57f814881930dbc04a83db062e13cc19b8347156e2acc71380c912fa03dc21384b7028e2532013c03d000a009a0a1c6ed148d020e01e89ad0f7e00f60318015000a00f404184f3062e025426180a70283051c75040938b7a2232041c005002a018c01e80830282233c473882d06de050c43f81bf02ae0e3446f878308c227fc04988d7121619dc47183b710d629446de852b1861024e2668092828700f400288cf00c6020c56a8159028622d41aa88d11106207c4db899482830cdc0a1887f09fa0d2435c88b5028214ac29d82a917c9020e01e8063000a136c46788df010606fc0ab808300c600f426d8005095e233c46f81bf02c615241b784fd0d72362c0a04083807a21fc031803d09b613c446f88e711ae1bbc04185e306aa24ea0abc36f13ce0e320a1c6ef010714fc0758a2b0dba19bc35b86b510962f9201ec063002a001404184f3062e025426180a7028e110c1b78157007a050c50f877f141a2ab41b78a1f0efe28340c0cbf512f1050e04a85bd030100f618b84f301d6050c6a3853f007a1194493811d0112))))) (q (q (q (ReplayFast.packedGroup 6 0x1541168b2d0ea209bc0ca881f0e1a1f6c09442e7944e21d2172c7d518f1057e46b8751089e0c1c3e9864302bd01162378059008a236a01bc0370e55011e06d804685bb11a408a84a885930c3c348869312f104c62a08130858f37341c8408d811a08b63c387d5038a08b215ec3bf0f910a6e0e28be905ba0a663998d88811b1e0c3c387330faa0234094405585c611545a3839080370e5400d82df1a6e0e8c02a40018dc635442a685470876191c137864100e600045f6422d898e15bc09a877f0f021e0c50689b10e6608b2126c1c504ed08b6263803508ea10641ca807284430d241c989cb02dd01d636c86b907d5018e386874301a601d40b64045845a0164470804511361eec031833700ee0d841b78369119e0bec346831306aa0d4c185887f116a03dc0a0c0d705b62cd45908d5680ef0cdc44d81c500ee21fc1268a23071901de19b889b038a058c1aa813705f60b6c6a982bd180a1dfc46788e5141a1b8c110888280c71eec02c804511362384116800500ee0d841b78369119e0bec34683130d720cbc1858dbb164a0cc40d080c3034a046c24981db089e018c43f81610a160e9c20984031b36238a031c063155d01de02c88e1045a011444d87bb098e050443f80d70a3e09343ec87cf136e26c403b847507422ac4146c5f90c6612b2126c51f01ae0714263813505b210c42b7826f167e237c22a88d709c617f40e1872f18a61ec20a0c05911c208b4022889b0f760714469882b0282147428b824d0f9a1f6450689b707220b8c039424d80b22384116804511361eec0a08515049a235c1468ab0813b34bc2718313119e01ac04e428d913617f447081c5098e02dc0ec88b505b60e443bf87b7141a1b9c32188e50d120aac48f424d80b22384116804511361eec0a08515038a131c65b8ab103b323842a488df0d16150c0b1889b038a17e403182fb016e22d419d82db057a301446788e50626076205bc21d016d018e2fc868b0d7e02a408580628283058c0e284c711b220ac35f824d0f9a1f6450689b707220b3c16d82e3116a05041ee8173063e06d413bc54d1aa1050655881410c6608746fc424d838a131c469882b026a10c42b4856f04de2cfc2a1854908aa235c0ed88df0bfa138c189868b119e070c3bf8391032a0b6c40f88b50d061dc417c88e301ee09da0e1c8d3105628341c141b5838a323c1c88b2d05b60d3a031c6b918621b6c2a08be50b02018c6fb87e8832b0e44171824c821714bc34f4045845a016447081c5098e2364415824f0f76011419b859d072611c43bf87810f061e1c46b8a0d0e821ccc3ea817306aa21fc06b851f036a0b6459a821502de10c41b78c370176042a0b9c8d705f6220c1b48bf50d16138c3718e250dca32cc31e83d5178a150c5e8401f81ae1cc4399874113621e0c0b9847507260e346568ca3003e107c16a8194808b1eec116824f00b223840e28005038621fc28f8299042a0d841b78369119e0bec35c8ab106621a3447081c5049e147c14c859d01ae131c2fb804511be046c2a482d9049630fc3e640458bee1a3412788e1098e138c58b88e50496175407b8b3902460114398873313621f44573421580b223840e284c7051a2ac20e1c7bb045a093c02c88e1098e2364469882b0b3a0a6c28a851d0a2e0b1c1b0836f06d20dcc1b888cf05f61a3435c82a30806185c5d98e0b065e057413c8ce118620c3c47180f70bbe070c5fe82150fe10b1e28a824f0b3a071426388d910562764611877f0f06235c3db8a0d0ea6067c4728cb30d120aac48f88e30bbe096411485c50c7a18ec2af86e685570f2c1ea8bf311bd0a6e02c87bb045a093c47081c5098e001414c8ab1051a0d841b482fb0d72338c705832f02ba0562146c3dd049e238446c882b1aa2152414688df11ca2c5c3904159905a17dc61886db02b215040f58be50fd2184c60a42998b3a235c30f8c590ea109ae35c82fa84631a4c591422d800a016442e41df86ee21d20ecc57f07e104c631886da816f17e43198cf2815717e422240798d722b3a039c6e304621b92023c0470251016655a868712d6001443681c50f76016403982fb06d2028c3bf8a0d18ce1b8c4b7863d00f20d640988ab116a6229a03cc96b06d221b40e280a30efe2834556896918ce1e0c3a9833702c60d5c4608d93078501ce19b81c506a60d5405588c11b26222c1b0836f1aa6383c06a88f50f060844101868d0e6625b445383130616351407b84af02450166343896b000a21b40e287bb00e6222c06a834500b20bec1b48a1d075236e4558877f0f021e1c4b789690bd61dcc50689a50faa15fc19186e30dca0bcc0a8863d0a8607dc5ec8c1b1282298c41a8631099e2cfc00485150a25016644581d912d621b40e286b901560d841b788f50d1a0cc40a881df052a2ed456e822d114e0c4c185811b022a045c697881114a60584172805900f202dc203845a845b0d1406a89b505be1e047078741041605bc28a843e83bf1ae41988151065e1a341a280d5038a23046c98d531872383c3c088a704221d04189896d02de36ec592851518a20a42055c88b068a03540e28a1f0efe1e0450689a505e602ac0ef88a715622fd45a9896e83bf253c42081df12de067e14682748157222c50f877f141a26fc1a280d5038a23046c98c39114e02ac47a8a3316ba08a44b4868b078d) (q (ReplayFast.packedGroup 6 0x21720edc4f505f9057e0af8c6c83b3190c1f041cf8c561f020cac079032a21ec44c8cdb05b6383a0dacbf5140e346a0cac6b906a639340ca862f0db214a43e0415f80362444374815f036a047c04d8b3116ca070e34683188383165c4c341b59222006c374815f09ea2f5c04d8b310d1a006c0cb8687030d06c624188e48353321431b833a831b165c65988e50d121aaa0afc68702be006c48886e908de2abc46b81350b3a23940c6833702e60cec0ca8c8514bd06363748c0508fa063417d419f866e1ae403c819e8343165c44941958a6e18dc36e4173866e01e4743818482bf1a1c0af4135826a292a079c33904d61ba419b8345068603ca0afc01b12221ba4237815f155e06540b941878dd2061c467419f8dae1b64216862b0a5222241a487a4830f13e41bb8186832f077c42f41958492137c5254185916a0c7c35c8e4d00ea10b43178184831b21fc03cc53900f106162948be482e7233c0b6c37711c9057e00d89110dd221743468b2a82bb2794574415b836232720acc1e3192905566038c1a82830c8409bc1e7046d04d63d0860e82430a9c0c5818500fa056c3f441018d1217ac2bf8c81183503fe0e08ca3009a1e0c3998753188a048206dc5d505be377412e822f01b503e615982b105020baa06dc04d00a62d3a068c8b3131e030e1bb8900813b13d42fb86b0813711bc558408d85be300a03bc2db0edd01ce27c8d4280c71a3427c8a691a86263a02ac5d70bb622c2023c3970b6101161e6800a806f2ea4535806103aa053a00fc6911699006e0008d7a803326fc5068e091bc61b8a000c46f0f760014237805910ba131c0e288d3105619fc474804503ee007c01b889b00ee000412682db0efe1e0c3c28787141a1ccc3d587d5026a09bc00c8515008e006c094807308aa013c04d866111ae152432188df11ca05cc35c809c808f185c31186db11c619b450c401b800a11bc02c885d01b603440e284c70cfe0114474801f006e01dc000824d0efe1e1c3ea80190a2a1e143d582db003621fc46c88d31056011c22a86610ada19040ec8c0911c608043804047800a11bc02c885d038a131c33f804511d2007c000824d0efe1e1c3ea826f026a2834469882b00e50066137813500aa018a000c46f00b2001433f88e910ba00dc44d8045003e01dc26381c511b2234c41588b50002011c17d808d0a2a145c28e80b711c600643bf8783141a1ccc0b98c9f00e5006644d81c511b2234c4158391165a0b8c039881f103a206c38687710faa1eac09181290032030c2a680ff020232dc467831303b5030e51e8d37139e0aa430c864e811b131c0ca4047800211bc02c88b5008a001442e867f11d2007c01b889b00ee006c46c882b063e011c28a80b71561011e26381c504ee023402a81b4800311bc02c88b5008a001442e867f11d2007c01b801b11b2234c41580cb008e0bec23980d1098e071402a80c30efe1e1c3b98a0d0faa0002061c4c7038a35442a3854d00aa034459687190e761bd40aa81e5064a1ddc3ba87d5102e0ed2023c46f00b20114002885d0cfe23a400f803700ee006c43f86b9039e011c28a84030c5e06a45f240478cfe11bc02c88e9008a001442e801f006e01dc00d887f0d72073c26381c503ee0154023877f0f0e1f5409a826f00c710c40e14047863e21fc42e81c511b220ac4748391036a0b3c0c6828717ca14bc0ee401b898e071446c88d31056035c28f8277003500de002846f00b2011433f88e9003e217426381c511a620ac01b887f008e04dc19b8355040a07e412682fb0efe1e0c3c38773141a1ccc3ea8c6f026a018c6b9817280c7034437b8322808f11bc02c867f11d2001442e8045003e093c26381c511b2234c415859d1846067c4ec88d711ca32cc3bf87830f0a085434487b7141a1ccc3d585150a2e14741558173008e100c48f861711c607f42ef8c5b15e230241c1870101a203e41634037849e131c0b180d70a3e158c14d822c803f21741b0836906de2344467868d003e226c189830b01ee00dc19b835506a621fc0a088b4806f0dbc467868d11360c4c1b488d106c20c2412188e50c860c2c5928dbb0d720dcc1b8885d038a2364469882d10560cc419781a10236025c249809903b630dc381844f0ba61d1401b829505b60a4433186030ff230241ff40378d1a226c189844f164a0c2c35c833101861fa400b88b504260a8c1d3887e803f0da4468837306e20dbc26381c511b2234c4158063066e0d541a9887f116a035c28f801f040a0b540fc822117d2048c05d80fd006d018e1b788cf0d1a0da446886b906c2131c0e28331065e05440d2806305aa081c471816d10fe338c0ae8c3102b2100c28a815e82db071406b851f0441018e1b0836911a21ae41b788cf06620544127837306e2131c0e288d911a620ac45a82a3176a21fc2ce80d70a3e1b7c03187cd0fb21f3c3e981970e1a1d0c3ac89b10f56011c5f4812902da11d461b8255055e107c3c78c7680c7035c36f88d70a3e0dbc467868d06e60dc426381c511b2234c415813505b209bc2b788df08aa24142718c370e320b743c787150fd2018c00b87b50ff611d41d785df18b5023626381c5011909360e28c8f052e0e420cac24d0037131c0e28055045a2cb438b8711072235442a381950f9a1f643e78a0d0e1a26c43718129003611d20cac1c5098e) (ReplayFast.packedGroup 6 0x1754467868d062a02741ec88d71ac6237c1e682af0b62190c4e287e10fde206432f866318c2186c31284530a9d012e0ae801d00fe00141d3804b131604f4456831703bd04f6025801d02ba08ac00283a713161ba44e48def11f614cc079807f064a261c344875514fa386c16f89ef0efe1e144df87ab05ee08a41d486b50d6e24743e1813d134d0ea629989ab127e185c33884610cbe0f5c5d14325803a0574115804b000a0e9c4c586e9139223ec079848283bf1ba429981df064a29a2025c01d02ba1a1411540278096009a1d3c01d02ba1a0411543a38ce219bc0d18b0e845701fc47180050cfa23a4374853304560c5c0ef89c7064b19ac333893e8457001433e88e90dd214cc0d489c9119e01fc44d83a311ca1d5411588d683530cdc0b986dd03521b62115c5df05be0dbc00288d911a62bf43bf8785075e26fc3b98a0d064a1eac0c28c5b11a2382419183210dca08ac2a1850304fe15ec2bb875d03aa100420b845c8747001437489c90393072444d42e78dd21a2c5238a29025e28220e8ccc3069a21fc0e880eb0a6a04820e4c377119d057600e807f018a001400d81c911ea2ac434089730dd2292c4b782e70bf20572173c377114d0726002868d062a29f455a40c58426237203fc4f90009007642e801b10da007442c807f075221e4062885f06de0724173886f074621d4344822f1496216c37482db104e21c44e1877f0a9208a4506878913f50e8e173886f003621b4062885f06de0e8c438801b10da36c45798867103e0edc4db828d104e216a1d1c5f9003621b4062885f06de1ba40af885b1802209a173c5f9003621b4062885f06de11843458d1f0d56353c17383d9045e216c128c251104d0b9e0ba83b70a7614ac3668af71ca1072655f885c832f190c69087e70fc21dc440c82f917121b9a080c46114521a2c68f8e310231031634682fd1bc20c4c53483a710cd01fe00e885910ba0ea443c868510e6006c436807f10be13ac43884ef09b20f5c1d188750d1208bc1568c0d10b501fe27784d907ae13ac438868d06262d7c1d188750be6090c2e48e6f018a368c3fb401d90ba093c03f83a910f2007418c8abf1a86065a00ec01b10da0f8c4388abf05be072400e853b0a5614fc72888570c5616040df83930f061e143a987ab0eda219c71b85e70c7a190c0808874803b2afc0e4801b10da0b7c1f1887107d621d452583e1037e215c1738781078626942f38867160a380400e81f712290b9e0e48c8913de21841b086b905cd0f8652581c905be0e4c1e185e710ce2c141db81f70fd90f0e3c287ab0f061d4c2bf868d078618f408086c307c1072619c8343068a218442d81c910ad0fae00d886d05be1754321859710c21ae41e187fb136e27bc1c98361037e215c173c35518a204c417343c38f320f0c32f43e38d1a006c43680f30dd214cc3558abf0bd621d42cb88610d721b542c983e18c6218ac4ed8e50878f1bb459743c390ce185c14343a98d022172161c68d08c2275458081150ae235646f8802f174a03c203fc85d003621b427584d909de21c4437886707520b0c35386a90d0221e47348549095e21a4431882110c21ae44ad8857037e0d1424c887508ee1b641a9885b00fe1a143bf8c3f10e50efe3b180c685cf37d472842c390ba006c43683a9157e0b9c161887887531a34344885f075221d2161c24f09b213bc1eb82c309d621c426c886f0a9213bc43383d705be0e8c61a88750c7a15fc2f585c085870d841b4836f10c2217c35c868d1b4a0c24185811b066a031c16142e790ba2afc00d886d0d7e13ac43883a30dda0b9a1dac63d13790ebe31182070f021e0c3c287dd0ea61eac2c8825d07c619921d4c36f09b213bc4378cc710cd0e9e43880a710ea36c443743a389b213bc4378db110cd08b6346822c80770b542ea86430c4e197c62a87ef06c2321a01cc03b007216d21cbc33706a60d921cac8e1071f1ba40c2438591ce22c416e88ca86cb06dc4da8ca10725056e30981f30b15056617a8c9b02b21d240ad434f8d7214e46fa813118a22bba196c4df14d1064e574837b0282064c3a686ff064602ec084414182823822192c9bf125d08be2f7822e860f032c1c743058c862dbc32f40db886e036a171c69105c509ce267827285e31a446d042eb84323a2a171c4d7106500de1888036833f14140cf412186a204820d9c3790365029e26c80a685bb0d0c61c41ed85aa07b216cc69108150ace1a28e0e85631a241fa42af8baa34aa0e4c35703910a8e1aa82a2803b13bc00e42ab807610e2154c4f112150a6e0b184fc852f1ae470542878bee2fc2140c5ef1ac109de2978e0484df160c350403f807e1322135c69305b9050e344814284ab093c352424d8d22390a124c80318ad08de1ee8922805710ac015422f8afe2a82116c6911319088661886da842b1c5c3d78643008a197c331841d08ad084e00d8e988403185c32f41dd867e165a06bc8a906ee23da04dc6931635006e06b809b003611bc48886870dd2080447283dd0269035e34380d682bf18cc4d78aa082bb0c5c54a40d782be026c2fc801b11b61ba468f8d4111be077425a88cf06de040c06b82fb02ba319a0eec5f903ba2a5442e42058ba60f342a542018dd2235c47284f517ad035e03c818510fe0b6c0db80d7058d061656b818483bf17f452b41dd862e))) (q (q (ReplayFast.packedGroup 6 0x23fc17d836903c2017442789351196265c10782db0efe30144df8773141a064c574837b020900de00e81411162025443b802711ce0014276808f0a6604b42c1846f08fe01740fb815d11960b6c01b807311fe270c1148cc903ea0a24329807f131a17bc0e98dae80ff300457e40738a6613b409686b90b06252c4288073062208f44bd83d703ea36fc144898d1046190c2e983cd18661fbc03f4037803a0504458809510ee009c00284ed011e14cc0968583129601740fb836106de23fc0398311047a2c944bd81f5045a0f342e980368283007443b802711ce00142768095011e14cc09681e108de11fc02e884f126a080c465863302ba0fbc17d889506d232243bf8773141a0c84191837b0dc6181413f81531bce1d6a00ac01d05f60da402e81f710ee0c4411e81f5058a09e400a822c825b018c4e987f4820b0504082874682571ae4533405d803a239c549812b003a239c02e88ff06de21dc0138005011e14cc276846f08fe04b4465822f0c6605744c683ef05f6319c44a881f136e1d9c3bc838d02ca0bca0aec6b919d904b600e812b011e239c43b8005004e14cc27689d300c61fd4237847f00ba23fc1b7882705b61e0458589a50c860bcc4c680cb15f200f46ba412b803a017447f802711ce21dc047846f116204ac09689891c8211fc241898c8257017400e831b116223fc01388e710ee001404784ed08de252c04a847f06de0b7c2f389ef0efe1e043c189bf134a1d4c66f82f31bb6097202ec01d10ee009c002808f0a6613b44e9805d062204ac09e80670fea04b44c485fb155504b600e8aba8257017400e8877004e239c002808f0a6613b44e9846f129601cc4bd83d7012a11fc0318dbf0fea263411e82170b060f340fa82790ba600dc09582fb002b0054633412b803a01740478877000a0254013853309da274c03187f5042e252c039897b07ae36fc4c683cd0ba608f42c181f5006e30cc3f786430622214435c88ef0512232c41182db00ff0c143318327088e29bc2bc80f70a86203424e40378c8608f40f0801d10ee0c4412782f5004e001429984ed10a22584427836106d20dc401b8a6f05f60444096812b051209b404b80b5013215e461b85430e9208d437085b680bb007443b802711ce0014047853309da274c458805d027a1fd404a83b71332160c6a382eb092219ac33784631196032c6ba86fd0db616a41b0807f06b104f60768da880bb023c04a813d00ba0bec00e8877004e239c002853309da274c03187f50b0611bc23f88b105be165c6448a4d131a08b43c0863d048a26942e582f307ae032c514405d803a21dc01388e7000a14cc27689d300c61fd42c1846f08fe22c402e83d705be0234526898d045a329a09ec01d10ee009c4738005011e14cc27689d3012a018c3fa846f08fe252c458836106d20bec02e897b07ae04f44c68255079a0b7c321800b0ad61f9c3f08447136e206468c8c61035a32a209ecadf048a093401e84910b3e33246e240638782018a04ac01d1579023e00e86f080ff07a40f58b0f061d01ce6b18693022636841ec406381da124201bc4ed006e19ac245405d88c2358c3bd86930097257c1ec403180620e62013ca91003b007403f815d0096009c18b80950bf235141248005152a335409c806300ba2392031c5f912a6356c0318ab70bf2254c6ad86430d0224044a6897d06de174c1e68c330efe209c57e88cd059e148c1148cd305ed018e46f88cf11d221fc46b836f0c860d342e983cd186634a43bf822915fa0b3c16d85231169009e025815d003a01fc09e8005011e018c01388af14961ba45714027827a001403f807301e61ba40618a4b12ba24c447e83d912920dbc16f8afd05ce179c3bf878312f226fc3a982f705f20414083802704ba07dc10188c90c6626ac4d78e2f0b5101ce09e800500fe0b7c03985f7076e1a044c789010d12292c2bf8b05154607dc18a85270a6215cc64883fd0c5a1824012822303d2170a18acb9709222adc0658a5d15f901ce16f800500e614d455b868110aa263c4808689149617ac2bf836f15fa15c43bf89bf05ee0be411480f70b8e0f5c230886480e70014340898f12021a242f5857f06de01cc24983d7062901ce039868910aa274c237897d081a11843bd80cb01da04bc1cc86fd095223342aa82190d5a306a192c6890bd615fc18acc110b820b2c157c6091835018e09e8005062a1a04031408f803a0574025813d000a01fc04780f30dd2272404ec09d113a0dbc619877f071a209c0d688990c6626ac35a86b71a71030e29986e9166219ac700409d8c860b7c1bb85d50b2e0bec28286b91ad226ac30b86310c56197c61287fb007a1d9c48a408f803a0574025813d00fe0c9445980c310aa16b4002868d062a027450d83d9129a17346b1864305be25f46f483cd05f61abc466808f0a4e14c46b882af19210c9600e815d00961a0409e42af909a18b42328d0b08f5023e4e981d1055e08ac328808f0c220e8c18542af93a607441158671055e18b425942af88c6371424880ed073a09bc009422b8912165433941d18cde1aec35e81879b8a122209ec07f000a04f4472807314960c54374859d119e23a40c381d10695061e1b7857f0bd61a2457e877f137e28341da86e2827b001444d813d11d21ba44e48186827b226c2d6800511a620ac32182df06ee) (ReplayFast.packedGroup 6 0x1eac06340198d1a084c4b984eb0aba23a400c80e1131e17ac2bf81dd1a85038616f8643186607b43bf88cd071601ee03d8ab6803312fc2f382df00a6214c49c896506c20dcc1b881b1131e190c1708c37003233bc0f182091bce03f40678dc30e5e049200cc74f0ea627143f98214802f388400a89570032005c2fc80e109b21a2c18040e1846a009c70a8681010f233c46f802986de066a00bc01912ae388400a811f002e00a417d80e1010e04246a74087867e021c67f810481c3038405c810999fe0f6206bc8d7099e238205cc68d08c235bc5048ce5183e0454283850f024d00a608f80290172353c1ec8319037502e60148cff004e047c05c8d170212035c556881f0ee22d7422140b9804e07841b7837306e2227447888ed105e23dc47c88fd00a6071405c4029805233fc126c68d08c235bc1ec805f1412339460f80bd0a0e1af4093c77b005e19cc2c18398805333fc4e686810051009e013824d128900a6470824d024e237c2a48aad11ae00a4472424d804e12ec4a1412786e20dcc47081c503c2237c2a4803511a6235c47280530171005e00c89571c42005426c83d7002e0bec19f80e1010e0c94082c33f06d204246478ded0efe15244df88f7162a25e2070c68d067e0f5c07085eb0afe170431e868106d223842b28c8e81c30cfc1b4868101c237b42a488de81c30cfc7448980802f1a0426c83d7002e0384257811f020a049c68b41b98d7a19ca093c017020a13640848127155a207c3b88b5d119d049e26c801701af035c4bc4109928a25d447c8cb91301041625784d903c20f5c1b7837306e2227447888ed105e23dc47c8053038a02e447e80e18d1217ac2bf85c10596306c51b85a70c1219cc35e8dc4817315241e685db02120414243844908a228fa00bc6810d1a13641eb84af04fe17ac2bf824d0b8218f400b88e1038a235c44d8a0b11bd005e26c84af08de06e447081c510fe20ac46c88d71136237c02985491982207c40e870d0faa2edc093856d019602e407b8451186e1c9c0708017149e1fa20dcc8e111be15246608a49037109fe26c826d9d42238200cc681003108160d983d682871a240a18c110fd61aec4fe41ef89d611843458ce51aaa32f20eec5c705fe06c20d9c4610ce61aec0e88571178506c62bf85eb0d1a0efa03ec461160221346f8403b807622bc2f389488077174c2ea88a28033255c2758e21002a00ec2fc895300fa0bec66181a7105a233c0d886890afe00643bf8afd189a0e3416782db10fe06b445a8535043a18d41408c1b0c5a30446e283d708c6155404a8579028e02bc22e41b189d60f640d8876b03dd06c65748b5d01ee237c3458a0882ab06cc47888fd040a23da03ec155069a01f41a5415589d617e44a988cf06de09e40d888e50d1215fc58181550efe2834371863d1b5e27f43f4415586de05520d8c4eb0bf2254c467816d86de2fd440f89b702ab2bf41c682db036e22d403ec87f06a201f2090c1b7058d00ee4ab84eb1c42005408f803b05f6048444d83191a86077447240c785be15fc2f5868900a6179c0638cee824300ec17d833f06d2388400a811f0d1a235c44d859d00a6165c2f3838b11ca1e0c3c285eb0afe1d4c3d5861f018f096c0fb822902a900ee4ab84eb1c42005408f803b018e39dc46783191a8605b2063c4eb023e226c46783191a8606c201dc95709d6388401d8337069a20b41a5827910fe2b7429a81cb054e28ec090403b802a13ac346882d1136167401d827904da17ac2bf867308c20f5c6a480c684db23941368361011909e635d86bd03a214c45f2426d91ae179c029882d0d1a13ac1ec88e504da22d409e887f036e26d43bf8783141a1ccc3a98c611936150c25f8ce511bd09b632185e70c4e277432f85430fde33944e28b5711bd00ee46b84eb0d1a179c029811f0d96350c1ec88e5011a00ec1b08b33116a0c2c11480f70586096c46f874f097e370a124c54319c908f602c80c4846b1bb46a0422d84260b7c4da894113762f9a111c01b11b9086e4be8985129a1bb41e48bba8317086c70e408f811e122a03dc53510aa04f4153835107020dfc04a81cb012e119403d87fd01de062a10dc6810325083e1d0877a83c331c44aa881d038a0b920e9c37101fa34520d1c54904e504f60d1813c806b00d46108b7e835f06dc06a8a5d0719064e6c688e88313133c02987330f362edc51c83e682cb28344df82d115d1055e14c812682a70b545a441418e162d7203ec2a7105a13ac29a809508ca068c3f480ef043601f4090818914da0ca209ec2a7012904b616f8a8f16822762084cb810a321c1a082c56d0e460fa204ac5351462023e244802f01ce0e62043c8ab1152017444e407391be233c470805d86de040c481404589b211846728c1f080e141c0434027899e12fc4ba401d8a4e391a00ac05d03ee007443b88e7000a009c2768851002a023c29989d3027a1fd402288b1006e2a4a022c8e715da080c1db82eb119500de1db85fb14f6055c6624015803a21dc4738005004e13b42378961109e252c04a808f0a6611fc0968583028222c401b82fb002a0da447f8073045e18cc4c683ef18ce301444a881f10360b4c4db87710ef21e741c6818f15d20c8c0d781530e5201140844073803a009c23788e7012a023c23f8141116221dc00284ed0a6604b42c18037002a)) (q (ReplayFast.packedGroup 6 0x1a2c03a84d900fa0c6419680939a860f646a7407d88c2136434586b9140a15fc1ec824d0a6601f201dc015002e0da417d804506de0d8403a81890076227447888f70126068c47c4093802a005c1b482fb00760d841b7804500ea062437484eb01e6292c04e88fc80770d841b7804500ea062435c811f0d1a051c0ee868d07ae0d840d889cd184e009c1b8836105be00ec049893d1236250c443834501aa0acc4da893701fe07ec3c180fd0e66048a049c2df004e014c65a81e30126035436f41e385be309c4ba8929111e26041a280d50566190c170893703f6074a0eec6e909d614cc4d586ab0c6218ac2c9828313b62e2a0c4c6b9119e1a340c488e107ae06c475041898dd213ac29989ab0d5630c4231822a80eb006c45388dd00b21ba403c8505111623040db80d505b9011635c836f008a01d409384d908c208140538313037505a616d82110565049e34580c500b2006c196831311e901d6022836f06c2006c00f8075152d007e00f88dc80eb011435c836f06c2047c558801f00ea0cdc1c38389068a03cc01381170a7e051c36d88fb11ee23e422786170bba1524683856c80eb0d841b780451562007c08f8075028e038a03ac36106de0114558801f06e205a40c48c27004e1ae408f811700ea038c346812683131ae4275853303be1b64189835311ee220445b84bf036e01d20b4c36106de0114558801f06e21ba408b8c27004e047c03a80e30d1a054e37486b9024f0c4c113830b02360cc41a980438086231203ac2db072624dc3c1873300e9045e4468881111e089c2de407581aa0acc0948123042207fc027892d12b203f44bb401f919e1a34189801f1d42238437486ca808b01d434580451146235c4a3820b0036250426c815903b9011603a868b0d720dc41b7836103de13642308d6f040a05646138117070e01141a2834303c621ec42184cf04e6014c70d8cfb1671011623084d9119e226c47080d710fe011470d844f0dbe0f2c0b481890fa1045e34581ef09b20564230812702a6045a0acc4611ade1ae429f8c3b02b1045e35c84d908c208140fc8116834b1ae426c8461040a1a2c52386ab0632011450285b907b1045e35c84d908c208143458493113a22640228353176a281419883d90b7e06942d682c904d6045c285803e83f308dc16f81f8840b1ba468041f980a6309c1c98b490f06082c421873312fe03545db415389b21a2c2308d6f0d720a540a9853f02b30d5404786db0ef628142c48792824f1ae4467889b11c62364415812700a6178445a8ad7140a2ed415185510b1621fc2ce85ad136a1e0c399875302b20e3c06b41ef82d60314079805882d7031402c801b0dd201e44b688a71116082c116407580ea0dbc1b0811f070e0e2400d816b11ae25044788345028e221a0b5c11f003605ec0b580f300b207bc0798059068a397c0f181a310f505ae08f817b066e1ae4467889b11c6237c46e868d028e014c2f084bf066221fc08d830f0452096c3ab87370faa04a40b58b3f072905ee1a18349119e23740a3887e80eb0dbc1b48361023e006c0bd80751146235c4a0894711e2082c0a381dd910e0b7c159407583ba01d455841ef828e23e444e81a311ed01d603a8685115a068c4bb40758d0a25fc03a88c6828f1a34151814683c71ae443e888f053e1ba42758d0083c3230c4ba807586a61ba4299807483bb1ae408f88cf1136238c45a8ad70d1a014c2f082a3066221fc2ce811b136a1284187417b86de05ec0ddc8fb03671a14467417b852a006c1b0811f0d1a05ec45188d712820b545cf81470566221a0bdc68d052a0d8408f8ab1028e054c093c127038a00620a9c685172622b444882d50565006644d88e30bc2014c00c41478d7214fc1aa82970db60cbc08d8bb319c20c3a093c89b11c623842f080530dd2006403c81b710fd005e00b86f0821330041c6410583f2078c12b85cd04c20952025c4610096007435d884c80971354230877b00960422014cc4d112900661038152802f00547108017003200a40824125803625ca014c5f900521a2c0934029929a2614267897d043600a44804105802e006471080151166041409282fb06d225340298985099e071442a8ce7071a34cc3bf80f7141a23a402c86e509b2118467c4125916626144a6811f024a240400d836f12e6353c1e5812c824b1a2c09285eb024f006c32d8972824b006c4b984d90499041600a801700322614710810505f624641b4881f136e339c6474105930a25f42a483d7129a014c26781c5020a263c34485eb0afe171c114812512020dbc0818768824b26140d883610f7104164be8db11299006600b88551c42005408f821312e613ac00c85f912a624041b7810508c21a2c65e81ef07b223a42bf8b03040a0bec69a81650efe31344138afd112e2334167809502f636bc0a3862d1371041600b8e210032084c4b9801507ae25f408a8105131d04562fc84eb0d1215fc6bb82ad1822170412f82ae820b084c4b984eb0bf2254c4a684bf12020dbc1e6810315060be200cc017042625cc2758e21002a047c459801912020ddc4c783191a85006600b821312e613ac4a68e21002a1a3408282fb003204541ec857f0366292a08ac461160204242988c911ae22132084c1d100f900664a683d7003225f2082c2df06d2339c2cb838b131e03863c187850ea6) (ReplayFast.packedGroup 6 0x174c321863a80ff0a34240815c80f3006403e85f907ae00ec00f8017002a1ba42758533022a057c6a086ab030e19ac68489ab145e122431885a100f20bec1ac817f0af615f42a1845d015e02d4138822902a901e629984eb030e1ba44d5862b0bf21aac33584891b8a28bc08f8669160601e4078846b0a86032c68483371a82057c1eb8115017203844f589791b2a01fa070c6e91a82054c47840b980f2235c46f88cf030a21fc25f810305b6048203ec019003e005403e80b8818f009c46b88e1038a220c52481268173009c6a582270172027604e88f08173089c0c48d6d038a152465b87cd141a1c3c609409d804e250c0cd894480fb00ec00c801f002e005437484eb03be0c4c05c807d013a0bea05cc6890be61aaa04ec53309d602cc04e88f081671ba40598b5d031102ce4df876b0efe206471286e519b2028a04ec8f711f606d447e407d89d6077c18986e90aba1ae403c8d09040a0d4c33586ab0be606ec07f8075097e040c03e88e30056224203ec4bf00fa23944498169119101f61e68d0f1a3501d618f897711be07840b4888c8077006400b803b003606a462e8d1e8077006400f8017002a006c0d4896911ba1ba455885f9013a057c5ae88c1137e1312015c1b701aa290a010c5dd089e133c3d9833d0efe1e0c5d789bf0ee628343cd85471c122ba419086e307ca03ec0f386410755006600f8017002a047c00c868b004200ac4518213114e1364230803b11560714267844f113601d403e80b905f6227c1ec80a3175e17ac2bf8d430efe150c50684a90dc60c0c3a5409382ca1dfa015c0210032007c00b8015023e00ac26c803b00ea01f405c82fb07960f64525809305dd02c65068a8110c9024e09688e101c2322203ac4d90632024a01dc4d90dd2347c299877b030e31f2015c021002e005403a82fb00ea08f437481350426067c46e4021885e005400c801f002e00840158a0f09b200ec56980cb0dbe35b201dcc2705be0e443c387d50076133c0968cb70796092201dc8e1111e0d140fc402b9c3600ec029821305be25b4420892112d627640e284cf089e2d0c3c28b450f7218ec1d2858f0f5615342a38af11a6d008600c8017002a047c37484df00422ac42308a2919a214cc49f802f091210244d384290056108436e817f01e2075c1ac800f044a022c058829280431ba408f81a5004205aa01dc2131281008637480f302e5006600f8017002a006409882fb0042006c453813100761ba427585331496061c44f88af135630143198ca0807722a445184bf115627340e2868902ad008605980270042235c4a18e691289008601d8339191200842cb877f0f061e1450687530f562ab40638980816704c437481ef09d614cc52581871a1226ac19b86170c66165c0598948830f19bc35a86b7030d07be00d83d711ba183c0cfc90d0b2e25ba098c131114622a425f819f115607140cd889d0d1a055e45488ab0a92228c1eb89cd196e17ac2bf85c102ae1f320cfc01b114e1ae437480791a1213ac43d8a4b115e30041cb413187ae01d40cf80270262250c4a2819b0a9223c434681c505be09d44ec89490efe17ac2bf85c102af28343c44131833e009c35c803b02ae06b40e28c270a7e0d54098815d18a223146e783070df9055e01082df0bce014c01386b9168a055c1c881f70406040c3c187850e661d4c3d58129018e03540f1868d008618cc0ae847b109a10920f1c44311f1008616f85e700a624944228975038a113c0968b430dbe2d1431d8021019e07ec32183d2833f1ae4374807909d626ac0cf8505149607bc46b888703c622f20f7c6170165078e10181ae8167179c16f838b0f061e143a987ab19de197c321871311c9006600f8017002a006417d80b3141d077639a8c2c8353016446e40b3803202cc01381a9115222ac44f81b1889e15245d741a98312014c01d82df19121dfc3c18a0d0ea630b45b9897e816710bc0298ab1031212fc29984eb0dd20b7c05981ad0af6150c372881f136e32240d4838a831325dc0c1c68511bd02ce29984eb0dd20e443bf8783141a1ccc37281290a86032c2bd8577161a1084059845c808b006c4b5401995620114013846f0d7e006445188d7127a246c41c89471286251470d82df041615240e289d905662d14026818280331ae400c8189085d068e342889a831308dc0c4853f0db6185c01d81a3038a015a0d1c05305be0e445a2878304162f7c675897e8077237c01d88e08313014c16f8237184e0e445a287830f0e1ccc3ea8129024e0bb40fc412791be36cc4704019866e0d54613801903f22a9200cc33700322b5a022c6b90dd213ac6848205066e0d4c33586ab0b9a01e42ff804501ff235c4a3888702d222f2022c6b9008a065444d404580a60b7c1c587830f0a1d4c3d5825b04520ea201dc1c51415007e00b8015023e0d841b4836f05f6011401d85f9003e1a2c0938d1f08c201f46a783d90afe281200fc3d70036007c04e80ff11e2054c47c83d70bf2110c2bf8b030285054e35c86e901e601e44d581150a0a220430b88fd116e06dc2e9864305b6288432f40ff8036007c04e85f90d72047c3468313028e2c946dd8d4112a60c2c0ee8c2702a612bc08b80f702360a541a180d502460cd43988291134a02ac0fb82f2813b23d402c86e91a8100ee00a801706d20bec022811f0076)))) (q (q (q (ReplayFast.packedGroup 6 0x85c1af839b08ca025200cc001018a064c2fb855d1136007c29a80191c020a1c1ad8671054a29ea00fc59d113600041db88e910560cdc00a887f06be26d43bf8a0d004e23947128373003d009e1db8b05054a2a8a00fc7850f561e0c3a986430baa197c33186170c4a16ac0fb80da803313d413c83b70bee0cdc29a8b691c020a1c077817901ce19c43f48a7b03d607a419a836105620234472401797ea261a001c68d003623d2000c015002e006449a884f12c2252c4738003003e00fc17d8369067200044c181c5099e323c3bf87810f061e1c3b98a0d134a1ccc3ea8323064231bc37186e50092012c30282bb0a8e2fac2b78515004e079417986850196266c4c440278dee1be429087a68003005c00f80030002006429984d50076232c013818718e500ee00c8017003e000426a853311ce00fc17d833906d2118442888270d0a0b6c3bf8989180a05940c3803b131900fe00c8015023e005c0008003003e00fc35c802715b214ac6ba8908807f1ae4230853309aa28a436d8489005e10a46688d750aaa221408580f08007005400c88e71296213c49a8017066e000c17d8369007e260c0e284cf191e1dfc3c18773141a1ccc191832118de1b8c37280490c0a0aec2a3804b009e232c5ee835703ca06bc44a404f852a09f41ac81630ded012e06780bb024500fe00182fb06d2000400f8461002e005400c8851023e14cc26a8a29005e00fc4658357112a03c462680bd01621dfa01fc019002e009c00f8533000213540c3800305f60da4230833711ce214416d8827180a1dfc4c6816500772ef447f40038032252c00a801706aa22540db88e701aa00fc4c184cf066e000c64787830e6604a402787870faa146c3bf8a0d003e213c49a803b133e15341c14003803200fc4c1800311ce005400b8355112a03540db835311961ae4000801f08c20cdc4a5836f11fe2ef44c684cf1aa60b6c0ec403f8006005400c801706aa22540db83531196000400f8461066e214408f853309aa28a401780f1017a219416d804b0a860e4c349868f0efe23fc4c68a0d06de3a6a001c01911ce005400b8355112a0d4c46581691311000600c894b12c224d400b801512f6009c00082fb11ce0ce402a898300a6084c0018971007e232c29988950c661a6413b8c5118e62bbc6e28187010215d4219405586d20772029c01911ce000417d801712f6252c4b08935002a000c4658357112a00fe06a81b706720da425f81af0f661dfc3c18773141a1ccc19086e3009204a409182bb03ca013c07e40038006000417d801911ce0ce41b4802707ae25ec00a882705b630143bf898d0e1e36fc47f400380020bec00c88e706720da41eb897b1296213c49a80151162014c62782d504061bf40f6877f0f06033c06c863d137e1dcc3a9810516ba0c8412e8257000609ec02a8238800300644a5801512f612fc00b86bf0d7200fc4c18001038a15244b8807915b214544a884350ad21f644db807d143e239a03ec015038a15242b487d90e860d842a88331119605441a4816f01aa239a01fc019002e1ae401388e700f2084c4b8847f0a66057436d88cb1aea118c01f807d104e22543bf8bb91b0100fe00c8017004e01e410989710d7214cc36d8d7508c6057446588e708fe25ec4a58961126a00541b0836f11fe0d3c44a8bbd007d01e600c8017066e0d4c1aa889500f201f600c88e7002a03540db802707ae25ec1c2838d0efe283438788ff1b7e10f203cc01906de23fc4738015002e0d5444a80d5036e0d4c4658337004e0f5c4bd894b12c224d41c28dbf007f263406a81b7097e0b6c1598393126e07fc3c381d3009e24aa01dc983089e1bbc06e8bae804f006455e402185aa081c5a2401f9522006600b8015023e007c00c803b004e1a2c26c84611ade00ac05383131a9e0f6471880210afe08bc5818a0505f60cec01f8079038a323c3bf8a0d0f3e1b8c37288f1116e18f42a184cf057e36bc4328515073602f46ac40798d1623e412888c4807f23844678093191d008600a811f002e006401d80270056136405383131a9e0f641e5868b08c235bc00f803f05f6008419c8057191e010e3bf879f01c5008623088e311b220ac46b80d711c2233c2ee844f02ca00843cb887f07ca14fc107403f82b2309c01f80e308c2056403c8345068621f41b3804280f31184074838c807f056461384610e121ae446b80d711c221fc01f8349116a16ec021c4610ef604ac0178429078900fe22784611ade0e345d787870a861f544328b3f0ce6145401f402b89b21ba45b083130201009e01d8019003e005c00a807d00f200ac17d802b004e0f5c06383390086027403f81b111f22d744df876b0efe20644138c67118a2d4c4c0407f867225d447b807f038a28cc34482290559010e19c80270bf20f5c17a8dbf12a601fc05c8043051a120405b8357184e045c0518e3f18321dfa03fc97512f23374647402b80fe03842fc83d700561a242bf8b0317c6050a015c0b5004e078c05c819b02062314015821d02ba02ac21240b587ae23dc07988c3016a365434482ad0452270a079c28d043a05741de80ab0a5637aa070c09d004e237c47088cf038a1c3c3e6812680ff009c2fc83d71b7e254c136807f008602d405cc8270efe1e1c50687d5183207142a48af3196e252205ac94312ea25e46ca81c5089e) (ReplayFast.packedGroup 6 0xbec0a38077002e1ae4198811b061e01041148d0d184e0cbc17a84ef06e20b7c03c84bb005e24b44ac88e311220d1406a82b3136a24dc0fd87830e660ba2017c4bb0a9200d416f837106e60d84237811f00d2355c0bd805d10fa2a7414f8145140a00bc05f839e80bb177c25d8549006a0b7c1b88373068a2364469805d041a096c12c804d03fa30dc07e86f9019a310202ec5490eae1d4c3ea87f300b901a62ef877f0f061edc3a9849b1a4601a443f407991be25dc72f888d0416035454c40778656238444782b303ee082c582897e80e7000c0008019004a1a3400a8017023e0f6c00f8073085e01d66b6801505be27643bf8a0d155a0602039c015023e0d841b482fb0d720cc408d824a80d315243c287870f561f5402ecc5b133a1a7202cc8ab115227c444e401f89de17dc00f4043815a2602012c0490007006400b80010006008e27a85331a1219bc35a86b7005e12241d88db48007006400084f50dd22f5c00d8c6b12de0ddc0018b2f018a1a144b64019804a000400c802311d21a14021898a80470094474801b12e600540008019023e008c70e40259b1e0094000801900871bb45f740258002006400a811f12ae363c011c46109c617dc60b8bef076e05d46148319091a15c42b9826b07fa008c07840198032010c4748015023e000402480251c39010e00a811f000200640248d8f004b13bc2fb801f10060f1a00fc3b707f20fcc0578069004a008c6624019802a000408f8957003e0c6463183db01a2363c27a85f7076e00645b2401f92ae000427a801f11d2010c713807b1565010e00f88b30002005408f895705be23a434684f5002e1a144c585f7076e2cc400c83db160a2a8c0fb804305660e2c44b87810e0a2da200fc957000213d400f834719860d341a5882d10fe04f4153838106fe025404b81cb08c611642ad817c803f1a34000895709ea005c00f85f11b1e0edc551804300b20e2c340859c80b317c41db8aa30c2e15fc582868d0efe1e04506880f0dc61b0431e851519561704700849108ca00b41cd404380022c141db8015023e0d841b482fb1766009c0e888470d7a14c429a8b8a804f2ecc198832f023607ac15082470521007e4ab800109ea005408f83db1b1e17dc1db8b3100330fe41f980af00d215cc4b340178002005408f8337002e006400f868b09c6009c2fe8953090a084c36386cf0da206a41438d590ef611846a783b907aa35b40e2803f00b20bec02180a280b30d54078800f017e02f433984a90b16104c309855903560cd201fc8cf11ca0dbc6198d5c804f000400f84e30032005c00a811f042606a4013803f0632353c5238d5b0da20fb43bd403f8002006400f868b002e138c10981a900b2005419b803f05f60da4647877f141a319c02e86e50a8627541ea804a80bb0f744728cb305c62fe201fc461002a00041a98355140a0b646d3805d007e226443d81691159017619b88e315ae23946a98ce90cb90166000801f0032084c00b805912d6009e03b8bee803f006400b83370002005400f8075009201cc01380570b360174071402789de17f403b802680eb000400f801705fa13bc024405380aa0bea00fc0190002005408f805309de01d42fb801f00ef1b3c368828680eb01d402c8019154a005419b803f05f601540c4403f86a60d5401f40758002014c02c8015038a11bc00c833707ba226c46f88e311b2234c02a84bb0a920bec1aa8ad710fe081c16a83930f021e0c3c287870fba1ccc3d587d501a6267420d85df0c46316c1d6859080b3005c6b64053802e012602c8222807717c41714019802e000410986ed1c4217dc5f78019035213bc013c755076e1acc35583db07f2099c6ea4019800238842fb80170dda005408f801900b213bc00fc6b303861aaa00cc001002e1bb47108bef0bee0cdc00a80c509de1aac3468072802f000427a801f0dd22f5c00d8015023e005c2fb80c316ca2cc45f7896f0d1a000c4b4845f06320dbc445870f02be06dc3bf8d930721005e00084f5003e1ba45eb80150032047c0138533007600ac0ed801705f6069c05980e2802f15741aa81bb00ea0dbc5ae876b10321a1400b403b800213d400f86e917ae005400c833700920bec01d8357154a013e16f81c104160acc0d0403b8076012e342898680930cdc1a98355032a00fe66d82df05662982013ca8d0031007e000803f004e012400f85fd06b60d7410e853514f619c4700401f8096000401f80270092215400f898f03b624041b78337002a013c44b81b70211013e1db85fd0a6a0fdc5b480a91c02039c1ce4027800201242fb803f0032012c45980270a6a3804143867114f6013c152835a809f14d4700866b076e2da4065885506a2233437e8361009d009e16f8001076e0cdc00a835f112e009c4da82b3131e1e140fb86430baa1eac10085aa809f0edc2fb84f50a6a2da470081d101de05e40738671066a31ec0f58a7a80971a0400c40498316006201fcab50033031400080190dd21d5447280c311c614cc27a8015023e190c2e7803f0056076c46f88cf06de02cc38782fb0fde01dc56b403f866e00041ee80151136063417d835306aa2b5c43f807719d20d9201dc5971942301200cc337018a064c4168001002a00640ed88cf06de007c4728e2502da207c1ae877118522f6a00fc3b709ea2c141408115043e)) (q (ReplayFast.packedGroup 6 0x75400240198896114c1c1401788c62dea00ac2df0bca280a007c4550add001e47283d511bd000600a80010006005c35f800708de007447f836f003e26241db88e708fe003c4a88435010607dc0d7400f8006007447f8017000e007c4c48001001e232c1b7801502ea05744bd82fb00422d744c189bf00361dfc1ab8028801f001c0008003003e26241db801d11fe0dbc00a846f002e1afc007852b12a214cc29f84351aea16040418cfd184e0d2457081f711620e342f68783131a1d4c028400f800e0004001801f13120edc00e88ff06de005c0ba897b0042260c274800f1332124423180cb11ce35d437e80188043000c00e88ff06de27a400a401b89d2006c4cc86db08c635d200fc00315750076003846f002e000c0008015023e007400f80231196239c23f8025004214ec41e8e60804b000c00e800708de005c00083b70046232c473847f002a047c00f898306ae0d4c44a82fb06d201540d7897b03ee05d404189508047000c00a811f0002005c003801d003e260c0e2846f0d7e0a544738343004600842958951086a35d406a802480470a540018015023e000400b8007003a007c4c181c5076e008c26b846102ea12344a886d30196009667e83848047000c4738343002a047c0008017000e007400f8295130607144bd84bb0a92015417d8355112a03541c285fb01aa0d0c0e283b705b6354c15987830f0e07dc39987d5160a04a42b683db1b3d00860018015023e000400b8007003a007c4c1817515b225ec35c8052803f0edc29984dd09d2003c4cc84910cd611942318d750b5236f4016831d0fea07a4615401d80062af200dc4e90a6619bc3d1883c803336f4458401780061bc2007c4e90ce2160400e8998800f2a44001c001002a047c00185fd000e138c007846105fa121400b802b1a9e0f5400c817500be14ec295853f0d9a33f45c540198002001c00a811f0006138c00782fd002e00ac6a783d507961a2c35f84611ade0064017801f00360ce41a282fb0042008c44840218d7e1a2c2308d6f0042224c011c53f0152023a010c36f032d006e230801a803f0054000811f0006001c271800f05fa005c0158d4f07960f54012801991ca238c467836f0031005e00080030bfa001c00784850d1634ec2718e2102ea005c34086ed076e149c298857319220ff467e860b04ce29ea00bc0010006001c2fe8485002e1bb200dc36f1bda323c2a1877f00d612a200bc003000e1a2c00084e311d2009c1b7800f08c20bf400a811f1c420edc246811907aa30a4712887f103e06dc1a68b76801f000c00380010bfa003c1098d1f0351001e00080030bfa007c344801b0eaa34ec0038017076e2c14551825f0d9a35fc2328e00802f000400d8007002e008c00a802f06de00d46b640078006007c3448001003634ec3aa8007002a009c0108e171c420edc08a8b05043e085c133839b170a11942b98e00804f001c1ba401f8002000c2fe801707b6006c277801f0046009c1db81bd07e601942118d97050d009e017836f004e005401ac9e9031100be00381ba804f000400b801b003e008c47080258002005c0118056803f001c00a801f1c2e0dd4010c36f004227a44be40218d02237c25d8086803f000400d84ef07b6000c2fe8e21076e06f41f9801f0cd6375470082670ae61aca00fc3b709de17f435586b10ae6099c52c8e008037001c00d8015023e23d44b4836f0206003c00f80451b0a050200fc01b0002000c2fe801709ea1ba435586670db210b436b8529106e18ac558400f824a1a0411140078002000c34683131a76076c02440038002005408f8003004a007c0038d4f07960f54007889d06de008418c8c16804322bc4568019946a3482007c001003e005408f8003004a001c6a783d5003213bc00b80430632305c6ad83ed0ef614fc00782fb1d3e013c01f400f838a0b7c007836f1bde233c440820b0565003e6d382df13b21dfc3c187850f0e26fc5068c330ea61eac49888fd130e083415e8099009a02945788021168a01bc30b88c903ee03e2003c025003e118400080190d1613bc0018017002a00bc00788ab115e071444d800717de05d429d852b0d8a21343e0400788c2000400a811f004e001c17d89d717e900be01d8bf8801f009400f84610d16000427780030032005408f800f17de05d402f853b0a5614fc362884d1715003e00a80030002006400f802508c21a2c2778017023e009c6b6800705f60b7c4ec877f141a319c0258e24800f11846b78a05000e14fc7018403011e182c1538638800f1ae4017858b001e001c0f980f1007a037a017c4130c26037c19980bf0461009e1b0836905f61ae4502815b065d007e000802509de005408f80270632007c3448bf6803f00040128015023e009c001805907b6007c03a836f036637ba013c02500060064000868d00e617c401388ab115200d435c802f115a0edc2bf8aa313b618c40e74035802a0bec44f8054805f068c013c025000201cc3aa85f1003213bc00b8027005e16341db8aa30d9a1b0c31886331c02124423180cb04421bf43d4402f802a00bc01382df13b21dfc5068e7b004e00bc00a82df13b21dfc5068aad030500be0018d6c804f000403985f1004a006400b8015023e0d841b482fb0d7200bc1db8b05004e2a8a017c0150002000c01280190d1a01cc08f836106d2) (ReplayFast.packedGroup 6 0x235c05984bd079a0032005c0010b1a019c00284930622047c12780a700d6084c46e802f079a2b6c00580a10fc21fa440c8c7480cf0314024804b000a124c1eb8dc70165012600180f480670f0410f8032800b038400284e709b61eea002c31101c21a4c0898a77012e001459b80490181001607083110136021c033872502760014034409781c20c4404d808701a2019c05680bb015e025c5d640af815a019c070819d015e038c59b846701e5038e056806701760c44070809b010e034404bc0691b322ac2002c6930009019e05680e102260c440a6806700c2026c12080870206025a057c0ad01c21a4c089831101c6026c120808701de274404b80af020706ac0348bac81df0184078814c815b00040708113015a034456240e1804e237a067c55b019d02be03380e10299016607880ef012d012e033804b00b201ac05740b788ca0302050c0db0186274a00fc36f003d01de0378081160602dc063404f89e22662017c8dd10ba226c46b805911c5007e2a484b913d234443e687ff0cf21a5c33b867b155a207c40e87710f7a0bdc24a85e50b5e007c01780a0803f27a468887ff0cf212e433b867b155a207c3b882f70d2e17942a4881d0f7a12542d7802f021634443ff84b90cea19ec556881f0ee20bdc11486970a9220743de8495079616bc47485cd00ee09943bc88170f9a1d7c34a8d510ace1c6c1ef801f056a0ae415b86590ca61ad43048103066e013c1908ad105f6059c14e8ad6821712e468887ff155a207c3b882f704521a5c2e68549103a1ef424a85af079601dc31e84930936206c3e6810b0ace0f7c00f83d105721e4432c844d0c0e0322085c9e91a221ffc33c84b90cee19ec556881f0ee20bdc34b85e50a9220743de84950b5e00be28a88e311ba217444d802f0bc6235a027c33706aa013c17d40a19aa202842b340fd81fa154a084c5fb14f5015e282815d06fa030a002c057022600144e840af814e04340574107889e133401f40ff8a4a03fc3e2410588c603a44cc410386fa1b5a04fc0270189013e04f804e8203027c69e40ff813e1bca07ec09f0df5032604f878a817f027c3814055813e1c62016c5e3114500460008ac50d6e1ad43368dc5020601540008a9f002214ec0c384af0192173434b8809136e19ec008853b0d6a1adc6e2866f091e00b435c88d1189e22d417580bf1476039443f8c4d10b9004635a86b71b8a00b400880130169032602a86b50d6e371407e405d804e235a016c6b70d6a19bc01680090a76123a02ac05501fe17ec46b86b50d6e3714336805d00aa03fc2fd88bd0d72241c0408341019103fe02a86b50d6e371433685a30b4e2c0c31886c902ee00440c3877d186213bc07f40558d6a1adc6e2866d00aa168c2d38b030c6205dc08040558d6a1adc6e2866d00aa040e2d48631017b004400980090169015604085f90d6a1adc10f821704c609a405e80550a76040600880b4817b1ad405e853b12a219ec64240bd8b9a1ad435b8dc50d72199c337848f000219ec46887e910ba190c05e830d119e32945d88b1880ab1ad435b8dc50cde061c24780db09b6039402a40ff8d6e19ec6ba40fd8d6e1ad433685a30b4e18c431980fb8026372207cc07b00de2b8204fc09f11b100de278803681e715742ac40cf8af2033a078c1d5019d03be0e680ce81d3149c06740e789aa033a071c4e1019d038627b80ce81bf14c406740dd8a6a033a06dc4ed019d030e29980ce815713a4067409d8c562b8203fc631013900be03f802e813f000c33d896080eb01d404f8609015502e61db84f1017100de1db8067006e016410b821f00d6030c23080d981ca1232065c5830195035e0378672819f033c47040d586922d6a022c4f10089023604680d380fa19ca068c04b00d2358a067c003107d00be278802e80bf044404b402f80be00ba01dc05f007500c602f8030808b017c022403780be00da066c05f1051032e02f839e818f017c20740c380be29ca060c05f073902fe02f84048177017c53640b980be294204bc05f012d02de0498076816b017c202840f0822000c73c8aee80ab36c43f1402f805e0152026c04d00a900d601a8054816736fc02a40b1845e0152057c1f100a902b672b805481572a8c02a40a9977a0152053c2f100a902962d68e24814735fc02a409f9822015204ec3b300a9026657c8054812b2c1402a4093847e0152047c24500a902362c38054810f090c02a40838d1e0152040c5ef00a901fe2fa805480fb1a4402a407b8bda015203cc5cb00a901de2e2805480eb170402a40738b5a1952037c57f00a901ae2d683da80d316b41ec40658b5a180202fc0010cf620b202ec21d1c890166278813880af13945c6405591720002029c46109b6122a027c363136e1dc43bc8963071a0bdc190818f056e027c1298d5f026d01062448c970106118c020404d8afe2c9a025c06709b60c4434981131ac629dc060814a809311a408784aa808b00dc2fd81391606085c1cd40438cf62a22020c631007900fe16d86971002199201ec415002600240088399073a122201dc37902c900d63478de4805f15fc58289991606085c310402b958e0002014c6750001009e33d8000804b1de43b882f7064208a42d940038d2a000a011c1bf06920e4a010c6b90db1007e24b8495020e0aaa00ecdd90295006e0f48308800b))) (q (q (ReplayFast.packedGroup 6 0x2d2a00bc10500ea042200ac51500bd002e0e48005813e000c000801f01760044017803100fa001401e80350076012406180db0142018c03f8017066e0b6c05a808f011a002c31e867b005a237c46b889b097a00546ce800706c206b4402830f0f5604443318447019d012601d80bb0092145406c867b117e235a027c8d70146226a024c0bb006200f4024404d8022016a024c01100fe0df436a403d80fa017201dc02f008a0122019c0d900a500c605d807b007a013c1eb8031002200cc03f8017066e19ec01d401d80c6122c00e806b012d00ee46f88cf11ae226c25e836f002900ce05d807b007a013c1eb8031003e19ec00c80f5007500c601780c301b6018c050806f010200cc03f804d013200c408e4033810200bc06d841301d2031c03b8093021e00ca03fc10d022602f203dc0cb009f038405d4049803e02ec017810109e201ec04a807f013a003407d40338ca60b0409f401f817601bc0718033003e01f4027804880d30364073805e803f02ec05880e301f200440008069003e005c19b867b0077069c467889b11ae23442ce801515fa12f43bf809b11bd007e0348001017602c407180f9005e19ec467889b11ae234400f8b090076237a034c0bb01c6004406f80f706fa005a002c02f008a001202dc10d02262dea027c463016e03c4047807501ba004a017c001004e016c043807d0056013c017810d022602f402ec463009100be008802f007a00b4054805d002e226c19b8085002a02cc624404f80b6021c03e801100de013c0868113015e2dea027c05b0056134402e8011005e03e444d88d70bd2071416a8b4b14020364027405d804e004402e80f1011e01d406e80c10119017603780e3006601f405b804880b70004043806901c200ac064805d007b030c07c805b015601fc089803c81c3004401ac06f00690176054805d0bc61a5c3ff8cbb01c1032e06589ec80d3021c064801f0cf601bc00880688197007c74840bb8f7e02ea016c5e50059010e065804280af015c021407980f2010a044c089008500160028042805f00bc0214045808a010a036c06d008502e605c804281c7038c02140b18162010a019c033008503de07b804280eb01d402141038206010a02fc05f00850126024804281f303e402140118022010a02dc05b008501de03b8042813b02740214037806e010a03fc07f008502060408042809b0134021406f80de010a04cc099008501ee03d8042812b0254021411f9596010a08ec5a30085010602080428237325c021406380c6010a079c0f3008504666e2804281e303c4021411798a2010a08acc310085044e3158042821f085c021410d8c62010a085c3bd008504262d28042820b160c0214101876e010a06ac0e501da1fa2038c07102e1032601388ce801f159c0078544801719c4230800a8077118426d803a8183118c5f240ad81aa1fa202ac0550c521874064404380860002027c337080603d2010c3491325006600088d70086008403784ff0d72234c4158001013e118c295804f119e02b400388050f560062056c06f097a01a601a88de80330dbc00085e305b61ffc4048a0d136e2bf41c8833703222dbc00c404f80fa06e2010c4ff0d72234c41580010042235c03485d70c860b6c04f852b009e198c32f8453083a18745b78101066e2932027c09f00021fbc3f98a0d13fe001c26684bd18c2237c2a180c10159008600086950ba2027c231852b009e016c42e837d16b202cc01040c5818a027c33a82db010a23a432f80d901661ae45b7405380c2014a074c0e90e5903ae0b1816081cf039c08240d98a7e0412059c355020901661888058813b160404e404581720112002c0050166124c1eb40d5816e0362069c46301b603a424540af88c61adc06940a9823e19ec068403b80761ffa044c3bb015d021e56d8000810b06dc06a406d88c2135c6e8406181d6041202fc011010901161db804501ca1194678402f81660204043806f00fa02a4581802e80b301640a7814900c2017a035c06d011201aa02bc00300ad04160018ad1112903be2c480ef0c2900ce72a803280af015c01940fb852a03ea06ec0dd0065040e0ae803281ef141401940b1816200ca07ac295067503ce175803281e309bc01940ef850a00ca073c3570065038e319803281bf0d4c01940dd8b121cf206bc58904760a2c0fa40378bf600da068c0c510b902e633882a90171028e58488011c6d02166398032805f118423280b707ae028c017401781861b6a003c00311ce1a5c2e6800311ce19d447480430f76178c2e888d700de03e403f8007013a30c400b808500b5020e00488ce80eb08640194007876e237c003808300e9031600188e709a2130426584d311be237446b80bb018605d402140c18d26020c467836f186502ee00189ac815f394c019407580de01d2025c36b00961dfa04dc461013502b607389d4814f0f345c0409b81ce00ea04bc1491bae052a00cc0190cc9005e008807d002e035a042c01f119d01e63498daa80d71194230811c80cf1184073848a80b702ac082404b938a08ca007c1c7001d012600880d680673a34000402f8b060422006c52b15f5002e1eb80788013012403383110016016c10f821311ba036c0768af500c6053c019846308f6037c06e80f1001218b4042400b801603dc00080050926084c46e804b07ae) (ReplayFast.packedGroup 4 0x4425784b9099a1e0c33d875311ae237c080846100da003406a8115023601e40fb8051119d00560028007004e176416f8adb002a19ec00788d6802b06fc67a8199066e0052007c02b01c6040427880b9011203cc05640078cf600ac0028061004e1764127802908de234c41588e900d200cc06c88df006212e446b804f000e113c1e686450c7e1ffc403803f0f6e1f543148b8101fe003a013c0050056009c2e8802d05b60d2467a867b11ae011444d402d8cf600ac0028adb004e06fc44d8035006e235c2668199000e14544048103136e127c4684027800a00ac03085d1005e2b6c008803301b200c40168337004e2dbc08388d6805b00b433d80358056020c44d402d8cf6235c01684cd000d00c601584f1023d00b600288050f5620244db87ff0f6e174402588d31056235c46f802d099a029a017c06915b500b600282db0ba20db43f280551481007e00f800480570014000802b005a00bc0db83490c86174416d8b5b16b20e4c26984c1149a1dfc3c0878506e20dcc4e28a0d0e821eac02380390b623184331865f079e107430e879501fa02fc280850300e100be0028001013e009c06880070ffe283463388d100ae2b6a016c00500021744321802d0056009c06886970ffe201450687ab18ce0314468402d813e01a4043401f8bb2)) (q (ReplayFast.packedGroup 3 0x3c0328016801319ec0158005000e2b6c061800d01ca03b40218061113600d43f4836f18661dfc010810305360014015810f0012001c0618103034e23440528025103d0036002802b000e036c00180d3002a093c56d80110142030c018806300ce12442458ac9001a0194066810b023219ac026810903d607a430a8073059a022c048801b061e117409980ce801b000c18d800c802b2b6c54f80050056001c06180d301b6124408c8117066e190c245866b009a028403180cd0022043c06b805900e62e9c077828f05b6069c526400d8056001c06d89d300ce0072003c001005600140138007002a0b5c56d801f0046) (ReplayFast.packedGroup 2 0x4f80010cf600ac002800d00c2002412780e501da1fa456d80030692004416f80430c86002c2cb8a4d11a20d840038101021600640098115051e185419a8073012203aa003c02b000e030c06d8b6d008207a400d812f061d000e002800301c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472822 : (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) p2472822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h56 h58 h63 h89 h90
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3860,(R u1 Z17 1),(R u1 Z17 1)⟩,Z871,(R u37 (R Z1888 u5 5) 37),(R Z2698 u120 120)⟩,⟨⟨Z293,Z3963,Z293,Z293⟩,Z1051,Z2154,(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z500,Z4048,Z500,Z500⟩,Z1373,(R u37 Z2278 37),Z3327⟩,⟨⟨Z699,Z4148,Z699,Z699⟩,Z1591,(R u121 Z2519 121),Z3615⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3895,(R u1 Z45 1),(R u1 Z45 1)⟩,Z909,(R u101 Z1932 101),(R u56 Z2765 56)⟩,⟨⟨(R u7 Z343 7),Z3986,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1109,Z2200,Z3088⟩,⟨⟨(R Z567 u28 28),Z4085,(R Z567 u28 28),(R Z567 u28 28)⟩,(R (R Z1469 u25 25) u61 61),Z2344,Z3390⟩,⟨(R u71 Z742 71),Z1712,Z2586,Z3660⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3921,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z948,(R u101 (R u71 Z1997 71) 101),(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨(R u65 Z422 65),Z4008,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1165 71),Z2233,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z588,Z4105,Z588,Z588⟩,Z1505,Z2375,Z3452⟩,⟨(R u32 Z775 32),Z1758,Z2641,Z3733⟩⟩,⟨⟨⟨Z184,Z3944,Z184,Z184⟩,Z999,(R u121 Z2093 121),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z465,(R Z4027 u90 90),Z465,Z465⟩,(R u56 Z1201 56),Z2256,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z647 u69 69),Z4126,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1553,Z2442,Z3528⟩,⟨Z811,Z1825,Z2663,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,(R u65 Z23 65),(R u65 Z23 65)⟩,Z878,(R u101 Z1892 101),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z320 71),Z3970,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1060,(R Z2164 u122 122),(R u121 Z3027 121)⟩,⟨⟨Z515,Z4054,Z515,Z515⟩,(R Z1389 u89 89),(R u101 Z2307 101),Z3335⟩,⟨⟨Z703,Z4155,Z703,Z703⟩,(R u32 Z1609 32),(R u121 Z2532 121),Z3619⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3902,(R u65 Z67 65),(R u65 Z67 65)⟩,Z917,(R u101 Z1937 101),(R u56 Z2769 56)⟩,⟨⟨(R u71 Z362 71),Z3991,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1123,Z2219,Z3098⟩,⟨⟨(R Z572 u28 28),Z4089,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1487,Z2358,Z3425⟩,⟨(R u71 Z749 71),Z1727,(R Z2592 u122 122),Z3666⟩⟩,⟨⟨⟨Z156,Z3926,Z156,Z156⟩,Z964,Z2022,(R u63 Z2817 63)⟩,⟨⟨(R Z436 u89 89),Z4012,(R Z436 u89 89),(R Z436 u89 89)⟩,(R u71 Z1172 71),Z2238,Z3192⟩,⟨⟨Z595,Z4109,Z595,Z595⟩,(R u32 Z1514 32),(R u63 Z2388 63),Z3501⟩,⟨Z785,Z1763,Z2645,Z3754⟩⟩,⟨⟨⟨Z188,Z3949,Z188,Z188⟩,Z1011,(R u121 Z2106 121),(R u121 Z2936 121)⟩,⟨⟨Z477,(R Z4032 u90 90),Z477,Z477⟩,(R (R Z1232 u96 96) u120 120),Z2260,Z3302⟩,⟨⟨Z664,Z4132,Z664,Z664⟩,(R u63 (R u32 Z1557 32) 63),(R Z2458 u64 64),Z3572⟩,⟨(R u65 Z840 65),Z1843,Z2667,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,Z882,(R u101 Z1899 101),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z330 71),Z3974,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1072 u69 69),(R Z2169 u122 122),(R u121 Z3040 121)⟩,⟨⟨Z525,Z4058,Z525,Z525⟩,Z1428,(R u101 Z2317 101),Z3351⟩,⟨⟨(R u7 Z713 7),Z4165,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2564 u49 49),Z3644⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3906,(R u65 Z71 65),(R u65 Z71 65)⟩,Z926,(R u101 Z1941 101),Z2796⟩,⟨⟨(R u71 Z368 71),Z3996,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1127,Z2224,(R Z3102 u122 122)⟩,⟨⟨Z576,Z4093,Z576,Z576⟩,(R Z1496 u89 89),Z2366,Z3433⟩,⟨(R u32 Z764 32),Z1749,(R (R Z2615 u49 49) u59 59),Z3707⟩⟩,⟨⟨⟨Z160,Z3934,Z160,Z160⟩,Z971,Z2029,(R (R Z2853 u120 120) u127 127)⟩,⟨⟨Z444,(R Z4018 u90 90),Z444,Z444⟩,(R u32 Z1187 32),Z2242,Z3200⟩,⟨⟨Z599,Z4115,Z599,Z599⟩,Z1534,(R u63 Z2401 63),Z3509⟩,⟨Z797,Z1788,(R u56 Z2652 56),Z3760⟩⟩,⟨⟨⟨Z261,Z3953,Z261,Z261⟩,Z1019,Z2135,(R u121 Z2942 121)⟩,⟨⟨(R Z487 u90 90),Z4038,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u58 Z1307 58),Z2264,Z3317⟩,⟨⟨Z676,Z4137,Z676,Z676⟩,(R u63 (R u32 Z1562 32) 63),Z2464,Z3579⟩,⟨(R u65 Z853 65),Z1853,Z2681,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,Z897,(R u37 Z1906 37),(R u56 Z2754 56)⟩,⟨⟨Z334,Z3980,Z334,Z334⟩,Z1097,(R (R Z2194 u41 41) u59 59),Z3083⟩,⟨⟨Z540,Z4063,Z540,Z540⟩,(R (R Z1441 u90 90) u96 96),Z2332,Z3384⟩,⟨(R u71 Z733 71),(R u101 (R u65 Z1692 65) 101),Z2577,Z3653⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3915,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z943,(R u37 (R u7 Z1971 7) 37),(R Z2802 u120 120)⟩,⟨⟨(R u1 Z389 1),Z4001,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1141 7),Z2229,(R u121 Z3138 121)⟩,⟨⟨Z581,Z4099,Z581,Z581⟩,(R u32 Z1501 32),Z2371,Z3439⟩,⟨Z771,Z1753,Z2623,Z3719⟩⟩,⟨⟨⟨Z179,Z3940,Z179,Z179⟩,(R Z992 u28 28),Z2055,(R u56 Z2871 56)⟩,⟨⟨Z454,(R Z4023 u90 90),Z454,Z454⟩,(R u32 Z1196 32),Z2252,(R Z3207 u122 122)⟩,⟨⟨Z628,Z4120,Z628,Z628⟩,(R (R Z1547 u90 90) u96 96),(R Z2432 u127 127),Z3515⟩,⟨(R Z807 u96 96),Z1814,Z2656,Z3764⟩⟩,⟨⟨⟨Z285,Z3958,Z285,Z285⟩,Z1023,Z2145,(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z494,Z4043,Z494,Z494⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2268,Z3322⟩,⟨⟨Z684,Z4142,Z684,Z684⟩,(R u63 Z1566 63),Z2483,Z3596⟩,⟨Z865,Z1868,Z2688,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3861,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z875,(R u101 Z1889 101),Z2700⟩,⟨⟨(R Z296 u69 69),Z3964,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1054,Z2156,(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z503,Z4051,Z503,Z503⟩,Z1375,(R u37 Z2291 37),Z3328⟩,⟨⟨Z700,Z4150,Z700,Z700⟩,(R (R Z1603 u96 96) u127 127),(R u121 Z2523 121),Z3616⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3896,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z911 u90 90),(R u101 Z1933 101),(R u56 Z2766 56)⟩,⟨⟨(R u7 Z344 7),Z3987,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1112,Z2205,Z3095⟩,⟨⟨(R Z569 u28 28),Z4086,(R Z569 u28 28),(R Z569 u28 28)⟩,(R (R Z1470 u25 25) u61 61),Z2345,Z3397⟩,⟨(R u71 Z745 71),Z1723,(R Z2588 u122 122),Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3922,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z952,(R u101 (R u71 Z1999 71) 101),(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨(R u65 Z424 65),Z4009,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1167 71),Z2234,Z3186⟩,⟨⟨Z591,Z4106,Z591,Z591⟩,(R u32 Z1511 32),Z2382,Z3458⟩,⟨Z776,Z1760,Z2642,Z3735⟩⟩,⟨⟨⟨Z185,Z3946,Z185,Z185⟩,Z1000,(R u121 Z2096 121),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z467,(R Z4028 u90 90),Z467,Z467⟩,(R u56 (R u32 Z1202 32) 56),Z2257,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z652,Z4127,Z652,Z652⟩,(R u32 Z1554 32),Z2444,Z3534⟩,⟨(R u1 Z814 1),Z1831,(R u56 Z2664 56),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,Z879,(R u101 Z1895 101),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z321 71),Z3971,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1062,(R Z2166 u122 122),(R u121 Z3028 121)⟩,⟨⟨Z519,Z4055,Z519,Z519⟩,(R Z1390 u89 89),(R u101 Z2311 101),Z3337⟩,⟨⟨Z704,Z4156,Z704,Z704⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2537,Z3620⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3903 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,Z919,(R u101 Z1938 101),Z2784⟩,⟨⟨(R u71 Z365 71),Z3992,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1124,Z2220,(R Z3099 u122 122)⟩,⟨⟨Z573,Z4090,Z573,Z573⟩,Z1489,Z2361,Z3427⟩,⟨(R u71 Z751 71),Z1728,(R Z2593 u122 122),Z3668⟩⟩,⟨⟨⟨Z157,Z3928,Z157,Z157⟩,Z966,(R u56 Z2023 56),(R u63 Z2821 63)⟩,⟨⟨Z440,Z4014,Z440,Z440⟩,(R u71 Z1174 71),Z2239,Z3194⟩,⟨⟨Z596,Z4111,Z596,Z596⟩,(R u32 Z1515 32),Z2389,Z3503⟩,⟨Z788,Z1765,Z2646,Z3756⟩⟩,⟨⟨⟨Z189,Z3950,Z189,Z189⟩,Z1012,(R u121 Z2109 121),(R u121 Z2937 121)⟩,⟨⟨Z479,Z4034,Z479,Z479⟩,(R (R Z1233 u96 96) u120 120),Z2261,(R (R (R Z3312 u96 96) u120 120) u127 127)⟩,⟨⟨Z671,Z4133,Z671,Z671⟩,(R u32 Z1558 32),(R Z2459 u64 64),Z3575⟩,⟨(R u65 Z843 65),Z1844,Z2675,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3880,(R u65 Z33 65),(R u65 Z33 65)⟩,Z890,(R u101 Z1901 101),(R u101 Z2745 101)⟩,⟨⟨(R u71 Z331 71),Z3975,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1075 u69 69),Z2170,(R u121 Z3041 121)⟩,⟨⟨Z529,Z4059,Z529,Z529⟩,Z1429,Z2325,Z3372⟩,⟨(R u7 Z714 7),(R (R u32 (R Z1632 u28 28) 32) u64 64),Z2568,Z3645⟩⟩,⟨⟨⟨Z87,Z3907,Z87,Z87⟩,Z935,Z1957,Z2797⟩,⟨⟨(R u71 Z369 71),Z3997,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1128,Z2226,(R Z3104 u122 122)⟩,⟨⟨Z578,Z4094,Z578,Z578⟩,(R Z1498 u89 89),Z2367,Z3434⟩,⟨(R u32 Z768 32),Z1750,(R (R Z2616 u49 49) u59 59),Z3708⟩⟩,⟨⟨⟨Z161,Z3935,Z161,Z161⟩,Z977,(R u56 Z2030 56),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z451,(R Z4020 u90 90),Z451,Z451⟩,(R u56 (R u32 Z1191 32) 56),Z2243,Z3204⟩,⟨⟨Z605,Z4117,Z605,Z605⟩,Z1535,Z2404,Z3510⟩,⟨Z799,Z1791,(R u56 Z2653 56),Z3761⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3954,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1020,(R u58 Z2136 58),(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨⟨(R Z490 u90 90),Z4040,(R Z490 u90 90),(R Z490 u90 90)⟩,(R (R Z1309 u25 25) u28 28),Z2265,Z3318⟩,⟨⟨Z678,Z4138,Z678,Z678⟩,(R u63 (R u32 Z1563 32) 63),Z2475,Z3589⟩,⟨(R u65 Z856 65),Z1865,Z2682,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3884,(R u1 Z39 1),(R u1 Z39 1)⟩,Z902,(R u37 Z1907 37),(R u56 Z2755 56)⟩,⟨⟨(R u7 Z339 7),(R Z3981 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1098,(R Z2195 u59 59),Z3084⟩,⟨⟨Z541,Z4079,Z541,Z541⟩,(R (R Z1442 u90 90) u96 96),Z2333,Z3385⟩,⟨(R u71 Z736 71),(R u101 (R u65 Z1698 65) 101),Z2579,Z3654⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3916,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z944,(R u37 (R u7 Z1973 7) 37),(R Z2803 u120 120)⟩,⟨⟨(R u1 Z398 1),Z4004,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1145 7),Z2230,(R u121 Z3149 121)⟩,⟨⟨Z583,Z4100,Z583,Z583⟩,(R u32 Z1502 32),Z2372,Z3443⟩,⟨(R u32 Z772 32),Z1754,Z2626,Z3721⟩⟩,⟨⟨⟨Z181,Z3941,Z181,Z181⟩,(R Z995 u28 28),(R Z2058 u120 120),(R u56 Z2878 56)⟩,⟨⟨Z455,(R Z4024 u90 90),Z455,Z455⟩,(R u56 (R u32 Z1197 32) 56),Z2253,(R Z3209 u122 122)⟩,⟨⟨Z631,Z4121,Z631,Z631⟩,(R (R Z1548 u90 90) u96 96),(R Z2434 u127 127),Z3521⟩,⟨(R Z808 u96 96),Z1817,Z2657,Z3775⟩⟩,⟨⟨⟨Z287,Z3960,Z287,Z287⟩,Z1025,Z2148,(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z496,Z4044,Z496,Z496⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2269,Z3324⟩,⟨⟨Z685,Z4144,Z685,Z685⟩,(R u63 Z1568 63),Z2484,Z3599⟩,⟨Z866,Z1869,Z2689,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R u65 Z21 65),(R u65 Z21 65)⟩,Z876,(R u101 Z1890 101),(R u37 Z2716 37)⟩,⟨⟨(R Z297 u69 69),Z3967,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1056,Z2158,(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z509,Z4052,Z509,Z509⟩,Z1384,(R (R Z2299 u41 41) u61 61),Z3331⟩,⟨⟨Z701,Z4151,Z701,Z701⟩,(R (R Z1604 u96 96) u127 127),(R u121 Z2525 121),Z3617⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3898,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z914 u90 90),(R u101 Z1934 101),(R u56 Z2767 56)⟩,⟨⟨Z360,Z3989,Z360,Z360⟩,Z1120,Z2217,Z3096⟩,⟨⟨(R Z570 u28 28),Z4087,(R Z570 u28 28),(R Z570 u28 28)⟩,(R (R Z1473 u25 25) u61 61),Z2354,Z3412⟩,⟨(R u71 Z746 71),Z1724,(R Z2589 u122 122),Z3663⟩⟩,⟨⟨⟨Z141,Z3923,Z141,Z141⟩,Z958,(R u101 (R u71 Z2000 71) 101),(R u56 Z2813 56)⟩,⟨⟨(R u65 Z428 65),Z4010,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u71 Z1169 71),Z2235,Z3187⟩,⟨⟨Z593,Z4107,Z593,Z593⟩,(R u32 Z1512 32),Z2383,Z3491⟩,⟨(R u32 Z777 32),Z1761,Z2643,Z3742⟩⟩,⟨⟨⟨Z186,Z3947,Z186,Z186⟩,Z1006,(R u121 Z2100 121),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z470,(R Z4029 u90 90),Z470,Z470⟩,Z1209,Z2258,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨⟨Z653,Z4128,Z653,Z653⟩,(R u32 Z1555 32),Z2453,Z3564⟩,⟨(R u1 Z817 1),Z1839,(R u56 Z2665 56),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,Z880,(R u101 Z1896 101),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z322 71),Z3972,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1064,(R Z2167 u122 122),(R u121 Z3029 121)⟩,⟨⟨Z522,Z4056,Z522,Z522⟩,(R Z1391 u89 89),(R u101 Z2313 101),Z3339⟩,⟨⟨Z705,Z4159,Z705,Z705⟩,(R (R u32 (R Z1629 u28 28) 32) u64 64),Z2541,Z3632⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3904 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,Z922,(R u101 Z1939 101),Z2786⟩,⟨⟨(R u71 Z366 71),Z3993,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1125,Z2221,(R Z3100 u122 122)⟩,⟨⟨Z574,Z4091,Z574,Z574⟩,(R Z1494 u89 89),Z2362,Z3428⟩,⟨Z758,Z1734,Z2594,Z3670⟩⟩,⟨⟨⟨Z158,Z3930,Z158,Z158⟩,Z969,(R u56 Z2025 56),(R u63 Z2824 63)⟩,⟨⟨Z441,Z4015,Z441,Z441⟩,(R u71 Z1175 71),Z2240,Z3198⟩,⟨⟨Z597,Z4112,Z597,Z597⟩,(R u32 Z1516 32),(R u63 Z2392 63),Z3505⟩,⟨Z791,Z1773,Z2647,Z3758⟩⟩,⟨⟨⟨Z190,Z3951,Z190,Z190⟩,Z1017,Z2112,(R u121 Z2939 121)⟩,⟨⟨Z481,Z4036,Z481,Z481⟩,Z1305,Z2262,(R (R (R Z3314 u96 96) u120 120) u127 127)⟩,⟨⟨Z674,Z4134,Z674,Z674⟩,(R u32 Z1559 32),(R Z2460 u64 64),Z3577⟩,⟨(R u65 Z847 65),Z1847,Z2676,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3881,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z891,(R u101 (R Z1904 u69 69) 101),Z2748⟩,⟨⟨(R u71 Z332 71),Z3977,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1076,(R (R Z2191 u41 41) u59 59),Z3052⟩,⟨⟨Z535,Z4060,Z535,Z535⟩,Z1430,Z2329,Z3373⟩,⟨(R u7 Z719 7),(R u37 (R u1 Z1666 1) 37),Z2570,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3908,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z938,Z1958,Z2798⟩,⟨⟨(R u71 Z370 71),(R Z3999 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1129,Z2227,(R u121 Z3136 121)⟩,⟨⟨Z579,Z4097,Z579,Z579⟩,(R Z1499 u89 89),Z2368,Z3436⟩,⟨Z769,Z1751,(R (R Z2618 u49 49) u59 59),Z3715⟩⟩,⟨⟨⟨Z164,Z3936,Z164,Z164⟩,Z986,(R u56 Z2031 56),(R (R Z2857 u120 120) u127 127)⟩,⟨⟨Z452,(R Z4021 u90 90),Z452,Z452⟩,(R u32 Z1193 32),Z2250,(R Z3205 u122 122)⟩,⟨⟨(R Z621 u5 5),Z4118,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1536,Z2409,Z3512⟩,⟨Z802,Z1799,(R u56 Z2654 56),Z3762⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3955,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1021,(R Z2139 u41 41),(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨(R Z491 u90 90),Z4041,(R Z491 u90 90),(R Z491 u90 90)⟩,Z1341,Z2266,Z3319⟩,⟨⟨Z680,Z4140,Z680,Z680⟩,Z1564,Z2478,Z3591⟩,⟨(R Z859 u89 89),Z1866,Z2683,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3885,(R u1 Z40 1),(R u1 Z40 1)⟩,Z903,(R u37 Z1908 37),(R u56 Z2757 56)⟩,⟨⟨(R u7 Z341 7),Z3982,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1100,(R (R Z2196 u41 41) u59 59),Z3085⟩,⟨⟨Z545,Z4080,Z545,Z545⟩,(R (R Z1446 u90 90) u96 96),Z2340,Z3386⟩,⟨(R u71 Z739 71),(R u101 (R u65 Z1703 65) 101),Z2580,Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3918,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z945,(R u37 (R u7 Z1974 7) 37),Z2806⟩,⟨⟨(R u65 Z415 65),Z4005,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1148 7),Z2231,(R u121 Z3150 121)⟩,⟨⟨Z584,Z4103,Z584,Z584⟩,(R u32 Z1503 32),Z2373,Z3445⟩,⟨Z773,Z1755,Z2630,Z3722⟩⟩,⟨⟨⟨Z182,(R Z3942 u90 90),Z182,Z182⟩,(R Z996 u28 28),(R Z2060 u120 120),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z456,(R Z4025 u90 90),Z456,Z456⟩,(R u32 Z1199 32),Z2254,(R Z3210 u122 122)⟩,⟨⟨Z635,Z4122,Z635,Z635⟩,(R (R Z1549 u90 90) u96 96),Z2435,Z3524⟩,⟨(R Z809 u96 96),Z1818,(R u56 Z2659 56),Z3776⟩⟩,⟨⟨⟨Z290,Z3961,Z290,Z290⟩,Z1028,Z2150,(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z497,Z4045,Z497,Z497⟩,(R (R Z1366 u28 28) u59 59),Z2270,Z3325⟩,⟨⟨Z687,Z4145,Z687,Z687⟩,(R u63 Z1569 63),Z2487,Z3613⟩,⟨Z868,Z1870,Z2693,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3863,(R u65 Z22 65),(R u65 Z22 65)⟩,Z877,(R u101 Z1891 101),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3968,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1058,Z2161,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z512,Z4053,Z512,Z512⟩,(R Z1388 u89 89),(R u101 Z2304 101),Z3333⟩,⟨⟨Z702,Z4153,Z702,Z702⟩,(R u32 Z1608 32),(R u121 Z2529 121),Z3618⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3900,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z915 u90 90),(R u101 Z1936 101),(R u56 Z2768 56)⟩,⟨⟨(R u71 Z361 71),Z3990,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1121,Z2218,Z3097⟩,⟨⟨(R Z571 u28 28),Z4088,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1475,Z2356,Z3415⟩,⟨(R u71 Z748 71),Z1726,(R Z2591 u122 122),Z3665⟩⟩,⟨⟨⟨Z155,Z3924,Z155,Z155⟩,Z961,Z2011,(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨(R u65 Z431 65),Z4011,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1171 71),Z2236,Z3188⟩,⟨⟨Z594,Z4108,Z594,Z594⟩,(R u32 Z1513 32),(R u63 Z2385 63),Z3500⟩,⟨(R u32 Z778 32),Z1762,Z2644,Z3746⟩⟩,⟨⟨⟨Z187,Z3948,Z187,Z187⟩,Z1010,(R u121 Z2102 121),(R u121 Z2935 121)⟩,⟨⟨Z473,(R Z4031 u90 90),Z473,Z473⟩,Z1220,Z2259,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨⟨Z654,Z4129,Z654,Z654⟩,(R u32 Z1556 32),(R Z2456 u64 64),Z3570⟩,⟨(R u1 Z823 1),Z1842,(R u56 Z2666 56),Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3874,(R u65 Z31 65),(R u65 Z31 65)⟩,Z881,(R u101 Z1898 101),(R u101 Z2740 101)⟩,⟨⟨(R u71 Z327 71),Z3973,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1067,(R Z2168 u122 122),(R u121 Z3039 121)⟩,⟨⟨Z523,Z4057,Z523,Z523⟩,(R Z1393 u89 89),(R u101 Z2316 101),Z3341⟩,⟨⟨(R u7 Z707 7),Z4160,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R u32 Z1630 32) u64 64),Z2560,Z3635⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3905,(R u65 Z70 65),(R u65 Z70 65)⟩,Z924,(R u101 Z1940 101),Z2788⟩,⟨⟨(R u71 Z367 71),Z3994,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1126,Z2223,(R Z3101 u122 122)⟩,⟨⟨Z575,Z4092,Z575,Z575⟩,(R Z1495 u89 89),Z2365,Z3432⟩,⟨(R u32 Z761 32),Z1735,Z2604,Z3689⟩⟩,⟨⟨⟨Z159,Z3933,Z159,Z159⟩,Z970,(R u56 Z2028 56),Z2845⟩,⟨⟨Z443,(R Z4017 u90 90),Z443,Z443⟩,Z1182,Z2241,Z3199⟩,⟨⟨Z598,Z4114,Z598,Z598⟩,Z1525,(R u63 Z2394 63),Z3508⟩,⟨Z795,Z1787,(R u56 Z2648 56),Z3759⟩⟩,⟨⟨⟨Z247,Z3952,Z247,Z247⟩,Z1018,Z2117,(R u121 Z2940 121)⟩,⟨⟨Z484,Z4037,Z484,Z484⟩,(R u58 Z1306 58),Z2263,(R (R (R Z3315 u96 96) u120 120) u127 127)⟩,⟨⟨Z675,Z4135,Z675,Z675⟩,(R u63 (R u32 Z1560 32) 63),(R Z2461 u64 64),Z3578⟩,⟨(R u65 Z849 65),Z1848,Z2677,Z3826⟩⟩⟩,⟨⟨⟨⟨Z35,Z3882,Z35,Z35⟩,Z894,Z1905,Z2753⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3978,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1087,(R (R Z2193 u41 41) u59 59),(R (R (R Z3077 u28 28) u59 59) u64 64)⟩,⟨⟨Z538,Z4062,Z538,Z538⟩,Z1440,Z2330,Z3382⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1672 1) 37),Z2571,Z3652⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3914,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z940,(R u37 (R u7 Z1962 7) 37),Z2799⟩,⟨⟨Z386,Z4000,Z386,Z386⟩,(R u7 Z1135 7),Z2228,(R u121 Z3137 121)⟩,⟨⟨Z580,Z4098,Z580,Z580⟩,Z1500,Z2369,Z3437⟩,⟨(R u32 Z770 32),Z1752,(R Z2619 u59 59),Z3716⟩⟩,⟨⟨⟨Z178,Z3939,Z178,Z178⟩,(R Z991 u28 28),Z2033,(R u56 Z2869 56)⟩,⟨⟨Z453,(R Z4022 u90 90),Z453,Z453⟩,(R u56 Z1195 56),Z2251,(R Z3206 u122 122)⟩,⟨⟨Z626,Z4119,Z626,Z626⟩,Z1546,Z2421,Z3514⟩,⟨(R Z805 u96 96),Z1813,Z2655,Z3763⟩⟩,⟨⟨⟨Z284,Z3957,Z284,Z284⟩,Z1022,Z2144,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z493,Z4042,Z493,Z493⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2267,Z3321⟩,⟨⟨Z683,Z4141,Z683,Z683⟩,Z1565,Z2482,Z3595⟩,⟨Z864,Z1867,Z2687,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3886,(R u1 Z42 1),(R u1 Z42 1)⟩,Z906,(R u37 Z1912 37),(R u56 Z2764 56)⟩,⟨⟨(R u7 Z342 7),Z3983,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1102,Z2198,Z3086⟩,⟨⟨Z546,Z4082,Z546,Z546⟩,Z1447,Z2342,Z3388⟩,⟨(R u71 Z740 71),(R u101 (R u65 Z1704 65) 101),Z2583,Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3920,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z947,(R u101 (R u71 Z1988 71) 101),(R u56 Z2807 56)⟩,⟨⟨(R u65 Z418 65),Z4007,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1163 71),Z2232,Z3158⟩,⟨⟨Z586,Z4104,Z586,Z586⟩,(R u32 Z1504 32),Z2374,Z3446⟩,⟨(R u32 Z774 32),Z1756,Z2636,Z3724⟩⟩,⟨⟨⟨Z183,Z3943,Z183,Z183⟩,Z998,(R Z2061 u120 120),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z462,(R Z4026 u90 90),Z462,Z462⟩,(R u56 (R u32 Z1200 32) 56),Z2255,(R u63 Z3231 63)⟩,⟨⟨Z644,Z4123,Z644,Z644⟩,(R (R Z1552 u90 90) u96 96),Z2437,Z3527⟩,⟨(R Z810 u96 96),Z1824,(R u56 Z2660 56),Z3784⟩⟩,⟨⟨⟨Z291,(R Z3962 u90 90),Z291,Z291⟩,(R Z1046 u5 5),Z2152,(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z499,Z4047,Z499,Z499⟩,Z1372,Z2276,Z3326⟩,⟨⟨Z690,Z4147,Z690,Z690⟩,Z1590,(R u121 Z2516 121),Z3614⟩,⟨Z869,(R u37 Z1885 37),(R Z2696 u120 120),Z3858⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
