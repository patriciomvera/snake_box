import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2478386 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 125357211287616) (lf 141839281831940) (lf 141839281831940)) (lf 102816082665643) (lf 121510330671253) (lf 1007707)) (node (lf 11879587985) (lf 3691405331) (lf 1008927827197264028) (lf 3424537)) (node (lf 10404369013426501148690) (lf 4094009373) (lf 108203214782563297027211302) (lf 3424597)) (node (lf 8265006124671624741008) (lf 125908377182341) (lf 69826438291503) (lf 1245208))) (node (node (node (lf 13221666949) (lf 123159664394326) (lf 13221666949) (lf 13221666949)) (lf 90673421238059478307651620) (lf 5839167513) (lf 14093884496544902529118)) (node (lf 46731190542357) (lf 1098981675118133396) (lf 1144036915530088606) (lf 3375401)) (node (lf 88521223397517) (lf 35738356211743) (lf 66527500738601) (lf 3359079)) (node (lf 55528357437477) (lf 1044945627757707400) (lf 13651140118577370775602) (lf 139648446742556))) (node (node (node (lf 24740957921293) (lf 136354877866086) (lf 24740957921293) (lf 24740957921293)) (lf 3154468903) (lf 6376104027) (lf 141304291852480)) (node (lf 14295474325) (lf 1499289) (lf 6913040483) (lf 3473719)) (node (lf 6375596055) (lf 105015911309471) (lf 1117020816129196200) (lf 3375481)) (node (lf 15369281669) (lf 14832771277) (lf 16712114389) (lf 105564659515436))) (node (node (lf 1433745) (lf 35737416622121) (lf 6241869853) (lf 3195149)) (node (lf 963857191877664914) (lf 102816351084699) (lf 13134568226422340206628) (lf 3178821)) (node (lf 53330676293661) (lf 12953460897) (lf 1941613) (lf 3383707)) (node (lf 1035923583082487970) (lf 14698586323) (lf 16712130775) (lf 125356540198966)))) (node (node (node (node (lf 10872832132) (lf 139650862661696) (lf 10872832132) (lf 10872832132)) (lf 129205167022243) (lf 1098995421161226388) (lf 17114816747)) (node (lf 1204243) (lf 1466531) (lf 69825498701911) (lf 3326235)) (node (lf 120409073885339) (lf 12685107357) (lf 9076870068535266394310) (lf 3277149)) (node (lf 87650737709102135901454371) (lf 56630687899719) (lf 140203773485287) (lf 94568469331996))) (node (node (node (lf 22541129293829) (lf 136353804124246) (lf 22541129293829) (lf 22541129293829)) (lf 130303739125925) (lf 5839069209) (lf 14093884494345342271550)) (node (lf 10268876947) (lf 34638307581975) (lf 6510321697) (lf 3522857)) (node (lf 6936696433977169445004) (lf 34638576148527) (lf 13282196222757233557544) (lf 3211625)) (node (lf 11342749859) (lf 1794253) (lf 2007219) (lf 105564391079976))) (node (node (node (lf 9887797112474236461060) (lf 139654620758136) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 7449468967) (lf 104576584825608357357961242) (lf 3195139)) (node (lf 30238247673875) (lf 16711606441) (lf 6913024035) (lf 3440955)) (node (lf 10671579287) (lf 140200551833775) (lf 7315742763) (lf 3473785)) (node (lf 30239724216359) (lf 13758931085) (lf 2007253) (lf 123156845821996))) (node (node (lf 1140957193) (lf 35737416572945) (lf 6241820749) (lf 3244303)) (node (lf 1677910037) (lf 9224227824150619963546) (lf 128108474425541) (lf 3227975)) (node (lf 87046200935750735069642768) (lf 55530505183301) (lf 7315693645) (lf 3539327)) (node (lf 57727649128487) (lf 14698569875) (lf 17114783927) (lf 139650191573046)))) (node (node (node (node (lf 1409392645) (lf 126457259802696) (lf 1409392645) (lf 1409392645)) (lf 1417261) (lf 6376054807) (lf 16846119099)) (node (lf 10403094675) (lf 12550824099) (lf 12913153249393756520478) (lf 3522845)) (node (lf 981871590655615122) (lf 106115557073053) (lf 1908841) (lf 3342687)) (node (lf 11476983971) (lf 15436677319) (lf 1007735) (lf 109961632350236))) (node (node (node (lf 40134926082057) (lf 1835104) (lf 40134926082057) (lf 40134926082057)) (lf 8707709976289488486564) (lf 8120868937) (lf 9445881521099734106302)) (node (lf 14295408787) (lf 11437512784544503578646) (lf 123710025212065) (lf 3375405)) (node (lf 8117414157133615890572) (lf 69823216672799) (lf 136904835915977) (lf 3211631)) (node (lf 15369281699) (lf 1679437) (lf 2056419) (lf 123156577386536))) (node (node (lf 112710479126669) (lf 11745452199) (lf 14832853147) (lf 3326211)) (node (lf 10256777031044749778962) (lf 1384601) (lf 15369789603) (lf 3350935)) (node (lf 14966579351) (lf 1581121) (lf 16040960235) (lf 3375485)) (node (lf 10847144907794660253730) (lf 1513262256791060552) (lf 8121147447) (lf 136350985551916))) (node (node (lf 5435957257) (lf 97318390276241) (lf 123709890978005) (lf 3457297)) (node (lf 2214797321) (lf 35738222026797) (lf 8707908163813707907236) (lf 3244363)) (node (lf 123708011454623) (lf 11953868503918762827780) (lf 130307900350637) (lf 100065759117336)) (node (lf 10920688686960707141640) (lf 5704933445) (lf 9372063017957162926262) (lf 123157785346106)))) (node (node (node (node (lf 13221568645) (lf 123159530176596) (lf 13221568645) (lf 13221568645)) (lf 26941055082509) (lf 1108007568553951382) (lf 1711434935858593852)) (node (lf 7748434236364146507923) (lf 1548453) (lf 140202833862815) (lf 3522851)) (node (lf 85837127663781805736280084) (lf 35738356244527) (lf 66527500755017) (lf 3391845)) (node (lf 1351717) (lf 128106595147973) (lf 1007699) (lf 125354795368476))) (node (node (node (lf 110511187435657) (lf 1867876) (lf 110511187435657) (lf 110511187435657)) (lf 3288719403) (lf 6510157849) (lf 9408965512754617893054)) (node (lf 117108257235077) (lf 12819292311) (lf 9445746397716005126304) (lf 3309873)) (node (lf 6375612447) (lf 140200686117051) (lf 136904835899561) (lf 3482023)) (node (lf 125905424130181) (lf 7315628109) (lf 1859763) (lf 136350717116456))) (node (node (lf 918828891648401540) (lf 16040452263) (lf 9224371956933029675162) (lf 3178761)) (node (lf 118209782161559) (lf 1531963) (lf 1053968771944571042) (lf 3473729)) (node (lf 35736342749209) (lf 1441187619047702560) (lf 16040943843) (lf 3473789)) (node (lf 127005875314855) (lf 114912656949392) (lf 7986798647) (lf 109963377180726))) (node (node (lf 11879456909) (lf 864788446778294416) (lf 123709890928797) (lf 3211543)) (node (lf 1269787) (lf 4094124061) (lf 1892455) (lf 3490125)) (node (lf 123708011454621) (lf 117111478853765) (lf 130307833036972) (lf 116558433779736)) (node (lf 10920940892388331913224) (lf 6241820693) (lf 1153058410315284712) (lf 109964048269376))))) (node (node (node (node (node (lf 1204357) (lf 126456722931776) (lf 1204357) (lf 1204357)) (lf 102815948431523) (lf 1098999269653364932) (lf 1007675)) (node (lf 14027071633) (lf 3959840787) (lf 995415378645057692) (lf 3522841)) (node (lf 87421711769747) (lf 12953559227) (lf 128108608643271) (lf 3539285)) (node (lf 1335331) (lf 1026932878649892996) (lf 1648378493627318318) (lf 136349643374616))) (node (node (node (lf 13221798021) (lf 125358687682646) (lf 13221798021) (lf 13221798021)) (lf 90673421238059478307651596) (lf 8120967255) (lf 14093884496544902529086)) (node (lf 46730922074117) (lf 1499191) (lf 1843297) (lf 3408169)) (node (lf 121506572230805) (lf 69823350956087) (lf 57731139051561) (lf 3424615)) (node (lf 55528088969221) (lf 1044949476249731208) (lf 2056437) (lf 94569274638376))) (node (node (node (lf 24740957888517) (lf 139653412798566) (lf 24740957888517) (lf 24740957888517)) (lf 4228243499) (lf 6241869851) (lf 141304291655872)) (node (lf 14295408773) (lf 2039991) (lf 7181475939) (lf 3522871)) (node (lf 10805829787) (lf 140200551866551) (lf 1925227) (lf 3408249)) (node (lf 8412490009117514285188) (lf 15906513101) (lf 2040053) (lf 109962706092076))) (node (node (lf 1433759) (lf 35737416605737) (lf 6510321749) (lf 3260685)) (node (lf 963870386419859607) (lf 7010609527555859234970) (lf 13134550210374361710628) (lf 3227973)) (node (lf 35736342700049) (lf 17248559281) (lf 7315742821) (lf 3408255)) (node (lf 1035927981531660455) (lf 14295916691) (lf 16712130743) (lf 126456051843126)))) (node (node (node (node (lf 872488965) (lf 116561655005256) (lf 872488965) (lf 872488965)) (lf 837765199746654370) (lf 9003002017000365523092) (lf 17114816731)) (node (lf 1812127763) (lf 1466515) (lf 69825498701855) (lf 3375389)) (node (lf 102815008776339) (lf 103916399599773) (lf 9076870068535266394278) (lf 3211615)) (node (lf 11208532131) (lf 179226167279687) (lf 140203773485231) (lf 100066027552796))) (node (node (node (lf 22541666164741) (lf 139652339056726) (lf 22541666164741) (lf 22541666164741)) (lf 130303739125901) (lf 8120885273) (lf 141304358887615)) (node (lf 117108257235091) (lf 65425170161687) (lf 12986944728738600452128) (lf 3195179)) (node (lf 8117414157133615939732) (lf 34638576148511) (lf 136904835916005) (lf 3342697)) (node (lf 125905424130211) (lf 1925325) (lf 2056439) (lf 109962437656616))) (node (node (lf 9887797121270329483268) (lf 7449600047) (lf 14967087323) (lf 3227907)) (node (lf 30238650343447) (lf 1581225) (lf 7181459491) (lf 3522875)) (node (lf 12819095707) (lf 140200551833759) (lf 7449960547) (lf 3539321)) (node (lf 56628003282983) (lf 15906611405) (lf 8523817079) (lf 125355869110316))) (node (node (lf 3288473613) (lf 11215841098488869093392) (lf 6241820701) (lf 3260687)) (node (lf 18143619768329) (lf 9224218816401005428890) (lf 130307497435301) (lf 3342663)) (node (lf 88521357631641) (lf 55531042086981) (lf 7315693613) (lf 85772107743256)) (node (lf 26940786647049) (lf 981902380739747986) (lf 16577781975) (lf 105565599039546)))) (node (node (node (node (lf 2483134469) (lf 1638472) (lf 2483134469) (lf 2483134469)) (lf 26941055131661) (lf 52232641372183) (lf 208915397443676)) (node (lf 14161191059) (lf 12550824083) (lf 12913288357932668993566) (lf 3178785)) (node (lf 1286173) (lf 12684992669) (lf 66527500755045) (lf 3440993)) (node (lf 12013854883) (lf 15436792007) (lf 974947) (lf 116558702215196))) (node (node (node (lf 9740205143287027277828) (lf 136354475212896) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 8707709976289488486540) (lf 5704851481) (lf 9445881521099733975230)) (node (lf 10537345173) (lf 11437512780695877238806) (lf 1153045214564942032) (lf 3391789)) (node (lf 2214846491) (lf 96114251522628260181950494) (lf 136904835915945) (lf 3285391)) (node (lf 11611218085) (lf 6241755205) (lf 2056403) (lf 125355600674856))) (node (node (lf 95118293049477) (lf 12819226795) (lf 14967070931) (lf 3350935)) (node (lf 87421443301523) (lf 2039977) (lf 15772475619) (lf 3375425)) (node (lf 14966841503) (lf 35738356162593) (lf 15906726115) (lf 3391869)) (node (lf 96218610196643) (lf 1513262256791027728) (lf 8523800679) (lf 139649520484396))) (node (node (lf 3288604689) (lf 106114751766673) (lf 123709890977949) (lf 3490065)) (node (lf 10330320810210796666888) (lf 35738222026781) (lf 9003056068993060733092) (lf 3260747)) (node (lf 123705863938201) (lf 11953940561512800755716) (lf 130307497500845) (lf 102264782405656)) (node (lf 10920940892388331929636) (lf 5704933397) (lf 2039929) (lf 125356808634426)))) (node (node (node (node (lf 10000375941) (lf 125358553464916) (lf 10000375941) (lf 10000375941)) (lf 59926672416805) (lf 1108003719927611542) (lf 208914457788476)) (node (lf 1220629) (lf 1548437) (lf 140202699612375) (lf 3211559)) (node (lf 85837127663781805736280076) (lf 35738356244511) (lf 66527500754985) (lf 3424613)) (node (lf 24741763391523) (lf 128107132035271) (lf 1007667) (lf 126454307012636))) (node (node (node (lf 756688309946753156) (lf 136354743648356) (lf 756688309946753156) (lf 756688309946753156)) (lf 3288719399) (lf 8120967193) (lf 141304358969569)) (node (lf 14295441557) (lf 9076653868811560468630) (lf 1153045214564843680) (lf 3359031)) (node (lf 2080595991) (lf 140200686117039) (lf 128108474212521) (lf 3359091)) (node (lf 11611185285) (lf 7315496973) (lf 1728691) (lf 139649252048936))) (node (node (lf 253969) (lf 16040583343) (lf 1810525) (lf 3227913)) (node (lf 100615985488019) (lf 94905178124558541550665770) (lf 1876069) (lf 3506497)) (node (lf 53330676293663) (lf 1441187619047604256) (lf 16040943787) (lf 3506557)) (node (lf 127005875298467) (lf 6107603027) (lf 7986667575) (lf 116560447045686))) (node (node (lf 10805715081) (lf 1466419) (lf 123709890863261) (lf 3277079)) (node (lf 32437673631771) (lf 35738221912093) (lf 108203214782563847118798886) (lf 3211601)) (node (lf 123705863905425) (lf 125907571875973) (lf 130307430383788) (lf 117657945423896)) (node (lf 1400875) (lf 5704818709) (lf 2056315) (lf 116561118134336))))) (node (node (node (node (node (lf 1335429) (lf 1572928) (lf 1335429) (lf 1335429)) (lf 129205167038635) (lf 990909030104334484) (lf 8523833435)) (node (lf 14027202705) (lf 1499315) (lf 1826911) (lf 3195163)) (node (lf 102815008792731) (lf 106115557187757) (lf 131407277777095) (lf 3211609)) (node (lf 2886000675) (lf 1026937276964839556) (lf 1648386740300103726) (lf 139648178307096))) (node (node (node (lf 7231862348606289805445) (lf 126458199326806) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 90673421238057828838834188) (lf 6510272537) (lf 14093884496544902398014)) (node (lf 10182981044251920580612) (lf 34638307680279) (lf 6510338141) (lf 3424553)) (node (lf 121506572230797) (lf 69823350956079) (lf 66527500509225) (lf 3457383)) (node (lf 55528357404677) (lf 876621) (lf 2007267) (lf 100066832859176))) (node (node (node (lf 42334217674757) (lf 2031736) (lf 42334217674757) (lf 42334217674757)) (lf 7449468971) (lf 6376087579) (lf 141303889002688)) (node (lf 7822122132367603810436) (lf 12953510041) (lf 6778806307) (lf 3359035)) (node (lf 10805829783) (lf 140200551866543) (lf 7449976939) (lf 3424633)) (node (lf 1368103) (lf 14832738501) (lf 16443547861) (lf 116559775957036))) (node (node (lf 11678236816) (lf 26941055115281) (lf 6510321741) (lf 3162383)) (node (lf 963870386419851410) (lf 9224227824150620029098) (lf 13134568224772871192612) (lf 3342661)) (node (lf 53330676293657) (lf 9445602264933595480224) (lf 59930565189677) (lf 3441023)) (node (lf 1384489) (lf 14698602707) (lf 17114783975) (lf 1490998)))) (node (node (node (node (lf 2483101701) (lf 117661166649416) (lf 2483101701) (lf 2483101701)) (lf 1053937981860438178) (lf 1098999269653250196) (lf 17114816699)) (node (lf 82814444134824463330082835) (lf 12550856883) (lf 69825364451415) (lf 3391773)) (node (lf 120409073868947) (lf 12953559213) (lf 9076843046387410583718) (lf 3277151)) (node (lf 11476967587) (lf 127008023060679) (lf 140203773452463) (lf 102265050841116))) (node (node (node (lf 22541666230281) (lf 125359358771296) (lf 22541666230281) (lf 22541666230281)) (lf 130303739076749) (lf 8120967253) (lf 141304358756543)) (node (lf 10537312403) (lf 11437260579116744491030) (lf 123710025212113) (lf 3309867)) (node (lf 8117414157133615939724) (lf 69823216705591) (lf 128108608659657) (lf 3457387)) (node (lf 11611185315) (lf 1925339) (lf 2023635) (lf 116559507521576))) (node (node (lf 86321394720901) (lf 11879702695) (lf 14832853203) (lf 3252619)) (node (lf 47832447000599) (lf 1581209) (lf 15504023779) (lf 3211583)) (node (lf 14966579355) (lf 7084410014100092207262) (lf 7449960491) (lf 3187075)) (node (lf 56628540153895) (lf 14832738445) (lf 8121147495) (lf 126455380754476))) (node (node (lf 2214731785) (lf 97318524526761) (lf 6241755165) (lf 3293455)) (node (lf 2214797335) (lf 9224227823600260169882) (lf 9003074085041039229124) (lf 3162443)) (node (lf 123705863954589) (lf 46734412128261) (lf 7315497005) (lf 92369177608216)) (node (lf 57727649128485) (lf 1744981) (lf 16577781943) (lf 109963645616186)))) (node (node (node (node (lf 4630618117) (lf 136352864600136) (lf 4630618117) (lf 4630618117)) (lf 59926672416811) (lf 1108007568553951430) (lf 208915397443644)) (node (lf 10403111059) (lf 1548467) (lf 140202833862875) (lf 3359011)) (node (lf 51129505521691) (lf 1564735) (lf 57731273498697) (lf 3514795)) (node (lf 15235113123) (lf 1646665) (lf 974899) (lf 117658213859356))) (node (node (node (lf 9740205152083120300036) (lf 139653010145376) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 8707709974640019669132) (lf 8120868889) (lf 9445881521099197104318)) (node (lf 117108525703317) (lf 11437512784544503480342) (lf 1013431976714698912) (lf 3457325)) (node (lf 2214846487) (lf 106115691405487) (lf 128108608430249) (lf 3309935)) (node (lf 11342749829) (lf 7315497029) (lf 2056371) (lf 126455112319016))) (node (node (lf 112711552966797) (lf 16040452267) (lf 14967070875) (lf 3482023)) (node (lf 118207768879251) (lf 2039961) (lf 15504007331) (lf 3408193)) (node (lf 1318945) (lf 11806208975238779502624) (lf 16846266603) (lf 3416479)) (node (lf 100616656707747) (lf 123709085556937) (lf 8523800663) (lf 102266795671606))) (node (node (lf 82209907429036952849055752) (lf 864788446912544936) (lf 121510733455517) (lf 3358995)) (node (lf 88520954929301) (lf 4362575931) (lf 9003074083391570215076) (lf 3293515)) (node (lf 106113677893777) (lf 117111747322053) (lf 130307833233612) (lf 105563317338136)) (node (lf 10920940888539839889416) (lf 51132995624981) (lf 206716307161192) (lf 126456320278586)))) (node (node (node (node (lf 11074117765) (lf 126458065109076) (lf 11074117765) (lf 11074117765)) (lf 59926672416781) (lf 1108007568553853078) (lf 2089087)) (node (lf 46730922074131) (lf 1351829) (lf 1008928926708973726) (lf 3227943)) (node (lf 85837127663781805736230924) (lf 69823350956091) (lf 57731273269289) (lf 3457381)) (node (lf 55528088969251) (lf 1044949476249747652) (lf 811091) (lf 1277980))) (node (node (node (lf 1155085) (lf 139653278580836) (lf 1155085) (lf 1155085)) (lf 4228259887) (lf 8120770585) (lf 141304358969537)) (node (lf 10537312389) (lf 1581239) (lf 1153045214430625952) (lf 3408183)) (node (lf 4228112411) (lf 140200686117023) (lf 136904835670185) (lf 3424627)) (node (lf 15369347237) (lf 100344827939109294114897932) (lf 9224480056518695862450) (lf 100067101294636))) (node (node (lf 148437157003280) (lf 1450033) (lf 6510321755) (lf 3326217)) (node (lf 118209782145171) (lf 94905178124558541550665754) (lf 59930162274341) (lf 3522881)) (node (lf 35736342732825) (lf 1441187618913386528) (lf 15772442795) (lf 3539325)) (node (lf 127005875364007) (lf 5704933395) (lf 17114800375) (lf 117659958689846))) (node (node (lf 11879456905) (lf 3959873587) (lf 121510330736797) (lf 3326231)) (node (lf 10404224882845128286226) (lf 4362575917) (lf 108203214755541699262988326) (lf 3342673)) (node (lf 123708011454609) (lf 125908377247941) (lf 1957999) (lf 123155503644696)) (node (lf 10994736874783114616866) (lf 12544200348022960848916) (lf 1040507) (lf 117660629778496))))) (node (node (node (node (node (lf 1335443) (lf 136352327729216) (lf 1335443) (lf 1335443)) (lf 102816082649251) (lf 1098999269653364884) (lf 8523833403)) (node (lf 7674638256168252833928) (lf 1532083) (lf 69825498701915) (lf 3277083)) (node (lf 102814874558611) (lf 12685107373) (lf 131407143526599) (lf 3490139)) (node (lf 6644097059) (lf 1630279) (lf 1648386740300070958) (lf 92369446043676))) (node (node (node (lf 13745036271621) (lf 1753174) (lf 13745036271621) (lf 13745036271621)) (lf 90673421238059478307602444) (lf 8120885321) (lf 14093884496544365527102)) (node (lf 86321931657363) (lf 30239992635415) (lf 6510338081) (lf 3457321)) (node (lf 121508719730843) (lf 69823350956063) (lf 13282196222757368004680) (lf 3539303)) (node (lf 95119098552483) (lf 181426532859980) (lf 2007251) (lf 102265856147496))) (node (node (node (lf 42334217805837) (lf 2080894) (lf 42334217805837) (lf 42334217805837)) (lf 4228243495) (lf 6107586587) (lf 3187075)) (node (lf 1237015) (lf 12282306713) (lf 7181492323) (lf 3391803)) (node (lf 12819112095) (lf 140200551866527) (lf 7315742819) (lf 3449251)) (node (lf 30239321546787) (lf 15906480325) (lf 2007269) (lf 117659287601196))) (node (node (lf 1187857) (lf 35737416605713) (lf 6510321693) (lf 3211535)) (node (lf 1253401) (lf 9224227824150620029082) (lf 13134568226422339960868) (lf 3211591)) (node (lf 53330676293649) (lf 1613893) (lf 7315742765) (lf 3473791)) (node (lf 26940786663433) (lf 14430134419) (lf 17114783959) (lf 136351656640566)))) (node (node (node (node (lf 4630585349) (lf 123158724870216) (lf 4630585349) (lf 4630585349)) (lf 1053944579064430763) (lf 1761367) (lf 16846250171)) (node (lf 10134659219) (lf 12282388627) (lf 69825364418591) (lf 3440925)) (node (lf 837756402579759250) (lf 12953559197) (lf 9076870067985174806694) (lf 3318163)) (node (lf 15235063971) (lf 14362935495) (lf 131407344877742) (lf 105563585773596))) (node (node (node (lf 40134926016521) (lf 126458870415456) (lf 40134926016521) (lf 40134926016521)) (lf 6936768500368374268044) (lf 6510256153) (lf 9445881521099734106334)) (node (lf 117108525670547) (lf 11437512784544503578662) (lf 141302345490653) (lf 3326251)) (node (lf 8117414155484147122316) (lf 69823216672815) (lf 128108608659625) (lf 3309933)) (node (lf 125905692565667) (lf 15705260236) (lf 2023603) (lf 117659019165736))) (node (node (lf 95118293082253) (lf 12819243183) (lf 16846135515) (lf 3285391)) (node (lf 47832446984211) (lf 2040001) (lf 15772459235) (lf 3277119)) (node (lf 12819095703) (lf 9371810785588483047582) (lf 109412288176133265261609002) (lf 3219847)) (node (lf 56628540137507) (lf 15906480269) (lf 8121147479) (lf 1409068))) (node (node (lf 3288473609) (lf 106114751783085) (lf 105180088500219139439820828) (lf 3326223)) (node (lf 1677910025) (lf 1548349) (lf 9003074085041039229092) (lf 3195211)) (node (lf 123705863954585) (lf 55531042021381) (lf 13429720636300764741676) (lf 94568200896536)) (node (lf 57727649128457) (lf 6241820755) (lf 16577650871) (lf 117660227125306)))) (node (node (node (node (lf 4630814725) (lf 139651399532616) (lf 4630814725) (lf 4630814725)) (lf 33538393350181) (lf 999917328870719638) (lf 208915397312572)) (node (lf 14161240211) (lf 1466533) (lf 140202833862871) (lf 3391779)) (node (lf 51129237069837) (lf 35738356244535) (lf 57731273498665) (lf 3375461)) (node (lf 8338730055520019054755) (lf 40136939708425) (lf 1007715) (lf 123155772080156))) (node (node (node (lf 92918464454789) (lf 126459138850916) (lf 92918464454789) (lf 92918464454789)) (lf 8707709976289488437388) (lf 8120967241) (lf 9445881518900173848766)) (node (lf 10268876933) (lf 12819292327) (lf 1153045214564941984) (lf 3522861)) (node (lf 4228128799) (lf 106115691405471) (lf 136904835899593) (lf 3342703)) (node (lf 15369314469) (lf 5167947789) (lf 1859795) (lf 1376296))) (node (node (lf 918820095555379332) (lf 12819226791) (lf 14698569883) (lf 3547567)) (node (lf 118208171548823) (lf 1116998272919339160) (lf 15772442787) (lf 3440961)) (node (lf 35736342749213) (lf 1441187619047702576) (lf 15906726059) (lf 3441021)) (node (lf 127004935774371) (lf 123709085524113) (lf 8523800631) (lf 105565330604086))) (node (node (lf 10805715085) (lf 864788446912512144) (lf 123709890928845) (lf 3277077)) (node (lf 720660063086346376) (lf 4094124077) (lf 9003074085041038983332) (lf 3342667)) (node (lf 123705863938193) (lf 125908377215173) (lf 130307833233580) (lf 109961363914776)) (node (lf 10920940892388331929608) (lf 46734814781461) (lf 17249018103) (lf 1523770)))) (node (node (node (node (lf 13221601413) (lf 1736788) (lf 13221601413) (lf 13221601413)) (lf 90671650296583557193433100) (lf 8120885333) (lf 69827243663455)) (node (lf 15944596496389) (lf 2007205) (lf 1144037465621479582) (lf 3326247)) (node (lf 88521223397525) (lf 35738356211759) (lf 66527500738633) (lf 3539301)) (node (lf 24741763391493) (lf 936859236700815496) (lf 811059) (lf 136349911810076))) (node (node (node (lf 24740152582149) (lf 1884262) (lf 24740152582149) (lf 24740152582149)) (lf 7449485359) (lf 12691900407449786155080) (lf 141304358772929)) (node (lf 117108525670533) (lf 1499305) (lf 1859683) (lf 3424567)) (node (lf 4228112407) (lf 105015911309487) (lf 1049465172316979368) (lf 3252619)) (node (lf 125905692565637) (lf 14027432133) (lf 16712114405) (lf 102266124582956))) (node (node (lf 1302673) (lf 35737416622125) (lf 6241869909) (lf 3178765)) (node (lf 819742003801809042) (lf 94905178124557991190806554) (lf 13134568226422340206660) (lf 3547567)) (node (lf 35736342732817) (lf 12953575601) (lf 9224444023324234498218) (lf 3359103)) (node (lf 819750800968704162) (lf 14430150867) (lf 16712130791) (lf 123157516910646))) (node (node (lf 14026940553) (lf 3691405347) (lf 1008927827197329612) (lf 3408153)) (node (lf 10404368998033204142098) (lf 4362575901) (lf 108203214782563847118569510) (lf 3391829)) (node (lf 7084274890716363292816) (lf 117111747289221) (lf 69826438324327) (lf 126454038577176)) (node (lf 10994736881380318609451) (lf 117112149942421) (lf 1007723) (lf 123158187999296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x212e41c8513107d 0x21363ee84230fbd 0x1dea427c3770805 0x203a428c4230876) (w 0x2032429c821084e 0x214e4298423086e 0x1eda42ac18d0011 0x6d4004485785a6)) (q (w 0x5b403241b58352 0x182c1d7485982ee 0x1d543a1485b8c12 0x217e2fa885d8ea6) (w 0xeb424148618c2a 0x192c39f86f090c7 0xd32432c001074e 0x1bfa433c05f00c2))) (q (q (w 0x195c36e46ff8eaa 0x21ae39c871c90d3 0x192e000864d0c95 0x174324874f0ccd) (w 0x1d1c36b464d8002 0x21be1ac874510db 0x70a438c18f09b1 0x1aea439c003000e)) (q (w 0x21d636986bb8ec2 0x98c0e68355055e 0x1d8439048778bb2 0x21e635d87408e43) (w 0x1b543a9c7550ea5 0x21f61ac861710f7 0xeba43fc87b06b1 0x1d2a440c47108ee)))) (q (q (q (w 0x194c33748838cae 0x13c11b465380ba 0x13ec2cf82b28cdf 0x30415048858bb2) (w 0x19943a68658910f 0x185a444c05d006a 0xf8c203488b88d6 0x1d843a8488d8156)) (q (w 0x1cee2d086170e76 0x2032447c3df0829 0x1d8436948918856 0x22560e684fa9127) (w 0x1afa44bc3e10b79 0x22663b286bf8e8e 0x2244dc4850c41 0x227e0d8889d8382))) (q (q (w 0x22860a4809501bd 0xa2c451c2890011 0x229e3a38744914b 0x1b0a454c7610ebd) (w 0xe0420546c38cae 0x1c8e3a387229157 0x223afc8930ebd 0xf7c20d48938162)) (q (w 0xdf442d85bc915b 0x22c643d835c915f 0x1bba459c479080d 0xe9c33388b58e9e) (w 0x53408848b780ba 0x22ee26b85bc9173 0x17e245ec6bb0d41 0x1ea245fc5df0a56))))) (q (q (q (q (w 0x1e04460c2cd05a2 0x1c6e3a3871a9187 0x22462c3e30131 0x144c2fa48c78156) (w 0x1aae3a786aa9193 0x9c465c2d10f01 0x9c01487b6804f 0xa60d68196804f)) (q (w 0x1aca466c0b11189 0x1d3c34246b38eaa 0x1b7444185f48d0b 0x220e2f384188dbb) (w 0x16dc26888c70811 0xf8420348c78b8a 0x234619c82e6919f 0x1ad238cc7550e31))) (q (q (w 0x234e3ac86b58e72 0x474348c6570d21 0x51c03247038e06 0xcdc03248d5849e) (w 0x130428984e2866f 0x17141bb84f291af 0x236e39c875891b3 0x234e11388d30c29)) (q (w 0xd7246ec6030c2d 0xf8c20446dd8dba 0x17f42b5861491bf 0xe342f5841a91c3) (w 0x2396318884691c7 0x1c742fa86550e91 0x1a363aa868c91cf 0x13b2474c1ad0541)))) (q (q (q (w 0x179c20d48eb899a 0x94c03248ed87be 0xa4c148800891df 0x8c6101823091e3) (w 0x235a479c4c109c5 0x16dc20348f591ce 0x9b6136806491ef 0xb9c175814711dd)) (q (w 0x23be2448624828f 0xbaa19bc335066d 0x179c31948f98406 0xd1c03248fb892e) (w 0xbf43e448fd868a 0x240619f82e491ff 0xe9a481c30705cd 0x134427749058dde))) (q (q (w 0x13b61bb84ec920f 0xb9a480c2011201 0x1941a0c1050682 0x185a480c9011213) (w 0xcb4158490b8b36 0x1d1c380490d8bae 0x16542cd86248e03 0x244630382da921f)) (q (w 0x189e31485910c4d 0x18a60a68455093d 0x1852489c7470ead 0x115431c49158bfa) (w 0x1304270491785ce 0x191c37683a69233 0x1bb43a686e08c8f 0x2e420446ed86e6)))))) (q (q (q (q (q (w 0x247635d87509237 0x13ca48fc32306ad 0x6e62e281b90702 0x13341bb852d09e5) (w 0x248e1be84029243 0x1852492c08100c9 0x1ccc367492790ba 0x24a602e83330cd6)) (q (w 0x24ae04884510221 0x24b60b288b10c29 0x24be0e6851d03e9 0x24c628b81cd03e5) (w 0x1384499c5970c29 0x185443d8356926b 0xaba49bc603062e 0x143249cc5d9039a))) (q (q (w 0x13342f5838d0a5a 0x24f610282349277 0x186630c859709c1 0x100a1bdc37b09e5) (w 0x24fe2d985a306ea 0xca60e48329055d 0x193e1d3864f0de5 0xbc41ab46f38e12)) (q (w 0x1c260cf81f885e3 0x17e24a0c52f09dd 0x1c6435149438a6e 0x251e0ae8358928b) (w 0x251a378c6f1074d 0x21b4352494985e6 0x7da4a5c35b10db 0xc5c0e68939117a)))) (q (q (q (w 0x6f415048bd84fa 0x1a963a386a4929b 0x1a9a4a7c0d50131 0x14c42fc46558caa) (w 0x199e333805c8d4f 0x1a0232bc6570d05 0x236c38e46818e8e 0x9cc13780648d07)) (q (w 0x3342ed82b08e3b 0x24de17a893691b7 0x254606580c90c99 0x9f41aa887511b5) (w 0x169c2064953862e 0x16ec1504405880a 0x25562e48409081b 0x101a4abc4790809))) (q (q (w 0x2514270495987be 0x24c626085171262 0xa824a1c5bf1285 0xd624adc287060e) (w 0xe9a4aec8db10ea 0x119c30b46f78dee 0x1fa24b0c60312bf 0x1fa22edc82b0bb6)) (q (w 0x16f2421c8430bb2 0x196a4b1c5e509aa 0x1cfc371465b8e7e 0x25962fe86248dc7) (w 0x65a4b3c1070255 0x80c11749698406 0x156c106496b834e 0x31c242841892db))))) (q (q (q (q (w 0x244e489861692df 0x20e24b8c0c70831 0x169427849738ad6 0xeac43144f189ee) (w 0x18dc2d5863489ef 0x1eac28d88108b57 0x149428c87b48c6b 0x112c20a46358c6a)) (q (w 0x17443ee444d889a 0x114417346378b9e 0x16d41714811889e 0x104c27e42e385d2) (w 0x104e399866a85d3 0x1072335c6ed074d 0x185a376c5eb071a 0x16b420e48638bfa))) (q (q (w 0x1d343494417882e 0x22da20ec05d0cca 0xb92246c48f091a 0x15442ab86310b5e) (w 0x2174309448f8c1e 0x183c10282e48d27 0x25d24bbc28d12eb 0x8ca4bcc28d0616)) (q (w 0x244a4bdc3cb079a 0x1cc23a2c7450bfa 0xe9c2c186ef0e9e 0x244e30782e48ddf) (w 0x65a4bec20305c9 0x20446a497f89a2 0x1b163b086c491ab 0x20e2365c6df0d95)))) (q (q (q (w 0x192400049818a42 0xe9c45a870a8c93 0x183431c470b8922 0x1724c1c5e9116b) (w 0xe3428444138826 0x125c25b49858bd6 0x262626084fa930f 0x25b2091c1231255)) (q (w 0x16fc45f492b84aa 0x24862e28920917f 0x24324b6c3431305 0x144c48c490d84fa) (w 0x23262e688c89233 0x240248bc611122d 0x19440004901851a 0x1946334805c8003))) (q (q (w 0x172332c66500b9 0x19cc03a405d8cda 0x1d633880748cd3 0x622046c6750119) (w 0x1a540c4466d8d2e 0x62634c81888ce3 0xef21d3c6f5074d 0x1c1c22443bd8df2)) (q (w 0x153e396854e8893 0x2322d0c73d0b41 0x1d84338408d8ec2 0x19ce39c87248ce3) (w 0x153a03ac73900e9 0x1c54334454f8e72 0xef638a83bc8cd3 0x1b1a224c7150891))))))) (q (q (q (q (q (q (w 0x1d5433646758eaa 0x16863a385a08cdb 0x1aa234ac6df0d6d 0x1b7c0c446978dbe) (w 0x19963a686648313 0x1922330c74f0cc1 0x1d3c48246498e9e 0x1aa639f86e88d33)) (q (w 0x198a34ec73f0d39 0x1c3c02e46638e66 0xe9e38783a680bb 0x19f232ec6d10cb9) (w 0x1b44344467d8da2 0x1a7e368869e8d13 0x2357c6d10d5d 0xc2c48040018da2))) (q (q (w 0x43608680088d6f 0x24086829305d5 0x16ec20546c78c22 0x16cc20446d18b52) (w 0xa4417546df8b46 0x114430886c70dd3 0x11b42ff86f08d8f 0x1bd630d861508c2)) (q (w 0xcdc032810505c5 0x34c08580988df3 0x13d2069c29307c6 0x9cc37c410b8b8a) (w 0x2342137c30504de 0x183417243058c1a 0x1c1e2db84088df3 0x1c3e1c085c50216)))) (q (q (q (w 0x1c561e583c70815 0x25ec11983c90815 0x8a401247258e2a 0x2ac4a7422b8456) (w 0x1cce2e2884e8e5b 0x1ce62e284cf0b79 0x105c20c85eb0721 0x1cfe21b87768e7b)) (q (w 0x1d1e213843d0ef5 0x1d1e3a388910eed 0x1d363c2843d102d 0x2144410842b0ef9) (w 0x2442d182e68e9f 0xf8c14984050806 0xa4c4ba83ae8eab 0x80c48983ae8ec3))) (q (q (w 0x12f431684b48efb 0x205e2d288f68c5b 0x213e2c484d30abd 0x101a337c30b0cdd) (w 0x392428c5a30b66 0x462072c149012a 0xaba448c46702c2 0x6840fc48d18bae)) (q (w 0x2406167880491ef 0x24160e481c712a1 0xbc2489c38d073d 0x16dc20a42f184c6) (w 0x25d61c68509129f 0x105a4bdc5df0d4d 0x2f40984983870e 0x2f405680089317))))) (q (q (q (q (w 0x9940208226931b 0xf74064808c8083 0x26462ce8670931f 0x264e243848b116d) (w 0x1a1c0fe80ff05bd 0xb7e02e84130d5a 0x13f24cac18f0b79 0x17640e685170982)) (q (w 0x23be2ea88ee932f 0x2666266852b09dd 0x266e0b2815d0f2d 0x13824cec5510b1d) (w 0xc74477499f8342 0xc744a448ef8c0e 0x18c02f82769343 0x26962be850a9347))) (q (q (w 0xc66130831906ad 0x269e0ac831b06b1 0xbc24d4c03103e9 0x2f400442f1863a) (w 0x7cc00681f69357 0x26be0ce84e0935b 0xcbe198832f0ccd 0xd62198c3150c61)) (q (w 0xa0c32549b182ca 0x26ce19582b08507 0x26d601581a303f1 0x224dbc4d109e9) (w 0x58c32849b989a2 0xabc48282b09377 0x66c0e381f2920b 0x192c0158708937b)))) (q (q (q (w 0xf942de4709937a 0x26be26289ae937f 0xb724e0c98d0f2d 0xc343c449c38276) (w 0x1bcc23749c5861e 0x1bce21e880a88df 0x1e74405c3130f9d 0x9a40b1835c938f)) (q (w 0x269e4d388b71393 0xe9e2b783a70e5d 0x1e722b7c32d0c45 0x9f449c430f861e) (w 0xa0e14182da8e5f 0x272e00480530261 0x2736130832506ad 0x273e37884c50c95))) (q (q (w 0x26ce13e80cb1365 0x20fa194c27d0651 0x274640988271276 0xb7211fc23f0ddd) (w 0xbe444541338266 0x4cc1ac49d38c06 0x130c4cf41338636 0x275e266883e93ab)) (q (w 0x16f2496c2631259 0xa824ecc3af0c12 0x250a4edc313015a 0x238a4eec5dd0c76) (w 0x1e2a4efc0dd07ce 0x18ec4c349e19356 0x3fc34486f693c7 0x3fe16d82dd0a92)))))) (q (q (q (q (q (w 0x17e2344c2dd0116 0x9640ef49e58bc2 0x177c286850913cf 0x267e2b5899e93d3) (w 0x15ac43587590c29 0x7340fb486b933e 0x22c6458861a93d7 0x223a2d2c5a50e0d)) (q (w 0x16942794707892e 0x256a4f6c5c506ee 0x19224f7c5c90176 0x65a4f8c27f0502) (w 0x36445649f38412 0x15944ea40d98bde 0x17be2cd86228acb 0x1b7e36f83c510a1))) (q (q (w 0x143c29a819303bd 0x64e2d785b90a12 0x37a4eac6730d81 0x1aa437849f5828a) (w 0x198433346a98716 0x46408e813d0096 0x27de0c8820c8cc3 0xb9a44bc5c1112d)) (q (w 0x25f24fcc293020e 0x9444fb497d8522 0x27ee2f0888e93ef 0x27f6190815b06b1) (w 0x26c24ffc5bb080d 0x121439e4a0190d2 0x13342864a03818e 0x281e32188be940b)))) (q (q (q (w 0x21d649c887506b5 0x282605880c30011 0x246a2cec59d09c9 0x134c2de4a0b86f2) (w 0x283e0638416941b 0x122508c3df0805 0x37a024c6650cbe 0x106c20a8151011e)) (q (w 0x284e17e83568cbf 0x21fa50ac5970c2d 0x259250bc9150646 0xd443214a199152) (w 0xc9e19388b69437 0x165c3094a1d864a 0x59c1ae4a1f89be 0x59c45b4a2184d2))) (q (q (w 0xd5c1ae89fd063e 0xee422e86f09447 0x185a512c6170c2a 0x28a622e8a278c02) (w 0x254433389f10565 0x7dc0d1819d04d2 0xc7c361869703ea 0x10344594a2b8642)) (q (w 0x28b6189840d8182 0x28be04e80a30c91 0x1cf2459c0c11165 0x112c24f4a31818e) (w 0x197c0a884070897 0x17042f089fb115a 0x27c433348ad87be 0x197c25784069467))))) (q (q (q (q (w 0x37c0a78632895f 0x105c2d983e7146b 0x37a51bc497082a 0x71c3264a3982a2) (w 0x119434c464d8392 0x1d7c4d84a3b88ba 0x1efc2b587f28ebf 0x28f60b2835c8fe7)) (q (w 0x28fe2ff85670c29 0x13ea520c5c112b1 0x290e49c81cd0b3e 0x29162e6851b0be9) (w 0x362276c5c509d9 0x279c4c240d9871a 0x1942523c4cd1276 0x1184513469d8d3a))) (q (q (w 0x273e26189ce944f 0x29262ff85630c29 0x292e2e48313110d 0x2936150830d05ad) (w 0x26fa527c37912a9 0x65a4dfc60b0bce 0x2492528c25304ae 0x8c00449258286)) (q (w 0x240e143890294a7 0x185a52ac5fd12bd 0x9f417a8939123a 0x5260a480e0923b) (w 0x211a52bc5dd108d 0xfdc39d463d8c7a 0x184c3ab871b09ca 0x2966449840687ef)))) (q (q (q (w 0xe1231ec63d1009 0xbf44704a5b878e 0xc942c0862294bb 0x2540a44a5f8ba6) (w 0x5262ac85bc812b 0x102420383c50705 0x137c341861a8707 0x1024203836708b6)) (q (w 0xc2c083812e8d07 0x28162978a0494c3 0x1aa624484870d51 0x7660ec85ed1409) (w 0x114e0a98453093d 0x1456260851509c1 0x12ec259817709ed 0x13de2c7839107ae))) (q (q (w 0x24721dfc3bf07b1 0x10221ecc603062e 0x814175491d86ee 0x1c5e38b84e2940b) (w 0x28ce016802b1465 0x4ac02981070011 0x34a531c30b0262 0x182442740ab8156)) (q (w 0x213e2f0894281a7 0x25ea4ccc5bf1331 0xf9c3964a658b82 0x1a9e2f086a68e5b) (w 0x27ca4edc28b13b5 0xbfc44849f38522 0x263e140898e9123 0x1032516c5c91459)))))))) (q (q (q (q (q (q (q (w 0x14b4523440d8b92 0x299e2e885f4948f 0x1df24b0c2f912c1 0x172452c477d8522) (w 0x290e2ec8a4294b3 0x9d613a806104f1 0x9e62bb83ab0af5 0x263a2bbc4d713e5)) (q (w 0x18427b457b813a 0x13de52b85f880c3 0x25424c7c1c51349 0x9fc0d1826904c2) (w 0x24e415a892f03ee 0x176401886c30d2e 0x1b0c38f49a5839a 0xe0c00180de93e7))) (q (q (w 0xf7c447865f02a2 0xc451589a494d3 0x7da4d2c1cd0bb2 0x148c47b494b9296) (w 0x13540d3896891ef 0x243c49c49698522 0x1c8c361876514d7 0x73428b84fd0e4e)) (q (w 0x13d2391c4c10bae 0x10740b44a6d8ae6 0x15a422e88b682d3 0x17f452489150c2e) (w 0x29be232861a883b 0x28643694a718ad2 0xc8c3f04a199362 0xc8c3f2483d907a)))) (q (q (q (w 0xc240b9896694e7 0x13409840a98152 0x424173404d82ea 0x183c37441758c22) (w 0x1cd602e87348dd3 0x292a4b3c1b10541 0xe043684a75837a 0x1be619c86f894ef)) (q (w 0x42430888f111f1 0xcb446848f98616 0x16603b805891a3 0x29e63f4863b0fbd) (w 0x29ee3e8863b0fa5 0x29f61bc80bf0811 0x29fe1ba847d0805 0x2a0641c85231025))) (q (q (w 0x8bc541c26f069d 0x80c185829114a2 0x20e428b883e950b 0x93c5414a878f6e) (w 0x2a262b983ae9507 0x157a545c1ad1495 0xd3c528825b045a 0x1ba4307814b0d6e)) (q (w 0xebc19b88fd09ae 0xc2c1488055009e 0x8b6101800511f2 0x3921a7c5711511) (w 0x19403e80f70572 0x3960a588d5049e 0x3de0d7834f0469 0x9b64b5827104d9))))) (q (q (q (q (w 0x1df20ebc1d712d1 0x23e41858055045a 0x334248422d800a 0x1ade1488a8a8923) (w 0x25a62cf8593055d 0x8ba544c3cb0259 0x9be1378a8d835a 0x2a3e11682030616)) (q (w 0x80c26a81db0051 0x14c41d14a918522 0x2a560d682349527 0x2a5e11682030616) (w 0x8bc0cb824d04ed 0xad42ca82ac84ef 0xab407581f6855b 0x170c4b140eb86b6))) (q (q (w 0xe3440942b587d6 0x39424b84150862 0x169c2e182d7108a 0xd4409882a108fe) (w 0x3962f288d5103e 0x1aec434869701d5 0x3ae53387410e96 0x204c0b280311295)) (q (w 0xfac4f189131062 0x3ac42285c30b7a 0xad442240eb8bca 0x14445408521130a) (w 0x48c059878101d6 0x1f9454281e301ca 0x183c35b8385000e 0x20e43db8551062a)))) (q (q (q (w 0x1f412e8a5101ee 0x1df411788d5010a 0x66413b8197038a 0x1ba4082826d06a2) (w 0x1447c83af09ae 0xa441858203045a 0xebc26b8197056e 0x1df410181990522)) (q (w 0x396185800511f2 0x2a0215ac5c31089 0x1e041f580eb1226 0x71409180b312c6) (w 0x97403e808511aa 0x256c3f28a8503c6 0x8bc0cb827714a2 0x1c0d685c30586))) (q (q (w 0x135c35b83850522 0xd443be83150c1e 0x41413687b701ee 0x1447c83af0dd2) (w 0x216185822d0406 0x1d2427085930be9 0x7cc35186550e32 0x8bc0cb825d038a)) (q (w 0x2144228981035a 0xa4441c87b701ca 0x41413684d701ee 0xc2c11682030dd2) (w 0x1447c83af0ac2 0x80c1378804810b 0x2a54042830b045a 0x2161858203045a)))))) (q (q (q (q (q (w 0x204a072c24d03c5 0x20c2075c8270852 0x1e04541842f0c5a 0xf2c1e1881f1346) (w 0x8b454a88d503ca 0x21435b830b0406 0xf2c05981308247 0x235409181ad046a)) (q (w 0x2141858203045a 0x80c1168a8c8247 0x16c4014424d8616 0x934072812312fa) (w 0x80c185829103ca 0x41413687b68053 0xc2c101822d05c6 0x25ac3db40e58052))) (q (q (w 0x93601487b68247 0x9b411a81051511 0x48c46a824d034e 0x80c116802901ca) (w 0x8b413780850616 0x1e02014c30b0406 0x207c42280e5886a 0x1adc01482c30582)) (q (w 0x4c405982d68053 0x1edc4c088448247 0x9dc0408122834f 0x6b411782350796) (w 0xc2c101822d0522 0x2a3c0eb84d5010a 0x204a040c0291522 0x1e0454981238866)))) (q (q (q (w 0x3dc35b8a5b103e 0x1f41e1800511f2 0x2a3c0428a9704ee 0x8bc01484d503ae) (w 0xc2c16a8203045a 0x1f60d680810522 0xbf4509887b11c1 0x3de4938a448103)) (q (w 0x2344116c8790be9 0x324159424d84fa 0x21ec48a426d8502 0x5744a9426f923e) (w 0x97c133866684ef 0x239c48c435b8d32 0x99c45b43858a26 0x13862f38a3688ff))) (q (q (w 0x8da2d3c27d11a1 0x734156401b8036 0x59e0b386528c5b 0x143a32ac2631479) (w 0x6f44ad46b7929e 0x72c0fb46e98b8e 0x1df61918a188e93 0x77a43cc2fd10d5)) (q (w 0x131433848d18322 0x23861f1800891ab 0x221a473c1b10382 0x97411b48878b92) (w 0x244e2e3894c91f3 0xd5a067c0cf0c91 0x7fc0c44919862e 0x164c2ca83a50c92))))) (q (q (q (q (w 0x16561bb8404874b 0x20a440a893b1075 0x5dc09848159082 0x100c0108406923f) (w 0x11be2b4846e8043 0x1052493c59112bd 0x29a420d494b9472 0x18241d7494d87be)) (q (w 0x1860308064929f 0x16f24a9c5251025 0x16f24afc60d051a 0xdf41d7496389a2) (w 0x268e1f385bc92d7 0x60251bc3df14fd 0x4ac097814500ee 0xd0c14682ba80ef))) (q (q (w 0x28f630487389473 0x29462c484d30a1d 0x8fa379c4350de5 0x17543ee4a5b8a8a) (w 0x1f8a2edc5db0bae 0x1f8e42185d30bae 0x20c201cc03900c9 0x5433048438c76)) (q (w 0x17544134661876e 0xe040df810a94d3 0x29fe30689f8837f 0x42a48dc3811235) (w 0x171448d4a818ae2 0x80408280649237 0x4c2541c2e505ce 0x41c04c405180a2)))) (q (q (q (w 0x1a264e18688950b 0x6b44e1c1bb0011 0x77419f82ba9513 0x188a0eec9090bda) (w 0x6ec3e3433f8bfa 0xd72484c00905fa 0x57c3294a8d84c6 0x28fc54686f702ae)) (q (w 0x782547c2ff144e 0x78615d82e504a2 0x78415d819105c9 0xaee036816883c3) (w 0x5a2094c16b0251 0x5ae1ab835904d2 0x13ea548c1b10011 0x161230fc5970c3e))) (q (q (w 0xd62549c6990e62 0x22a44348625094e 0x782253c7410e96 0x171448e41e1851a) (w 0x2a5617d8a8c923b 0x2254bc8d70f65 0x6c41bb8a9991be 0x114c1734a9b8382)) (q (w 0x7040d88a9888a7 0x148454d88229533 0x10dc21185f5101a 0x115c1f54a9d8b92) (w 0x2a7e0fd819688af 0x208c3e384c110d5 0xe0a550c7af104a 0x17f45504aa391c2))))))) (q (q (q (q (q (q (w 0xe0c01184089543 0x2a161f38a84954b 0x2a9e20982691359 0x34433c867b13e2) (w 0xa0448785810916 0x73449c862d1486 0x1d0445487210d76 0xa82245c74b0d2e)) (q (w 0x2aae2e38aa9913e 0x2ab6191831d0fa9 0x122e28d83230915 0x29ae35d88a914d5) (w 0x1efa557c1c90ddd 0x202558c2f505fa 0xbd43df408184c6 0x2ace17b82dc8f7f))) (q (q (w 0x19e433d8aa70c91 0xa040a0858101a2 0x29ac3168a4304fe 0x1aec19181cd1272) (w 0x25a417446798e42 0x73428d8a6b0c5a 0x279a174c7210d76 0x19ee28685090316)) (q (w 0x2a124f3c2631425 0x3545424aa78526 0x21fc4314a858526 0x59e0ad816690ff) (w 0x2a1255ac2ff10fd 0xb043f240a7814e 0x18a42dd8452950b 0x1ada229c6ed11c6)))) (q (q (q (w 0x243c31184850afa 0xab415881c50b36 0x122c522459b8bd6 0x1ade12482ae8917) (w 0x166a487c1bb0541 0xe34376859b818e 0x29c1438aa8956f 0xac2554c5c70166)) (q (w 0x25c613d85bb12e2 0x2ade45486bb156d 0x2ae6422842d103d 0x8c24b8c5af12e1) (w 0x1ae41354231835a 0x7342d3426b80ba 0x238c3f588030d73 0xf9c06a80a70e7a))) (q (q (w 0x26260e6898881ab 0x25a4063898309f9 0x2aee0e6851b0c5a 0x13fc4428387141d) (w 0x2ae2507c1cd0a36 0x28141d74ab985aa 0x189255ec293020e 0x226630385a71132)) (q (w 0x1f62088c14b0221 0x17142048377086e 0x2afe29085f48297 0xddc560c4370f55) (w 0x129a561c5c50812 0x1d02253c5fd0646 0xc8c2458a4505d2 0x1ee421187ae8917))))) (q (q (q (q (w 0xa1c4e18a4a958b 0x1f543de8085014e 0xbfc17a82fd0f16 0x2b1e45385f4810b) (w 0x218c3f087570a42 0x116c1e280850296 0x2ec2e484070812 0xc24554408587be)) (q (w 0x244c4ed88a28297 0x218c17787bf037a 0x21a43a9814b13ce 0x52e191874b0e86) (w 0xddc0a589530be9 0x101c204845b1236 0x52e05d83df0b92 0x2452e8a8b0f99))) (q (q (w 0xe342cd48a3906e 0x8c451859b91c6 0xa1c1848887154a 0x17242048323014e) (w 0x22a435d83df0176 0x228e3a187530e82 0x1fd63fa82f5094d 0x25c43148129093d)) (q (w 0x11d40dd8053110e 0x2ec1ef85c9080e 0x18a63df87448253 0xe0c31483130251) (w 0x228c4f387f50b36 0x1d2c35d88a910d2 0x39c24583230e82 0xf7c2e4840708b6)))) (q (q (q (w 0x26042fa41298176 0x4a63ce814b0252 0x52e0b084671569 0x211404283230252) (w 0xac45018964810b 0x212094c6bb1152 0x1ed2042cab90582 0x16f42b585eb070a)) (q (w 0x24545818f0f46 0x183c44381990046 0xf7c05382870612 0x166c3da46298b92) (w 0x232435d88a90f56 0x218c2538751086e 0x1ecc31487a705ea 0x11d422d83af1586))) (q (q (w 0x1e1c203840908fa 0xc8c0a580bb0b92 0xf7c04287a50f72 0x129a042cab90582) (w 0x221c3e38a9d05fa 0x166e14383090dd2 0x129c54e892110a5 0x166e2cd87ef05ea)) (q (w 0x18a61d7860f1579 0xf8c203847d08ea 0x1fbc4f781ad1212 0xbbc17e82f50f8e) (w 0x208c29085f5094e 0x172405d88250b36 0x1e72245c0e70916 0xc8c211848b0296)))))) (q (q (q (q (q (w 0xbfc1ac448b909a 0x122c42244a782c2 0x2ae41608085158a 0x29ac4b7862c810b) (w 0x444175448b8d76 0xb54042411185ca 0x166e3a88616810b 0x291c490818b1275)) (q (w 0x10dc29087f91002 0x1ea452285f51006 0x200c55b8aa48317 0x25c455d8aab0542) (w 0x2d44b2848501aa 0x22a439086bb07be 0x8c42a40d58b92 0xa1c30782a105ca))) (q (q (w 0xc5419687eb014e 0x218c1d782ef01aa 0x102422d847d08ea 0x1d0c3a985c9080e) (w 0x1f5c1ef818b0e82 0x29e40380b50f52 0x29c06ac4230ff9 0xb0404288071572)) (q (w 0x1d165018624814f 0x1cb4175818d1385 0x1fac3e0828713de 0x114422782ef0602) (w 0x1d4c2408a5512c2 0x101c2048743078a 0x172405d83df0316 0x201c05380d50f1e)))) (q (q (q (w 0xb5404282c11572 0xba434b8678810b 0x146c52287410e96 0x21441840a78646) (w 0x15ac50b408585a2 0xddc54c895481ab 0xddc54c89208317 0x21604288468cf3)) (q (w 0x288a3c7c51109e5 0x18921adc9fd06b6 0xdc2302c605090e 0x11ac55a47bf8dc6) (w 0x11fe51f847e8feb 0x23da27dc24709f5 0x2c024480184c6 0x200e4f889048017))) (q (q (w 0x2632426c55d0419 0x1e1c3d1885380fa 0x228e0fd822090ab 0x1f92042c0850f01) (w 0x10bc04249058586 0x1e72042c61d06a2 0x214c3cf491b8612 0xafc3db48538fa2)) (q (w 0x26343cf493b8fca 0x216042883092ab 0x1542d983e91579 0x41c03b8a610132) (w 0x241e0d8890687d3 0x22c2a6844505bd 0xb744b286231392 0x243419489b31222))))) (q (q (q (q (w 0x1aec36288a910d2 0xbd42fe87510eba 0x1a2448642df84fa 0x1a2636986bb0d8a) (w 0xb7c35d81c70b4d 0x263c31142df8ea2 0x25be35d88a90b4e 0x924b8c1630ccd)) (q (w 0x2a243d14025878e 0xc1c3e7498f836a 0x111c1ee81009367 0x6d60da87b88203) (w 0x1a621eec45f0c2d 0xbfc445444788d2 0x12362b4848c9117 0x22501c88b0f39))) (q (q (w 0x17ac4ba418f831e 0x6d64fc81b492eb 0x26606d81030131 0x4c206dca890f9d) (w 0x21e2081c3af08f6 0x5743fa48798982 0xd6409c816a8feb 0x27844ad4139939a)) (q (w 0x18a20b5c78b13b6 0x18a254cc47308f6 0x15402781470c22 0x41c54c8a610256) (w 0x13e4ad81bb0012 0x15fc234845f0e15 0x188c30b80cd0196 0x22a453587530c5a)))) (q (q (q (w 0x17f436986d50d76 0x1aec076862c953b 0x2aa622f86170ea2 0x1aec53584910c59) (w 0x33428e838a8923 0x19cc3168a430a02 0x188c3b487670d86 0x11a445b85450a8e)) (q (w 0x12443a889150c2e 0x194c37587111552 0x27341ac89c902b2 0x17f404284a3153a) (w 0x13a248c1cd0646 0xa1c014804f931a 0xbf417a87cf0fee 0x1fd43ce849105de))) (q (q (w 0xb0c3c087e50646 0x20fc04282d50b86 0x21544ad40298f6e 0x6140e844918f46) (w 0x1bba2a3c2db0a3b 0xb743118965088a 0x1aec36288a90652 0x1e023b3c27d0bfa)) (q (w 0x152c272498d85aa 0x1cdc1b781a30b06 0x194c33388030c46 0x98435d88a90e36) (w 0x1d443ab815902c6 0x17f430a8a1704de 0x1f4027454b8646 0x269a027c2870612))))))))) (q (q (q (q (q (q (q (q (w 0x185c369845f139a 0x13c3fb82df0ece 0x25cc2b485630f9e 0x17f404288390a96) (w 0xc8c3fa879d0b86 0x200e02787f68a97 0x9bc13187cf05be 0xc8c2e185fd0c2a)) (q (w 0xf2402c426f8f3a 0x41c22d812f0256 0x1d9c3a987f70c2e 0x15b42b386d30daa) (w 0xa643e7800913ce 0x241c0de829d0382 0x9bc2b0899911d6 0x1fd43ce854b0a56))) (q (q (w 0x21416187e50646 0x1662e185fd09f2 0x1fdc097c04f0f39 0xbf417a82ff0f9e) (w 0x2142e1805904df 0xa601487b7131a 0x18a202cc1591375 0x2454c8a6100aa)) (q (w 0x1f40b581bb053a 0xb7e3c583090f7a 0xf2636180c70c59 0x51a2a5c1bb12b5) (w 0x424239812b02ee 0x5ac16f829d0c22 0x1ef4189828700fa 0xa616980288213)))) (q (q (q (w 0x1e020a3c15912e1 0x29c3f2416b8582 0x5ac01487b7108a 0x40e42c8102814f) (w 0x29c16fc4351089 0x200c3e740a78052 0x2a123b3c2fd05ea 0x2a44e547f58646)) (q (w 0x2a603e80b302e6 0x6ec029893d075d 0x2a6430980090ac2 0x2a422d847308f6) (w 0x4e417a87f700fa 0x1f3c4e387f50c4a 0x1d4c4458a5d0f3a 0x1d2c3a188a910d2))) (q (q (w 0x260441c85f50e82 0x21142fe80850946 0x209a054c7810052 0x15f42888953130a) (w 0x229c31185f5083e 0x17f43a887571152 0x1892239c029108a 0x1d2c45488690272)) (q (w 0x277c00441398e82 0x241c41381c1148e 0x14444a9841f09de 0x24542b081390bea) (w 0x21425184731116 0x171c3fa84cd0bfa 0x21143c087b70152 0x1d9c3ce41398052))))) (q (q (q (q (w 0x171c137813888e7 0x2163db80850152 0x2a600480530205 0x211441f84350109) (w 0x2a2042c0a70052 0xb944fc8201040a 0x2a0a053c07d02ea 0xafc3f240a98b46)) (q (w 0x21209cc3230207 0xa442280e505a2 0x3960af835c810b 0x2a2a0afc25111a1) (w 0x179452842518512 0x1d9e2f48a3889df 0x257a3fac5c7120d 0xbfc49348038bd2))) (q (q (w 0x18a6185862891a3 0xd02118c3070461 0xa3c04c4341851a 0xa3e2e683848133) (w 0x262213bc2f304ed 0x164430f43858a2e 0x23ae03e8a628c3f 0x19e2005c0690015)) (q (w 0xcb444c40698b8a 0x9362eb824c8cf3 0xba20eec28d03b9 0xc2c053428d8baa) (w 0xba62eb8ab6814f 0xe922eac5231349 0xbf423f43a58d56 0xe162ec83848d57)))) (q (q (q (w 0x1e2a33cc5d70cf1 0x176450741098212 0x1aae12f86aa9133 0x1122483c2030221) (w 0x151c2d343db87b6 0x2a9a2a3c27d0c0e 0x4243ef492781ba 0x115e04b84568213)) (q (w 0x1aec45485ef11b5 0x6cc4ad45ef8bae 0x257e3e88853127b 0x151c2c1869f0e6d) (w 0x244431182490a9a 0x1aec36288a90b4e 0x172c042424984fa 0x151e28b8878810b))) (q (q (w 0x22da2c1c3b901fd 0x107234fc5690882 0x1d4c51089fd139a 0x10763b4876310d2) (w 0x11f43b1c4750c51 0x78a1f4c3e910f3 0x8242bb855f04b2 0x24464c6884484b3)) (q (w 0x2be05780bf0011 0x183c308896b0805 0x2e420249718b66 0x39613480e48173) (w 0x207a05cc3810171 0x175c48249898052 0x15ac49649a59312 0xbf406a492d85fa)))))) (q (q (q (q (q (w 0x269e214882081ab 0x122450c49bb8872 0x24bc43683589397 0x10a43ee486d8646) (w 0x277e0ae803110da 0x1bc415782810c95 0x158c3698a270d76 0x285c1ac875d0ad2)) (q (w 0x1f7419185d5039a 0x6740d1815d0ba6 0x1a7a0d1c42913be 0x1454524861714be) (w 0x1da40ac816314d6 0x21b4350871f0eba 0x1f74191892f0baa 0x270a28ac0310bfa))) (q (q (w 0x23e445e469f87c6 0x243fb856100a6 0x1d744ed895b0c2a 0x30418982510332) (w 0x1f743ca85150baa 0x17040d184291542 0x17f428b84f903ca 0x2532029c9110062)) (q (w 0x25920d1c5c10bc2 0x12364e489cd091a 0x1b4c3b286151492 0x1af435d86bf0ea6) (w 0x203419180cd0c5a 0xb0c0d180530fb2 0x39c27c85d30722 0x14e48885fd134a)))) (q (q (q (w 0x209a28ac8b30f39 0x26d400045d58852 0xa04513823f0dee 0x1d4c352862304fe) (w 0x1b5436b88a90252 0xd642b485630da6 0x1f9419185d7142e 0x170428a85fd02ba)) (q (w 0x10e4418412987be 0x148c16185d50252 0x204c0298911134a 0x4a6191814a80a7) (w 0x1ebc3d284890ef9 0x1a8630e85db0f62 0x221a029c05310ad 0xf8c4844769954a))) (q (q (w 0x1e5403e8a4b1166 0x22ca3bec2870f8e 0x1e4403e8a4b0d3e 0x11ca34fc2870f86) (w 0x2422239c2ff0b82 0x1f452580c107d2 0xbbc1a887c70f2a 0x10943cb47c3850e)) (q (w 0x6ec1f4800890db 0x3041a888ff00fa 0x10941778287110e 0x11cc1f4c7c310da) (w 0x11ce17f82fd01ce 0x1f0e1ef85c10a29 0x1e5a436c02114b1 0x1da23c8c7910872))))) (q (q (q (q (w 0xa1c3e187910182 0x244423983df0b82 0x1fdc17f82ef134a 0x14e41c805305ea) (w 0x1aec30387451219 0x1b4c1ac44739152 0x1da653489888e8b 0x1e4601485d70fc9)) (q (w 0x27ea3e1c42f0fbd 0x5743a248bd890a 0x1454484c48b11f3 0x10a441383df0bc2) (w 0x204c41f87e50646 0x16f24a6c7b70b7e 0x13cc1ff840112e2 0x100614381bd0dd2))) (q (q (w 0x7141ef8a310559 0x15f4284850b071e 0x22a44b28623090a 0x98c1ab86d30d76) (w 0x1f943e783230bae 0x14ac26684010bfa 0x25343db85bf0bbe 0x1df41ef85148803)) (q (w 0x16fc34f85bf0852 0xb0c20082fd05fe 0x10064d280531222 0x10a433c88bd104d) (w 0xe443f28813039a 0x175c4b7450b907e 0x1e740de8a2c8cf3 0x1b4c4f389a10f9e)))) (q (q (q (w 0x14ac26687e50cf2 0xc742fe850b0bbe 0x10043fb82c30f6e 0xb4c4d280531222) (w 0x27ec25789e48803 0x203a257c3df0bc2 0x1cbc412450b934e 0x1b4c24486bb0fba)) (q (w 0xc7428589b11432 0x122630e85db05ea 0x203c4dd84251019 0xa74279450b9376) (w 0x183c308896b0812 0x14ac26682870b7a 0xf7c2f088ad0722 0x39c30e82c30a16))) (q (q (w 0x281c244450b8b7e 0xbd430e83510d42 0x22b450383908913 0x142c3fb82c30912) (w 0x2444073861d06a2 0xb4c20089a500a6 0x1545308a8880a7 0x168c1d7895b08f6)) (q (w 0x29e18580a702ea 0x29a185c309110d 0x29e3e8879f10a6 0x100605389790fa1) (w 0x1a22029c0531089 0x17f450b83590ad2 0x122613e82f5063a 0x26844b2844508dd))))))) (q (q (q (q (q (q (w 0xb74524891510c6 0x19d43a986d30eca 0x17f435e86bb0d7e 0x1bda222c2f5063a) (w 0x186c237c56d0ace 0x1a261428a748a17 0xc2a34fc45d08dd 0x110452d430b850e)) (q (w 0x110648a88630772 0xbaa3afc75f11dd 0x14cc2fc477d8aae 0xc743af45338bbe) (w 0x1e463c887928ebf 0x203618483070f11 0x1f3c41c80d51209 0x1e74183891102ba))) (q (q (w 0x2043db480f8612 0x1fdc18e82d31072 0xc4c3d148bd901e 0x7f414148ef8f0e) (w 0x7f61b884e3033a 0x27c0798411087d 0x130431281fd0056 0x20fc54385d314be)) (q (w 0x181c18e8053072a 0x22a4362815d1072 0x1a0436a87190da6 0x1edc48889a10dae) (w 0x1f9440b8678813f 0x177c29882c30536 0xb4c04f41fd8c0e 0x1c1435786e103fa)))) (q (q (q (w 0x1a6437b86470de2 0x218c513856908b6 0x1b543a98a490c2a 0x271c41c89a10da6) (w 0x1fdc18e8607117a 0xfb425182ef101e 0x27b204fc91100a6 0x27c14c85370536)) (q (w 0x1f0a04fc9a500a6 0x1e4a014c0290bae 0xc8c3e2814b0626 0x20643d687db125a) (w 0x7f62fe80291036 0xa0e04f861d1435 0x27c48882c303f9 0x9f4222890c83fb))) (q (q (w 0x2043e483070fee 0x20b43ef80cd0646 0x1e22208c9111042 0x17f449687bd0252) (w 0x20f44e58822887f 0xc1c21f46258c3a 0x121c244443f8612 0x1d7c50c814b0fba)) (q (w 0x189421f87f7155a 0x2444350841102ca 0x122c2cd441185de 0x1ec43ef882f0646) (w 0x28043ae44878bfa 0xbbc21f8617155a 0x122c369443f8bfa 0x20f441b87e11362))))) (q (q (q (q (w 0x10fe177861d087e 0xc8c06a814b11dd 0x59421f87b30f4a 0xe34203845b090e) (w 0x178445683df0536 0x7f42e082ef01ce 0x18744888053013e 0x3543f1841081ab)) (q (w 0x187404f83ed0586 0xa0c0fe805314ca 0x7f6321884e81ab 0x209a141c09f1061) (w 0x7f44888283084a 0x35404f861d06a2 0x1e7204fc2d300a6 0xab402786bb11f2))) (q (q (w 0x73419180cd0f9e 0x20fc3f288390a8e 0x236a027c5fd104e 0x1f9441c827d088a) (w 0x13c3fb8aad104e 0x18742ed84a31222 0x30c01d404f8f6e 0xe841ce807f0316)) (q (w 0x13c01dc53706ee 0xfb42e1839304de 0x14c04f82c30ed2 0x2aba027c91101ce) (w 0x17bc3a982ad144e 0x1b542b485630d76 0x5741ac8a170da6 0x270a03fc323019a)))) (q (q (q (w 0x1e741f1840d04a2 0x2043e7807f0a2a 0x209c3f288390646 0x13e448885c3013e) (w 0x13c16187690f6e 0x1fc2e1826e80ff 0x248414e806880ff 0x14c3b4804f00fe)) (q (w 0x1f7c21287dc809f 0x1aa44cb407f9222 0x1b4c2bf85690e42 0x28644d8833f142e) (w 0x2084412841d02ca 0xc8c02983951222 0x292424689148103 0x1afc3a986d30eca))) (q (q (w 0x20bc31686bd0d76 0xc8c04080cd084a 0x18742ed891100fe 0x1fc312882c80ff) (w 0x18742ed89110d42 0xbfc1f487f680ff 0x244407382f505fa 0x20401d807e8103)) (q (w 0x170c04f80e70726 0x1da402782c31222 0x190c532403b80a6 0xd443b4804f0076) (w 0x38201dc0530c3a 0x16cc1f181e10682 0x1fe0d687ce809f 0x2422040c48b0e89)))))) (q (q (q (q (q (w 0x20fc3f285150646 0x178416187b707be 0x170c488803b134a 0xe3416184ae81ab) (w 0x39c4d280d50a62 0x170c029803b1222 0x242a06ac5c304de 0xba440e8939094a)) (q (w 0x1b5424286bb0ea6 0x175c1ac8a190da6 0x20643ed81650646 0x35416180290f5a) (w 0xa648880530076 0x187416187e31311 0x544225807683c3 0x238c20a865f1142))) (q (q (w 0x53c1724077871a 0x143422980df02be 0x1dc2db85b307ce 0x784298838d0f22) (w 0xbd417f87f7050e 0x27c48880e70052 0xec06a82c30bc2 0xa61a8861d00a6)) (q (w 0x1b4c3ef848b105d 0x266c53983590296 0xc8c04040779222 0x266c03b878b0f36) (w 0x29cc43f40779222 0x290422d848702ca 0xe341ef85e10182 0x24440738029115a)))) (q (q (q (w 0x14c01d80d50586 0x4a43c340818c3a 0x20403b87b10f4a 0x22b41c683df0bc2) (w 0x187406a82c30052 0x14c01d891101ce 0x1c9c1e4841880ef 0x29cc3918997090a)) (q (w 0x2063cc878b0f36 0x27e03e86290011 0x122c38b414b8f7a 0x1f320f0c5170982) (w 0x27c3e5426f813e 0x29cc0a5826f03c2 0x10240cc847506ce 0x28dc53e830b1482))) (q (q (w 0x170c2f080810182 0x22b41c6838707be 0x14c48880e70c3a 0x263c3b18a408103) (w 0x124442a87a3146e 0xbfc3fb80810f0e 0x7f403b82f505fa 0xd442e182c30052)) (q (w 0x354029803b0c3a 0xee1ba83ae8053 0x134450440538806 0xa6169802880ef) (w 0x2063cf82850801 0x14a014c0291089 0x27b204fc5b30c22 0x14ec0db84f300ee))))) (q (q (q (q (w 0xb5a06ac3770b8a 0xc243ca414b8366 0x21401441e18fde 0x1ef20fec81f010b) (w 0x183c502426f80fa 0xba6307877c8507 0xf720e9c1d3032d 0x244c41c43758c02)) (q (w 0x1e7a1c9c2870f9e 0xb4c4af87d10152 0x1242054c80d050e 0x1eec2e18a7f131e) (w 0xe7640687b90f0e 0x66415085c305ad 0xe8615182a903e2 0x21921e4c5690725))) (q (q (w 0x1b321eec2b3038e 0xf241ee83330d32 0x242c30d85910bfe 0xdd407483f90c2e) (w 0x1b4c36a86bb0ea6 0x19c054839d1392 0x203416c8315010a 0x10d4051809d0136)) (q (w 0x8ac1e383ae87bb 0x243378205006e 0xa7c03e817505ca 0x1e7c2d1827114fe) (w 0x257c05488490fa2 0xde406828705a6 0x2a61c98a49116d 0x186a115c5ff116d)))) (q (q (q (w 0xfda138c4690792 0x6240ff85ff0ac6 0xb641c984c5033a 0xf2445b429f8136) (w 0xdd430b861b0bfe 0x158c27243e7901a 0x199c51788b7033a 0x124c07e85910892)) (q (w 0x1ab44f8829f098a 0x199c517870d0d0e 0xe4c16c841300ba 0x28c04e864d101a) (w 0xfa604d8037073a 0x27c414f819d0749 0x199c51783e90d5a 0x1c6c1c9864d00ba))) (q (q (w 0xf9c3ae87570eb6 0x10841fc83f307f6 0xb641ee8929085e 0xe74051809d101a) (w 0xc5421a809b006e 0xb0c084409b810a 0x2043f3409d8b86 0x2192040c09d1066)) (q (w 0x2761ba890b0ce2 0xc84084c42f0101 0xc5421a809b053f 0xdc16988528137) (w 0xdd413880a8806f 0x26bc2b181fe8153 0x7be0f581ef11aa 0x3ca0ffc60d108d)))))))) (q (q (q (q (q (q (q (w 0x1b5c34086a50742 0x39c4e4802d04d2 0xfc4272427186a2 0x8ac2b184c30b42) (w 0xf6a115c71b116e 0xff21d0c60108be 0x11a42b4836b0b3a 0x3f40f683a10456)) (q (w 0xaa415280c91456 0x124c34380ef0556 0x108421784130e1a 0x32638d8701010a) (w 0x15ec07c81ff1205 0x79c51981ef0c92 0xd7406480f30056 0x1d6c43486570e36))) (q (q (w 0x2a43a8875d0eae 0x199c16c87cf0726 0xe74138805d0d5a 0xa1c406809b006e) (w 0xde0428315086a 0x211a02ec63b11f5 0x15a430d409b9086 0xdd452488b708d2)) (q (w 0x1f3c09788308153 0xdc42985c3085e 0x10d42178081086a 0xc5421a829f062a) (w 0xc7c21a8108806f 0x27201bc315006e 0xff415484dd06de 0x15ec340870101e6)))) (q (q (q (w 0x3e4345868f03f6 0x4741e482e50726 0x1bc03583071206 0x284143826b0f9e) (w 0xc84235861b062a 0x17fc2cc85970bf6 0x6a037c0371116 0x240c04880c5131e)) (q (w 0xb4c3d1401b860e 0x158400d40818fa2 0x222c30d806f0bf6 0x44c18a83ed01ce) (w 0x10d4040825d08d6 0xb4c424406f806e 0x240c062c60d0f76 0x1d74348811901f2))) (q (q (w 0xc54042808100de 0xdc21a846b0142 0xeec38183fc80df 0x16642ff83a7076a) (w 0xdd4445861b0152 0x19841fe40a988d6 0x1c0408c811d0202 0x2a43ae87570d22)) (q (w 0x1bc13484130d0e 0xb6401b846b0142 0x29ec47d406f8642 0x1f4c054c7c90f8e) (w 0x222c07c85fb1206 0x11ac34687530232 0x3f600780348193 0xccc02d813f01e6))))) (q (q (q (q (w 0x193c37886cf0cb6 0x464347870107fa 0xc1c48183c901f2 0xfb407380810036) (w 0x28408982d9062a 0x11ac30d856106ea 0x2741da83fc8037 0xac0fd808d0e02)) (q (w 0x1a2c34781eb03ce 0xc1c08c80f305ca 0x24a43e7813d027e 0x16642ff801b04d2) (w 0x242c30d85fb0b2e 0x10cc23582871116 0xd74037825d0cfe 0x10bc21080c90daa))) (q (q (w 0xdc05082d9086a 0x24a200dc085062a 0x46408e813d00d6 0x1bc00d875d0d22) (w 0x108406486d506ba 0x28418a8085085e 0xb6401b843508d6 0x10bc21080c88037)) (q (w 0xd72015c0a1010a 0xac36a801b047a 0x6e18a8037086a 0x18343dd82bf0fd1) (w 0x153c2ec85868057 0x28bc4f884cb0b42 0x18c201bc0a307ea 0x27044aa8a570c76)))) (q (q (q (w 0x168202dc2b50542 0x222426580f30556 0x1ae33389f10c92 0x23ea037c2d30f61) (w 0xb4c3dd40819086 0x16f422b806f0102 0x131c40a8a570b86 0x892037c4bf0986)) (q (w 0x2e079800b001a 0x161c2ec85a1054a 0xfbc035806f0a9e 0x17fc4fb80370866) (w 0x1bdc23781fb0a86 0xfb448d82e705ca 0x118c1088287062a 0x1cdc333846908be))) (q (q (w 0x3e42bd400d8ca6 0xc5448d800d05ce 0x1084006c1ff050e 0x1d5c3ac86570d2a) (w 0x11a423f87510eba 0x99c21a808508be 0xc8400d8263047a 0x60c0cc805a806f)) (q (w 0x199c0248649044a 0xfc40d284e48093 0xa9427e873b0a52 0x1c6c3a887210552) (w 0x28c00585d90eae 0x153c2be85870092 0x150c2ff89f700de 0x1d6410883ed0dee)))))) (q (q (q (q (q (w 0x1cac3ae86950cae 0x1d442bd81fb0e6e 0x1d6c07c83a108de 0x211c18a87110926) (w 0x194c37584330716 0xff415489908017 0x1d7432b875101e6 0xaca024c7570e02)) (q (w 0x18c2035c593030e 0x23652b806f9086 0x13940e281cf102a 0x124074806b0312) (w 0x16c0cc8225076e 0x192444481831256 0x1a5435d821113e2 0x199c3ab871b0eba))) (q (q (w 0x3e42bd82e503f6 0xc540ff891b05ce 0x10cc4238751050e 0xdb402283bc8093) (w 0x10cc1e9800b0092 0x3e424983a108de 0xb9c17287110dfa 0xc540ff891b0ca6)) (q (w 0x142a005c75b050e 0x116005865306ea 0x11fc024c56d0c35 0x10bc005406b86ea) (w 0xc8401b806b0842 0x8f41338435010a 0x1e7a005c01b04c6 0x29e43184037836a)))) (q (q (q (w 0x16c01b8a570586 0x246c0ff82e51256 0xafc3dc409d850e 0x63415085c30fce) (w 0x246c0ff82e5013a 0xb0c3ef409d850e 0x178c03740c99066 0x1be4f0892b12aa)) (q (w 0x2c00d82631275 0x1fa416188488017 0x1f9c16987a481d3 0x24403781910ece) (w 0xb9404a80e9013a 0x246c14381ff05ce 0x16c046803680df 0x246c0ff82e51256))) (q (q (w 0x278c3cf4037850e 0x4140a187970f2a 0x116c006806700ca 0xdc10382e70d02) (w 0x7fc1728211108e 0x3614383151236 0xfc1fe8017043d 0x15b42cc88650146)) (q (w 0x344588617008a 0x7ec2bd80370306 0x211c17382e501f2 0x844143831503fe) (w 0x1acc36c86d70da6 0x1d4c51f83750dfe 0x6c005835d0daa 0xc7c04284351236))))) (q (q (q (q (w 0x2112006c42f0642 0x3a4064806f0102 0x34015842f002f 0x84418a808501ce) (w 0x3621084350036 0xfc0f8819b0001 0xf4407980750552 0x1bec016843307f2)) (q (w 0x1bdc34c88b70af6 0xc5448d82e701f2 0x1a0436c86d3050e 0xc7c1ae86d70d4a) (w 0x28fc1ba84690642 0x1b543a981ff001a 0x21400d800b06ba 0x149c0e685008003))) (q (q (w 0x1c242c284330716 0x1bc437387290e62 0x15ac2c885970d32 0x445886170ada) (w 0x1b4c390831f0af6 0x28fc1ba86d70d4a 0x246c17380f9001a 0xd7436a875303fe)) (q (w 0x21400d84350016 0x1f72000c287062a 0x2112005c7e70102 0x3a4005800d8586) (w 0x7fc000800b8192 0x10bc21a8315010a 0x11a42b688b08003 0x621080008057)))) (q (q (q (w 0x1e843cb805d0f3d 0xfe16c830903c2 0x3cc15488d512a1 0xff42198373006a) (w 0x1a144f886590202 0x199c33289290dca 0x86402180470ca6 0x46408e813d0426)) (q (w 0x1d5c32b86910e02 0x11ac05087510eba 0x3f41fe4035847a 0x10cc340870101e6) (w 0x4fc08e865d0d1e 0x1ac2cc821d08de 0xd41ba888b0c36 0x11ac05082d9010a))) (q (q (w 0x98c11e82670002 0x10cc33540358036 0x222c021859907fa 0x1bfc3a9811d06ea) (w 0x1b542b585670d1a 0xd41ae802b1162 0x423580a10036 0x88c00982208003)) (q (w 0x1d742bd86950c96 0x111c30d40138ea2 0x4e0098375147e 0x11bc1ba83a10eb5) (w 0x7ec0c180130037 0xb9c172803701f2 0xa1c48d81ff108e 0x104c38684930422))))))) (q (q (q (q (q (q (w 0x56402c81470ca6 0x2140ae816502c6 0x41a9831f0842 0x39c0628017062a) (w 0x5940ae8315010a 0x24ca00bc2110002 0x1ac435a86710eb2 0x9fc0cd81c70442)) (q (w 0x3e40fd801b0026 0xa1c01f82e705ca 0x199c386849303fe 0x4e20986510ca6) (w 0xfac49581950b79 0x5d44fc863105ca 0x1084009401b8c1a 0x57418a8085063e))) (q (q (w 0xd4c0b2816302b2 0x2a009c0170002 0x1834074400b862a 0x6c3c5400b8016) (w 0x295c2e182c314f2 0xa1c1f680e9108a 0x2c20783150422 0x1e2c161879e8017)) (q (w 0x214009800b0612 0x2e000816502ba 0x4e14380a71065 0x27e400bc90f0011) (w 0xa1c02e87971382 0x262a00dc5c312fa 0x24015c47b00aa 0xd60ba89f9075e)))) (q (q (q (w 0x4c00d87951042 0xb94054897d040a 0xd2009c287101a 0x1f4c3d0897d040a) (w 0xa1c1728013106a 0x2444d54013901a 0x11ec02a88eb025a 0x1f4c3d083af00fa)) (q (w 0x18343078611106a 0x1084009401b901a 0x5740b2800b0036 0x21418a800102aa) (w 0x2e23480488003 0x171c05e81c10541 0x621a8000806b 0xbfc04284350025))) (q (q (w 0xc54000842105fa 0x18e412a88588027 0x23fc3e385e7092e 0x1ec012866e806f) (w 0xebc0c089250376 0x81410088590012 0xb941a8803712fa 0x47c08289f902ea)) (q (w 0xa1c17782e70242 0x417e80130842 0xbfc3ce80e7062a 0x216401540138002) (w 0x5d44fc8009075e 0x1e844be82050402 0xb9400988350fa6 0xbbc1438315010a))))) (q (q (q (q (w 0x4e00082fd05fe 0xb8c08f8107002d 0x1e8442c807d0402 0x183400d88350fa6) (w 0xc5404280130b46 0xbf417f82ef050e 0x52c15040018002 0x621780008027)) (q (w 0x243a00bc2ff0f39 0x11ec028401b817a 0x8241d7885900ca 0x115445c4025840e) (w 0xb0c18b87e48057 0x600087f7108a 0x20fa01bc9051089 0x10d4000403f930a))) (q (q (w 0x156c12a858e8003 0x11629e89e48087 0x10a023c38d1095 0x12631985ab0bca) (w 0x182028c58d107d 0xd1c1a2862f0a0a 0x18ec4f2849709c2 0xb7a02ac60d00ba)) (q (w 0x22fc1c8405990ae 0x265a02dc63b13ba 0x48a02ec93913aa 0x9f402e883f0d4e) (w 0xe1c02d87e51072 0x39c02a84e10fee 0x21452b800107da 0x209c16f863b00b2)))) (q (q (q (w 0x421788308003 0x616f82c30842 0x202ac34b0939 0x2144238435056a) (w 0xf9424d84188003 0xb9412a863880b3 0xbf44c7405b868a 0xd3c27a405d83ca)) (q (w 0xbfc17a878c80c3 0x1be42b884480d7 0x1d637886011449 0x211203dc001103d) (w 0xf2c2bc408185a6 0x276041817e811b 0xc5c4b0887b094d 0x256c0eb8a088143))) (q (q (w 0x2822051c1b30b92 0x109441940a792fa 0xe4429c81a28153 0x1704022853309ee) (w 0x1de03b86e8808b 0x2c45048897120d 0x6f437480770616 0x163a03bc287060e)) (q (w 0x16f41a285590a0e 0x183414388fb0c5e 0x27205ec4970bce 0x220c4c384b3028a) (w 0x19204ec49707be 0x18bc433814f04b6 0x274440860911f6 0x1c1c2e488b3017a)))))) (q (q (q (w 0x125c1ef88830bce 0x284a04ec35101ce 0x209a05ec31f04be 0x1ec04e80c58856) (w 0xd14426409d80de 0x1740838a7f05d6 0x1e242de830b0352 0x10ec418405d850e)) (q (w 0x1e7204ec06f013a 0x65449540c982ba 0xa1c31c85bd05da 0xc5418b87f70c1a) (w 0x35402340e986b2 0x1b5c45385f51026 0x179c38385d101d2 0x3242e483df092e))) (w 0x10f41ef85c91166 0x39c24b88831142 0x4787be 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5704785945),(5,1711414592812843053),(6,1499256),(9,5030641754480161667739984596238484),(11,10469515325),(13,9002857882568352833669),(16,1098999269653364869),(18,4564081959505167645564283223515284),(19,1140924421),(20,8523808833),(21,122606016749714),(26,1031427680707518597),(27,983094),(28,905319193217540233),(29,1053962173867958469),(31,8781695138458540515430),(32,742796666782169733297973993489),(33,16040902827),(34,633900563679445029897114943614),(35,2843651302670206285790277352665787517649739801),(36,9445881521098123100331),(38,66498041368780108037496965),(39,2743304754758003472755484549831941673941442712),(40,140203772993638),(41,73753109063630654812078281),(42,77077286146200209800552631),(44,1148553159608295574),(45,631424986976067841270991962287),(46,190836492476329790763106665996313070785027157822636060),(48,73752924623211514339631268),(52,1040457422299799700),(53,102265050898493),(55,983080),(58,14611532732516992122940),(59,75567051312474447486083245),(61,14227611673),(62,102815948365981),(63,11074297900),(64,1384568),(66,8523522113),(70,130307833176236),(74,117658147291287),(76,7748456757111532191891),(77,141303955308640),(78,9445881483704190435353),(79,75869098245889224353587387),(80,436884901942714397),(81,1040448624461717673),(83,75565722894677019532304533),(84,1117015860943970329),(85,959369535638675603),(87,117108861280405),(92,1031445275242340485),(94,1441187618577834029),(98,14362288153),(103,14499532685342140456964),(105,1148547663124029610),(106,125908377215145),(108,8523364153085176242329),(109,11074158636),(114,11806208974137992650769),(117,14362935321),(123,4501550548920583028777),(127,3501383072076922298810711849723603158101622802),(129,1384502),(133,8707894651364685938852),(134,986391133604241540),(136,619035913036677177452637946002),(148,572010483352526877),(153,792376530320781445275872280607),(156,92917255905343),(164,75566940623008305008754866),(175,100067035119783),(179,1842025578270933025),(180,29015916919841163728584720),(181,1499160),(186,8080529691580627828893),(197,9003042549396407812244),(199,124805643911300),(201,71939609568164878675763374),(211,136354744041577),(220,8560320698775009304709),(223,8707894651364685750405),(233,68310876637340193592213667),(236,1040457421293019305),(238,619039842045590927745362346128),(254,14228119617),(255,16845856894),(278,170982179258472),(280,1062952328209211555),(287,4095654622005155168305),(292,68623971450508982361529346626880462888),(294,4686017987455702458406),(296,117109599527069),(300,41543162098846422859991187079067631779),(309,1807988108998335512592),(310,11437512780695071825939),(311,6899902028320287932460),(314,105564995944616),(315,26296534919090384597655577),(316,15906668716),(321,8670816494189718904986),(326,1022576860309072855975221190697),(327,544994935452770340),(342,1396149973036613654),(349,29015916919841163728584713),(369,855787295844155546),(372,8744815140217403359386),(376,11806488200064876781609),(386,9408708775686597656730),(389,117110539059357),(391,12953559068),(396,11806208974139200757801),(403,314468809833462620075262853136),(404,11437512782895236112425),(407,1765480877145907216),(408,9445881521099734106175),(411,106115691405456),(415,1720444884563640382),(416,9224218816401340883101),(423,130307497607341),(429,6490633545776634918178734066819117),(442,208913316880444),(445,73753035317191153861034117),(449,73752887671172173986431108),(450,13208364209366676987945),(467,4021867644610805334060),(479,114912388489360),(492,3800443646087973494825),(514,120960574849172),(523,122060220711062),(544,114852638836340133930172465),(550,1108007019066613958),(567,224307687669805),(569,8377167544001017398027964920586295),(583,77380661362296176107815099),(595,1441205211435089949),(630,8707908163813708046537),(631,1148547113099509926),(632,1062977070777794724),(635,1153058410180968574),(637,886400735498763035597200678959),(654,10847144907794861588519),(675,4501469480276449402921),(677,1098981125026644101),(690,13134563722822712401961),(695,115457101795695841518247991),(699,1058448727910678691),(705,3501383072076983180701843904725522697030959122),(714,1031445275242733716),(722,124808865546388),(723,1396185707433091110),(725,1153061708313116862),(746,14361894937),(770,14093884494344469831742),(780,940942028239799860733904650276),(783,108203546882503969046519846),(787,1720444884026638398),(790,11437445230550092947478),(794,1035937876733272169),(795,117659958976631),(798,141303955308608),(804,216056316706820),(805,218255339962372),(808,217706389553168),(809,224853215133712),(810,96717644530287597777657881),(813,3252489),(815,74356870952116174965637269),(817,3285261),(819,215507366297616),(820,129660245848911147956273160),(822,126034132481866612198375459),(825,3481959),(826,3416379),(829,609136625549358428175966994597),(830,3350807),(833,4949435369221809407900027179515964),(836,1031441424938541213),(840,3547421),(841,207266130002012),(842,3547437),(843,3547433),(844,216061149134924),(846,162181052350480),(847,1837528577861197869),(850,3449129),(852,38387305919409498479984711),(853,114851273619632348413141022),(857,3416365),(859,93696104951668803683893295),(860,11437553339481406758953),(861,3383607),(863,3449143),(865,3547447),(866,3383611),(867,8154447272264659714180),(869,3547451),(872,990909029164671124),(878,36574359943354027390402592),(879,138003005153428),(881,3252549),(884,125906632155284),(886,1040453574143320214),(887,4095654622005155168302),(888,217710416576588),(889,116561655308313),(890,1783634366896242717),(892,9408708775686597656746),(900,8052849504587070771455789512204306),(901,32040076422541273759055902),(903,8707894644214571630725),(906,9003078578194030895252),(908,3416421),(910,106114751766686),(912,3383655),(914,4949435369223912697051987509067924),(918,7933059316282608001171),(919,11437445230550361497641),(921,1031445275242807497),(922,201763470950416),(924,75566940582470409327886514),(926,999917328870736022),(927,900803496478777368),(930,1855518784765788192),(931,117661167190137),(932,89464348038147043567673352),(934,1144024266716463225),(935,123159664853113),(937,3416445),(938,66498779274589998065082515),(944,65893984296366659362726035),(947,1148520721598955670),(967,9003042556542897651817),(991,14647093138680357363716),(1017,1026922981165473850),(1018,129757943210147),(1024,89464237222583958203867144),(1025,9408938480159858057399),(1029,12684861484),(1032,8154447273364238590130),(1057,141304358969440),(1061,126459139006569),(1064,138003474981012),(1069,17114816716),(1070,3121529),(1071,209465086230632),(1072,4501550554418477072444),(1073,208915732856892),(1074,3911115109376611991556),(1076,3547457),(1077,36876074875930963876356137),(1078,1098999269653364898),(1079,1697892797807820832),(1080,1053968771944571045),(1081,1026915284316102803),(1082,255035295425001064963810598944),(1083,2089249140121793214143371439054880),(1084,8154420250116200046739),(1086,4501419920889137823776),(1089,1148539965200285846),(1090,886458763938104537794700689430),(1091,959370086669648029),(1094,1098999269652897939),(1095,1108007568553976006),(1096,10478187518766954528788),(1097,117108861214852),(1098,886400735498763035597200613417),(1099,75567051312472798621507762),(1100,7261870228034970581103202684821545),(1101,14094316844858177667182),(1102,125905155670162),(1103,15369281682),(1104,100065961246871),(1105,90675745743992145096056868),(1106,1466500),(1107,3449209),(1108,3383679),(1109,73752924596187168735658117),(1111,5172623589183428988410565947334834),(1112,3984911086825136062496),(1113,1099002018432434333),(1114,9408947493956987895995),(1115,3911115109377417396240),(1117,75566940623006104307515555),(1119,140754200355045),(1120,10268180520),(1121,4295295000),(1122,7859114700806403817619),(1123,8449631219985530691716),(1124,206716307038309),(1125,1384472),(1126,959364587500781715),(1127,1098999270056042644),(1128,1711433285852733469),(1129,36876222265208480033177612),(1131,13134626772667739963428),(1132,8560320698775009566884),(1134,208913383784507),(1135,1098995420221309075),(1136,117112149655684),(1137,1040449725517078678),(1138,9445859000902036734078),(1139,125908377297061),(1140,9002857882568352882836),(1142,1148536116775272598),(1144,12550824068),(1145,13134550211474074664996),(1146,36574359943374920862957604),(1147,89464237222574612355031048),(1149,9445881521098324631742),(1150,140200551866512),(1152,2039872),(1153,1126004372998037658),(1157,208913383784499),(1161,1031427680707649684),(1163,631423777755086811763161129138),(1164,11806208974139200823344),(1165,12685107228),(1166,1031441426750709908),(1167,68010194767478374821666956),(1168,1040457422299799716),(1169,9003042553245503996109),(1171,7932942225441276723347),(1172,38083487868852574695440400),(1173,131403183644834),(1174,36875964177433980161040409),(1175,89464311009554755215458312),(1176,32644797613767974040444964),(1178,114861087431616193936982052),(1179,486424497843789872),(1180,11437445230550093021225),(1182,1098981125026816148),(1183,1130524467044917449),(1184,73753182900152593737392292),(1185,1153058410315161801),(1186,2924841),(1187,11806208975238779346969),(1188,11806208975238712238105),(1189,609131486839735705318500524178),(1191,140204578652364),(1193,109959283810345),(1195,1013427027301343380),(1196,1098999269787607188),(1197,1098981125026775188),(1198,215421214167891416914088689689),(1200,208913719320605),(1201,75566940623002805772632227),(1202,1720444884563509310),(1203,9003042535650968756372),(1204,1396170314471628838),(1205,1053968221517553861),(1206,1148548761762881719),(1209,15301713965),(1210,8781695141207789461705),(1211,8670825501939333521581),(1213,1153058410180960457),(1214,9224227824150619988131),(1215,8449410519962276364451),(1216,125352446599209),(1217,122060220317767),(1222,2039832),(1225,38387305919409498479771664),(1226,75566940622992358264578211),(1227,13208332683067693391913),(1228,1121526065091354788),(1230,131407546204334),(1231,13134550210374361522217),(1232,11806488200064876650521),(1233,75566940623001156840734867),(1236,89464347903035205851840537),(1238,10920940892388331929605),(1241,12685107244),(1243,9003074083389556687011),(1244,125909316288644),(1246,89464347821974261319671843),(1247,9408938480160462266546),(1250,106115556016156),(1251,12683935772),(1252,11806208974137992618001),(1254,11806488200064943906857),(1255,3726688208735562776580),(1256,1031415580978757704),(1257,208912914014237),(1259,15369789542),(1260,631423777976479281239706665138),(1267,1441187619047579689),(1268,616564265785070709825361739938),(1269,89464348038150891925479432),(1270,8560320691627378376852),(1271,959369536578289817),(1272,216057726263300),(1273,2924855),(1274,819743653069250706),(1276,9224227824150619857043),(1279,1098999269653110932),(1281,1711453628495732801),(1284,14295515285),(1285,9002970490153102155909),(1286,75566940623006105717063858),(1288,1098999269787607236),(1289,1441187619047604269),(1290,208913853808700),(1291,4685959419220137009184),(1294,38387305887873854989656080),(1295,114861087431616193937244228),(1296,11806353092076122742801),(1297,6490633545776634918178734066819120),(1299,208913316675613),(1300,208913719582780),(1306,5192928283521803696368466437267602),(1309,216061149192285),(1310,77078097856988695796269234),(1311,208914390417453),(1312,1121517267924459668),(1313,886458763938104537795170590761),(1314,206716307038249),(1315,69823915659915026832359586),(1316,208914390753340),(1317,959364588775964829),(1318,5030641751457478143284042659987604),(1319,7859218302290470535301),(1321,108312969625746),(1322,1711437683899203613),(1323,16712130686),(1327,14093884496543895527471),(1330,1153058409308397769),(1331,206716307046455),(1333,124826276812127627341389865),(1334,73752924623204367514050724),(1335,1711427238538879036),(1336,1711423390248181820),(1339,8449599694786998206597),(1342,9002970490153102188677),(1343,9408695264887715373203),(1344,71032841529075849917472932),(1346,1253430),(1347,126459139391593),(1350,11806208974138261184544),(1351,940931146726656037728729505821),(1352,125905155539076),(1353,4649079464413601824814),(1354,11806208965891655467037),(1355,881482222941559790541868433444),(1357,9003042549396407623828),(1359,8338730053320861573163),(1361,73752887671166673878155396),(1366,837769594772398143),(1368,102266124640317),(1369,94905178124557991190831130),(1375,1693419988264460329),(1376,900812292571799592),(1379,231455318786152)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478386,get4 s2478386 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478386 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1912064c7350b09 0x2742f98351008e 0x22ca023c07b00de 0x172402e409d8b92) (w 0x2ac417e82ff0c1a 0x179c1ef804705de 0x314037404780f6 0x272023c7e5008e)) (q (w 0x854135405d87be 0x4cc1ab809d8472 0x1d2c362886905b6 0x180c2fa88610e82) (w 0xd5c04e861481d3 0x21a43a982db0266 0x1d043a587430d8a 0x182c22c409d8c06))) (q (q (w 0x16f42ac863881e7 0x23141d782b90c12 0x3f62f482850b92 0x1e0a080c6091419) (w 0x2a63a788290152 0x2482084ca970f69 0x180c2a34119913e 0x2062f98080823b)) (q (w 0x47e06085c911bd 0x1022090c85b1329 0x8c2e480c107be 0x2a2091c285110e) (w 0xb0c23c80a98582 0x4840918008825b 0x11f4443812d07be 0x48e2e482850bd2)))) (q (q (q (w 0x138c0848a45106d 0x1b5436b8719114e 0x1fc421d87728213 0xbd40848356825f) (w 0x1ffc21d87748213 0xd9c422812f0212 0x2a1c3188315023e 0x1574119825d0c8a)) (q (w 0x49425f85530ab2 0x1ce446285bd0386 0xebc06e86090202 0x4840918003124e) (w 0xafc0cc812d07be 0x172416182c1110e 0x17a415e82850182 0x42623e847508f2))) (q (q (w 0x231407e80dd0939 0x11e414280c10132 0x424093847d08ea 0x186c30187f28133) (w 0x10ec3bf40dd8c2e 0x229c2fa85cd105e 0xc4c16080dd0eae 0x116c08482ef0612)) (q (w 0x4041d740dd88f2 0x11d423e80dd01fb 0x3762e482850bd2 0x172415f8a7d0c69) (w 0x2445d83ae823f 0x3f408f8099129e 0x17a423a847d01ba 0xeba04cc5c9050a))))) (q (q (q (q (w 0xa1404c80dd947a 0x26623e84750bd2 0x11d42f4828501b9 0x47441d40dd88fa) (w 0x201c3dc87d11082 0xebc08082bf0586 0x1fdc2f482850b92 0x11d415e809901ba)) (q (w 0x424189830908fa 0x18c402a862e8133 0x17a408585510c8a 0x342f980a880ab) (w 0x11e404c83df0153 0x37618c88b68133 0x2ac43e082f70fd5 0x27e4011818e81fb))) (q (q (w 0xd0c306830b1006 0x3042e4840b0612 0x256405440238132 0x2a604c80c10b92) (w 0x1d0c3a989730c29 0x173c43588228213 0x4244c085f50b26 0x1db421587ae8213)) (q (w 0x17416082bf0212 0x10ac3f741098c06 0x17416081090ee6 0x42615e80fd0152) (w 0x4243e3842b0edd 0x426054805d0582 0x6ec2e488e11165 0xa1408482511496)))) (q (q (q (w 0x7448f41098152 0x9404a800903ba 0xd040ba8023009e 0xc2c17282e713f2) (w 0x42418483430c1a 0xa1406080a900ba 0xb0415f80990bd2 0x27e401a8a908047)) (q (w 0xc241a1860d0616 0xe042024025850a 0x26406083e30012 0x26406085c9080e) (w 0x13bc2a040358046 0x1fd44db8377071e 0x182439c855707be 0xd2415b8197041e))) (q (q (w 0xafc2f482850b92 0x134434480250586 0x13e01180350362 0x83a02ec8af0815) (w 0x65c277850f04aa 0x17a449081db071e 0x18c24e409589a2 0x19143188633133a)) (q (w 0xaf44b5810b12ae 0xf841ef85b30586 0xa142f4809900ba 0x152031c5c90182) (w 0x18c3a3837712ae 0x16cc1ef83e1012a 0x13440d8804f00ba 0x8c3448025006a)))))) (q (q (q (q (q (w 0xaf414280c10b92 0xb0416180990bd2 0x1c64272400d801a 0x24b432a85970daa) (w 0x139a011c1a10ad6 0x6842b588f7128a 0x1cba012c52304c6 0x15ac49a4035862e)) (q (w 0x11e0f28046809f 0x1562e480b112b5 0xb9202ec523133d 0x144c47a40638412) (w 0x1161648044812b 0x2a7a04cc30b0ed5 0x1b0c15782db038a 0xd5a054c27d0d96))) (q (q (w 0x1d4c4b286230882 0x1d2c3a188a910d2 0x17f401485cb0e82 0x47603e876e8213) (w 0x47e18e82f50211 0x23a2090c3df0d05 0x181c2b741238512 0x49e1968472824b)) (q (w 0x14e2db84d700a5 0x23e07a808f13e9 0x3d630481490c61 0xacc157813f01a1) (w 0x4b6266894081a3 0x186a097c5e50201 0x1d4c30c413d90ba 0x1d4c027413f8e32)))) (q (q (q (w 0x68454a86d50e32 0x13a0a2c2ff0a42 0x51e3a987190342 0x7e409b82470575) (w 0x1a5c434835703e6 0x185c34f86148293 0x17142db80608297 0x5661a789b680c3)) (q (w 0x14720b1c53713d9 0x8ec03981e90d3a 0xd6415782db0266 0x21a436186cb1232) (w 0x60618b827d0ba2 0x9ac0b48a270d55 0x1cc07681350952 0x24641ac823b03d2))) (q (q (w 0xbd430a86170772 0x174415782b10c06 0x19a2076c31704fa 0x74429281e907a2) (w 0x45c34d86fb004e 0x1a6445b80a1022a 0x6142a480ff10ca 0x4ec04584430482)) (q (w 0x1b6c36282dd05b6 0xac415780ed0da6 0x185c1dc831704fa 0x17d40c0875d0c2a) (w 0x9e30182f50ba2 0x22c22181150b05 0x4cc1ac88610c2e 0x6043a982b105ba))))) (q (q (q (q (w 0x1d0c35d86c510d2 0x9f42e887410e96 0x3fe30182f5062e 0x1861f083ff00c1) (w 0x218208ac56b10c1 0x18fc47d41178ba2 0x1be209ac3390c1a 0x127402d4169850e)) (q (w 0x60e44f82788303 0x117430941858616 0xa2c46641878c02 0x2de05b82a08313) (w 0xd720c7c32d0491 0x1e020a4c8690292 0x133c54040eb81d6 0xc0c1824191837a))) (q (q (w 0x13e42f84197850e 0x68e27c85408337 0x20fa0d4c4f90721 0x13e426c41b589a6) (w 0x71627c88708387 0x212a0e7c503107d 0x142441f41d189f2 0x76e27c858e83af)) (q (w 0x20fa0eec4f903c5 0x14c441f41e18a5a 0x79e2f6883e83c7 0x20fa0f4c535107d) (w 0x177c41f41eb8a5e 0x7be2f5883e83db 0x20fa0f8c5e5107d 0x141441f41f38a56)))) (q (q (q (w 0x83e27c853e8413 0x20fa109c4d5107d 0xe3441f42158b12 0x87645f883e8433) (w 0x20fa10fc8e3107d 0x34c41f42239242 0x8964cc883e81a7 0x20fa0c9c193107d)) (q (w 0x299441f422b93d2 0x8ee523883e8467 0x20fa11ec4f9150d 0x13bc41f42418dda) (w 0x36606c883e848f 0x20fa124c67b107d 0x76441f406980d2 0x9564bd883e83b3))) (q (q (w 0x20fa12cc4f904b1 0x28c41f425b92ea 0x406080883e8147 0x20fa08cc119107d) (w 0x4b441f412f825e 0x10e27c8042825b 0x21d212fc5cb0051 0x17d2133c27d062e)) (q (w 0x252c20d42718b96 0xa962e08408853f 0x9be3ea826f0f15 0x16fc4eb81f309e5) (w 0x1fdc18188048553 0xabe16687808557 0xad640f842d1061 0xad409a841f104d))))))) (q (q (q (q (q (q (w 0x211209ac805103e 0x201409a82b5859e 0x1014060802a826b 0xebc1e583c70eaa) (w 0x4d40cb848f08aa 0x183402488050672 0xeba024c8050672 0x115405f82b78e2a)) (q (w 0xa4c31980090056 0x16a42d785bb0522 0x123c02486f905c6 0x4d440283390c1a) (w 0x15d440888aa8093 0xa82149c715075e 0x16b402d820d0452 0x155c19c860d0526))) (q (q (w 0x1724002802b05c2 0x2844413405b8186 0x9e41e385c50846 0x155c101808d0af2) (w 0xebc2e48714811b 0x240868091012e 0x834001805a841b 0x60202dc557011a)) (q (w 0x171420585ad07be 0x134032820104f2 0xce40ba860d017e 0x2403e8184809b) (w 0xebc1e583c7009a 0x16c53f8175020a 0x155c418833905c2 0x18f44228169032e)))) (q (q (q (w 0xaac09a80490c7e 0x12640287f70c3a 0xa8444f81bb04f1 0xc1438a090b92) (w 0x6c44434005800a 0x24088807d04f2 0x13ac204404d91e2 0x7bc062405b84f2)) (q (w 0x16c2b88839051e 0x172415085bd0332 0x25c2a985550ac2 0x15541d6804d0122) (w 0xabc47882e90aae 0x7bc2de404d856a 0x10f4409405b87be 0x21140cd8223011b))) (q (q (w 0x43404882b6812f 0x84413c40918012 0x80c03e8110817f 0x2c438a407d800e) (w 0x8a402a410587c6 0xebc2bc861105d6 0xf8c2e48091020a 0x24602688f10012)) (q (w 0x1c09181830541 0x13443c78860820b 0x15e413c8301078e 0x7ba09ac5610f9e) (w 0x25f404b833503ba 0x1844bf86110b7a 0x80c47884d1069e 0x119c25c883080c3))))) (q (q (q (q (w 0x1d4c17186130056 0x1d0c1af836306c2 0xf3c1e18271045e 0x1842ba81a70796) (w 0xa743ce81350406 0x1e042e581050182 0xaf416682cb108a 0x13447885611202)) (q (w 0x24400388470bfa 0x1f2030c805000a 0x171413c85750752 0x13404880610b46) (w 0x20143fb800511e2 0x85c0fb40058092 0x81c0e9404983ea 0x2ec4ac404d8522))) (q (q (w 0xc6c0ab835880c3 0x229c2898a668123 0x268436986d7031e 0x2da04bc5d10c0e) (w 0x2c403440b78376 0x225c03e41058232 0xe8a08cc1ed0426 0x218209ac3c50782)) (q (w 0xb432841698bfa 0xe9a016c70903ee 0x3b42fa41758a26 0x8ac003829e81db) (w 0x9320c0c5e10432 0x24620c1c51b039a 0x30c2a5418585ea 0xe5c4cb418f8b92)))) (q (q (q (w 0xddc4634197925e 0x17340cb80948337 0x2a619680a8832f 0x20c20bcc1791061) (w 0x5dc41841d38c7e 0x5ce0b9883082ef 0x20c20eec4791061 0x11ec418420d87aa)) (q (w 0x8a623b8830842f 0x20c2115c4971061 0x1264418422f892a 0xa4e2568830849b) (w 0x20c2155c4b11061 0x11c441842b787ae 0x5c60b888308573 0x20c20b7c16f1061))) (q (q (w 0x5f4418416d82da 0x5ee0bd883082fb 0x20c215dc4bd1061 0x12dc41842c98966) (w 0xb8625a883085bf 0x1272171c4bb1061 0x128c24f42e98946 0xc0e251848085db)) (q (w 0x1952092c5d70249 0xbcc048430585fa 0x8e17e80228123 0x60208ac5fd0229) (w 0xbd4074418183c6 0xb7c04182c881d3 0x78e10c84148107 0xb260f089d709d9)))))) (q (q (q (q (q (w 0x5fc03282070df1 0x30414d8143021e 0x116400382890176 0xb7c43684070106) (w 0x20e30583e10572 0x43e15b817d05c5 0xe7a0a1c0010f01 0xa9c27e417f856e)) (q (w 0x2ec09142078b3e 0xdc437186f0854f 0x7bc1ef81e28617 0x2aca189c48503c7) (w 0x16f218cc27d065a 0x1cca0f3c28503ce 0xe9a196c3e10572 0x2582199c3b90a8a))) (q (q (w 0x1cc074433590be 0x21a449c818506b2 0x1d043a580ff0d76 0x9f42e885f5062e) (w 0x6160bc836481d3 0x192147c56b051d 0x25920b8c17102fa 0x21bc2fa417d84be)) (q (w 0x251a19cc2ff04bf 0x864226434185fe 0xbd407441ef83de 0xea41d6857481d3) (w 0xd260ed862e8687 0x289a1a5c22b0829 0xee40ba434f85f2 0xd3c30b8a670a92)))) (q (q (q (w 0x1b143a988a705b6 0x180c36986d50dae 0x120a0bac31704fa 0x172c08a4353878a) (w 0xcde19b82e486af 0x32433380cf1109 0x26f451f832100da 0x279c05e81f7135a)) (q (w 0x1c8443486970ea6 0x1d043a587430d76 0x146c0e68a450dba 0x33e17e85d904c6) (w 0x25721b0c46f14dd 0x23621b1c31704fa 0xa2c14f43658a76 0x71c336436b8b76))) (q (q (w 0x192c4e7819d04fe 0x71e14589a2833b 0x27aa0a0c1410e15 0x2643bc427f84d2) (w 0x1dac08e80ae8133 0xc8c08440af8ee6 0xdb603d8780823b 0xdbe0bd82b705c5)) (q (w 0x5be0bd816f00c9 0x5ee1ef85e70695 0x7f21b9c03b0351 0xa4423438d8b92) (w 0xe4e104862e8723 0xd2a1cbc1b50abd 0x2a6c0b1439d87be 0x8a41d741638b86))))) (q (q (q (q (w 0xe8e26883648743 0xc9452f861f0c4d 0x25b2192c5810396 0x3840ec815103b6) (w 0x1343b383df071e 0x7542bb880306ca 0x171400384d10356 0x13629289a8800f)) (q (w 0x3862e8851b1129 0x1d0435d803501fd 0x17fc30086f081ff 0x18c40a982e88357) (w 0x16a44ff41d58c5e 0x76e10a863883b3 0x3fe2e880ff0be9 0x22c0ba84430b05))) (q (q (w 0xb7430a86170276 0x1b1430182f5004e 0x1b5c45386d50ea6 0x9f436986bb0562) (w 0x1012013c5d1062e 0xc7c35b408b8176 0x5360a682e88277 0x17241bc80c30811)) (q (w 0x183c148806282eb 0x10e421b878280c7 0x2a630380a88523 0x452158c24b09f5) (w 0x45642385cd0a3e 0x179c115888f103d 0x10dc1ca81a9022a 0x4562138431104e)))) (q (q (q (w 0x22c2093c3df024d 0x25a21b2c46702c2 0x13fc27e857d0662 0xcc62ec86bb0e42) (w 0x101c1b3845b143d 0x1d0453343798812 0x4d4104839e872b 0x2843ca4135878a)) (q (w 0xe7e3f2816506c6 0xe7c3b580a10ee1 0x1fdc40282f5073f 0x7bc071814f1022) (w 0x11442de81890386 0xf1418183ad089e 0x241f184090706 0xf6408040e38b86))) (q (q (w 0x6263b687710f0a 0x6d409781811055 0x4bc49c806e825f 0xd8c1ac86d30d76) (w 0x1f940b2827d062e 0x10241c1803b0312 0x4be17a85f30052 0x2443c87f7100a)) (q (w 0x17dc071847511c2 0xb0c14c829d052e 0x6ec0d681bd05aa 0xb3c2e1845b0366) (w 0x80c363807c81c7 0x256c0c7860d1412 0x21f20c0c287060e 0x1f9417a8603062e)))))))) (q (q (q (q (q (q (q (w 0xb543c0845b02ca 0x24040c087f7001a 0x1f92006c5c301c6 0x1e7416180a18142) (w 0x170c0c087f7001a 0x8d2006c90101c6 0x1b1c18183cb079a 0x63c02a80090406)) (q (w 0x17cc1c840e3860e 0x18041b08a228303 0x52e17e8a3f0296 0x62629289d11301) (w 0x2112006c00d0f9d 0xf2c1d741ad9202 0x6ce48e859507c2 0x20120d7c1af0f9d))) (q (q (w 0xa6642381c38052 0x9e21b0c1bd0f9d 0x57c0ef80d300fa 0xfc123819303d2) (w 0x8540da83ad0432 0x34e0c887ce807f 0x57e0e081e106f5 0x29a02dc5c900b5)) (q (w 0x3b2053c6e9060e 0x1b2436286bf0ea2 0x8e413540ed8ba2 0x27407682db0266) (w 0x9c1ac891900e6 0x9f418b82f50c06 0x245c0a68638804f 0x10e17382e50086)))) (q (q (q (w 0x1c84454889b1131 0x276144896680e7 0xe14076c7210729 0x207a099c8390a36) (w 0x6441d7414d886a 0x1d320c9c377065a 0x1cf447684850c42 0x64a0dac74707be)) (q (w 0x5340da837714da 0x19240cf87cf0b8e 0xe2c0fa86e70332 0x13241c3843d01de) (w 0x13fc06384bf0b2e 0x1a5c136888501c2 0x1d2c35d87211152 0x73428d85d10e82))) (q (q (w 0x17442fa87810266 0x1e04215843b0a36 0x64e166880481df 0x67e1c58a3b0dcd) (w 0x12ac2428899104d 0x131c3a086bb033e 0x108c28d80e114ce 0x1d042fa419f886e)) (q (w 0x17440cf81b58e42 0x146c13f807102ce 0x1bac190831f0ca6 0x1c621b84230716) (w 0x146c2e88ac70e25 0x146c2e8822c833f 0x1d2c34b807083bf 0x146c2e885f5033e))))) (q (q (q (q (w 0x1c40da84fe80e3 0x1c60e6851b0ba2 0x1c4076c0ed1485 0x3b2038c51b03be) (w 0xe52076c1df0a36 0xb343fe419f8a36 0x6d621180ef00e2 0x20220acc1590f9d)) (q (w 0x3ba0f4c7fb11da 0x18840f4822d859a 0x165c4548899090a 0x221406381b501c2) (w 0x1c8427f838703be 0x174428d81cd033e 0x66a038c42d00e2 0x66e2e285b71416))) (q (q (w 0x1ba440f80b31405 0x1f3c2cb81bd13de 0x1c843a980cf01c2 0x1d043a187f70646) (w 0x20142fa80e901da 0x209c077851b0ba2 0x1d02059c133045a 0x77c2fe827100e6)) (q (w 0x2cc28d85d1108e 0x1d04390889880e7 0x146c2e885f503be 0x1c405980730456) (w 0x1aec01a880480e3 0x2a4a039c2cd0e82 0xbdc0058a3f06ea 0x1dac06687948017)))) (q (q (q (w 0x2cc18881848167 0x16ac115824d0e3a 0x15f440280b383a6 0xc5400587cf108e) (w 0x1c4039875313a6 0x169c19480350e86 0x1aec49c81cd0566 0x2e2e8874104fa)) (q (w 0xf7c2f3822b0831 0x2a4a067c7fb0ffa 0x185430b854508da 0x38630182f9069e) (w 0x28fc01682650191 0x33c05987cf05ee 0x3843c0826d019a 0x1d4c3a586970afa))) (q (q (w 0x169c19480350e86 0x31c49c832b062a 0x73413e86bb0566 0x1c428d88470e82) (w 0x1d0435d81cd0b4e 0xd40c9800b0ba2 0x1e0421d87410d76 0x6cc085400b80e6)) (q (w 0x2ec1bb819b0322 0x2c2fa402d837a 0x1f3a005c51b0ba2 0x10ac42240738402) (w 0x209c16887810102 0x172406081dd12b2 0xb443c08001103e 0x20442288050876)))))) (q (q (q (q (q (w 0x2ce16582d10f02 0x211a067c211004d 0x33c02340e18bd2 0xb443c082bf0fca) (w 0x33e040884503ca 0x209c41c80d5024d 0xafc3f28363012e 0x5744a4881f0da6)) (q (w 0xc7416887810002 0x79406788470b96 0x2cc3ce87f705e6 0xb2c0408845100a) (w 0x1c0538046812f 0x211a003c0e70c1a 0x207c04b80070272 0x1f3a003c3150002))) (q (q (w 0x1c12f40a78462 0x17341d188130a32 0xbfc0db8081108a 0x440f80b30f3a) (w 0x13c41bb8812800f 0x158412f85110a32 0x11c4238a170646 0x282449e82bf0fca)) (q (w 0x417f881f000e 0x173404b80b30f3a 0x6dc2e38081108a 0x33e1658804800f) (w 0x5740674007800e 0x1e059879d000e 0x11c4be8a091279 0x1f9419188470c1a)))) (q (q (q (w 0x172418a8097057e 0x1efa06ac001103e 0x137c37a861b0766 0xa3c08a8973034a) (w 0x1d4c06a83070f9e 0x17d412f87430e32 0x2014000815d05fe 0x25c059879d0596)) (q (w 0x20442281d10b9a 0x232c00388390982 0x11e0518046800f 0x204c413831302f9) (w 0x1b4c21e842b1152 0x11c42383230682 0x1e7400380970546 0x207c04088450166))) (q (q (w 0x40c16887810002 0x86c30a4007819e 0xc402681f70092 0x4ec19080c8808f) (w 0x902024c0711272 0xd1c06b87f70016 0x622026c0070f6e 0x3fc005834d04ae)) (q (w 0x5fa040c35105b2 0x25e10c81ef06a6 0x1c43fb857d1169 0x28e00387b70016) (w 0x5bc01c813505c1 0x76c1d78051041a 0x35c2d983e50c72 0x28c10c8241082a))))) (q (q (q (q (w 0xeba051c5e70456 0xc2410b81e1007e 0x183404b81ef04b6 0x5bc15b82e10072) (w 0x23f41b7862b068a 0x1edc02680810fee 0x211c051822b000e 0x209c16087e5010a)) (q (w 0x10b42188813083e 0xe60a68781103e 0x18b40638983040d 0x1d0435d87211272) (w 0xc5401c851b148a 0x214423822b0146 0x1f942e880070f6e 0x204c20f88270582))) (q (q (w 0x1e0440f842d0862 0x5343c08193029a 0xfe16782988073 0xb3c40280011319) (w 0x13601c8845103e 0x1f3a040c30d0f9d 0x6ec3e7408584e6 0x28e11b87ce812f)) (q (w 0x1f3a059c5730f9d 0x84410540c7846a 0x35610187ce819f 0x15e206bc5710f9d) (w 0x8143e740ed8422 0x3fe4bb87ce81df 0x1f3a081c2111255 0x1d843e741158e4a)))) (q (q (q (w 0x4ce4f787ce824f 0x9d209ac9030f9d 0x25f43e741398422 0x5be12887ce829b) (w 0x1f3a0bec9130f9d 0x6c3e7417f8dd2 0x61614187ce8037 0x1f3a03bc0770f9d)) (q (w 0x4c3e7418990f2 0x48e09187ce8027 0x3f202ac0550f9d 0x84443940fd8422) (w 0x1f603e87ce8323 0x1f3a08cc1190f9d 0x2dc3e7418f831e 0x66e52687ce816f))) (q (q (w 0x1f3a0cfc2a70f9d 0x38c3e741a5837e 0xb601687ce81c7 0x170c0ee80c1080d) (w 0x101452982a08367 0x5bc2dd83e3036b 0x202c0d981dd0182 0x6a41b541b38b86)) (q (w 0xb54161821d02fa 0xfe2f9803e8377 0xdaa0dec3ed0099 0x28d20dfc5b50726) (w 0xd2c20b85b30126 0x17744a181bb0352 0x8ac16a82c31086 0x25c4704093807e))))))) (q (q (q (q (q (q (w 0x46630681188377 0x93c0588115075d 0x53c1a680df04a6 0x26fc2d581011106) (w 0x73c0df822b07be 0x209c1ce822b0412 0xb5416182cf0bba 0x207c30e85c309ee)) (q (w 0x37e01f8843037a 0x63c08c8a091545 0x87406f8287022b 0x6f440f85c30466) (w 0xa9206fc03f1086 0xe641718883011e 0xe7411583df0736 0x210c27b85dd104e))) (q (q (w 0xb4c161820f0c3a 0x187442185c309ee 0x250c04980ea811f 0xb542ee80df011e) (w 0xfc42181bd103e 0x9842a680c88127 0x3ec13b838504d2 0x37e30e879d1072)) (q (w 0x1e0406f894301d5 0x19d433982db05ba 0xc5c01a86bd0d82 0x17cc03785dd04fa) (w 0x1f9417a8603081e 0x207c0d98093006b 0xb0c01f8843037a 0x1e0206fc90105aa)))) (q (q (q (w 0x37c11988130852 0xb5442181bd103e 0x45206fc093007e 0xa1c42185c30466) (w 0xfc2ee860d00ee 0x20e117808281f7 0x33447989f30c59 0xc543f287811072)) (q (w 0x8a41b38199024e 0x21b400484090542 0x3ec03e8a0911c2 0xa1c0c7860d00ee) (w 0x177404980df0fee 0x187427b85110586 0x20c2f982d500de 0xfc42181bd103e))) (q (q (w 0x5ec07540778b86 0x177442189430352 0x24c01a808e8127 0x26cc3fb88050586) (w 0xb5416780771016 0xd601f8843009a 0xf7c4ac81010741 0x8cc3c088130baa)) (q (w 0xa5414d8083006a 0x210c03b82d5009a 0xd62e1803f0bba 0x282404b89c70541) (w 0x21b42e185bb11c2 0x26cc08c403f8b86 0x5bc3ce40778512 0x28401a403f807e))))) (q (q (q (q (w 0x2384436403f807e 0xfc3fb818f00ee 0x10e4409403f8b86 0x3416a87810466) (w 0xfe1618035007e 0x1de2db85c3080d 0x1ae3fb806b073d 0xd0c0538079018d)) (q (w 0x1ac021811111fa 0x30405882c30536 0x654268807f0176 0xd400680771412) (w 0x17cc0148a57007e 0x228407940798b62 0x6a4029849b00b2 0xb0c029c5b7053e))) (q (q (w 0x2c405d8a0900f2 0xd42e1800d00ee 0xfc2f9802914ae 0xd14015834880b3) (w 0xd4035804305d6 0x135c06080b1007e 0xa6c16a82c3032a 0x17cc0148a571412)) (q (w 0x1d12015c0590b62 0xc5c17a81cd0662 0xe1c0b287f70fca 0xa7c11e878101c6) (w 0xb4c037802b00a6 0x282403f84d10586 0xd42e180b10182 0xb542db85b1007e)))) (q (q (q (w 0x17cc0148a5700b2 0x4bc0c487f68057 0xba4520845b0606 0x242ac862f02a6) (w 0x25c1d583ad01ea 0x48c16182a1038a 0xd42e1817d05a6 0xb542db85b1007e)) (q (w 0x17cc0148a5700b2 0xe6422640438056 0xf14274820f0606 0x11452085a50bf2) (w 0x11652b82d50b86 0x14e3fb82d5073d 0x202c02289b305de 0xa402c802b0086))) (q (q (w 0xb0c01f80350be6 0x6c47089d88057 0xd42e1830302de 0x17cc0148a570056) (w 0x10e30588968037 0xf2c181880b0035 0x295c0158043006a 0x75200dc5f30052)) (q (w 0x16f41d783df0aa2 0xb0c0354045929e 0xf1c50889b31016 0x10c16a80450036) (w 0xa452b85c30056 0xa8202cc0350be6 0x1aa03bc1230376 0x1f403cc2c30182)))))) (q (q (q (q (q (w 0x28442d980771412 0xb54022801b078e 0x295c2e1802b0086 0x16401a85f30052) (w 0x1c54306807880b3 0xf1c50880590b7a 0xd42e1801b008a 0x295c16a802b0086)) (q (w 0x99a00dc5f30052 0x28c0b287e504ba 0x6a449f83cd0f02 0xfc01a806b053e) (w 0xb0c060860d0fee 0x24037885b00fe 0xa452b82d50186 0xeba022c5f30162))) (q (q (w 0x6c02180450dbe 0xac2e185bd0c12 0x6e2f9802914ae 0x290418183c50811) (w 0x18341618052808b 0x202c02282ef0b7a 0x295c01580430036 0x170c01a85f30052)) (q (w 0x238200dc01b0536 0x16cc4d9818f00fa 0x202c0608076808b 0x114161806b00a7) (w 0x170c16a801b07be 0x295c0158043006a 0xd200dc5f30052 0x18241b9405980d6)))) (q (q (q (w 0x290450885bd0cbe 0x16f2035c04307be 0x162037c60d008a 0x6c006803f00d6) (w 0xac021806f006a 0x170c2f9802914ae 0x25c03f88e08057 0xae161802a8087)) (q (w 0x170c0608053080d 0x6c01a800d0056 0x340ec401b85aa 0xa2c00480c3006a) (w 0x83a006c01b0512 0x10240ba82d30702 0xfc2e1800d0bf2 0x295c2dd80090186))) (q (q (w 0xa2414585f30052 0x25c527400d8036 0x340c0401b8186 0x102a006c2cf100a) (w 0x132015c6d100ee 0x2043f5400d801a 0xa1c05b40359366 0x48c16680090fd6)) (q (w 0x14e00387b6807f 0x2a3202cc1670295 0x2c40be406b85fa 0x6bc0ac406f8516) (w 0x15ac180813e80f3 0xa74204407d8342 0x51a03fc5c90086 0x9843a4408385fa))))) (q (q (q (q (w 0x24e19088b6811f 0x11204bc3df043d 0xa244b1404587c2 0x28e17c88dc8143) (w 0xd9c22d8a1509c5 0x664021807f080e 0x5e43ce40438266 0x2f4131805880ff)) (q (w 0x171c04e405980d6 0x1262e88048813b 0x1e7205bc1dd0f39 0x5cc3ce40b5816a) (w 0xddc19680788187 0x3361ef891c80f3 0x248a060c0c10f39 0x1e7206fc5c50452))) (q (q (w 0x5c43140e388ea 0x69200bc45b03ba 0x6c446c40d781ae 0x4c43ce40f389a2) (w 0xf8415c840681eb 0x101c0ec807681f7 0x16ec03b41018b92 0x8ac42340778b92)) (q (w 0x3be07783968223 0x1d2c3ae88d10be9 0x146c13186dc822b 0xbc13f41198b9a) (w 0x4c65048714825f 0x69a099c00d1089 0x1724030413f800e 0x116143804480c3)))) (q (q (q (w 0x21b206bc4cf01ad 0x17240cf41478b92 0x53e4eb815e8297 0x1e2050c5c70141) (w 0x183c07740798b8a 0x4c62e4813081df 0x2520a9c5c90315 0x172c0b440958b9a)) (q (w 0x57e290805282b3 0x962015c5c90055 0xbfc1b2416789ae 0x4e006801282d3) (w 0x2a20b7c00d0335 0x3416b40a98bae 0x5e62f3884682e7 0x211a0bdc609108d))) (q (q (w 0x7c442341818c16 0x14602888468313 0x211a0c5c33b108d 0xd144234195867a) (w 0x67e2c588468337 0x211a0d2c215108d 0x93442341a783a6 0x6ce2d58846835f)) (q (w 0x12820ddc633108d 0x187417641bf8c3a 0x73e30e8640838b 0x1e72083c1070f39) (w 0x2b43ce41d188fa 0x5de0bb879c815b 0x1e720b6c16d0f39 0x44c02b412b8256))))))))) (q (q (q (q (q (q (q (q (w 0x44e089830280af 0x7120c2c1070309 0x2dc202415182a2 0x38c46741c5816a) (w 0x75605a895883a7 0x25e04b815103c5 0x5462e389d703cd 0x6060c0817b075d)) (q (w 0x62e0ca818b00c9 0x65637984310eed 0x7662fe869304e1 0x76e0888179111d) (w 0xbf409ec13d0be9 0x77e083812a83bb 0x3044e380b70201 0x30405b895883c7))) (q (q (w 0x3643d741e78b92 0x3664648abf0846 0x20e2039c07305c9 0x7a63018053125a) (w 0x242dd85a90041 0xa24000881f0516 0x1f9407488448043 0xe0420440e98fee)) (q (w 0x2824145800903e3 0x207c2dd85a90512 0xa1c3fb81e90002 0x40c12988e483d3) (w 0xa1c2da85af019e 0x1c09c40cf8512 0x102400f8019010e 0xa4c15581af00ca)))) (q (q (q (w 0x2450485bb0b52 0xd44000881f0516 0xa24010802903d2 0x57443b80528033) (w 0xa5c387820e803f 0x1f9c27b82d302ea 0x640dd8315003e 0x33c2af81a5033e)) (q (w 0x16bc2d4827b0b72 0xa1450485bb0b6a 0xae41d780b701fa 0x207c114828b0012) (w 0xa40f483510002 0x6614382890042 0xa400fc09b1089 0x640f880be8043))) (q (q (w 0x16ec2d481e90042 0x24000881f1412 0x6609982890516 0x2400c81750119) (w 0x440f828b0512 0x19f406840198b76 0x8637386eb13e2 0x1ca043c17b0375)) (q (w 0x232039c1ff0336 0x172c2e681db0432 0x102401d83828137 0xe001818503a6) (w 0xcbc0e680cb0559 0x32e16a8844817f 0x33e06583ed0071 0x33c068c1e3103d))))) (q (q (q (q (w 0x1c7c3ae804e819f 0xbf40d082630292 0x3f601c80ca809f 0x33c0af804f00a5) (w 0x39c41c80cb100a 0x20140a180d0819f 0xc544f340d1819e 0x63436a87f705ca)) (q (w 0x2435985fb0c06 0x64400e822711a6 0x68407a82a1007a 0xbf441c856b04c6) (w 0x24dc01b401d8032 0xb9201ec56b04c6 0x1b540cd86b31146 0x5b40bb835d00ca))) (q (q (w 0x246c0ff801d02aa 0x98c0d0803d0fee 0x2dc17e88390ad6 0x1e0400c85c90182) (w 0x201406881bd103e 0x3c40fc401d819e 0x20c36a86a300d6 0x98c29081a1009e)) (q (w 0x20e4068801d100a 0xbe43f5401d80a6 0x407e8780807b 0x18da027c805103e) (w 0x10a067c5930242 0x4f2021c0bb0b92 0xce2068c46d0ad2 0x3c62e881570642)))) (q (q (q (w 0x1d4c041804301d1 0x3d653387430e32 0x10c3ea809101b9 0x1d4c0728a271492) (w 0x1d2c3a188690e32 0x148417f85f501a2 0x17cc15180f48087 0xbfc0658a850a42)) (q (w 0x13c402801d1072 0xd5412180928123 0x104110856508c2 0x1acc38c807d0dae) (w 0x9435186a506d2 0x144440980311002 0x57417f85f904aa 0x15ac13181a11262))) (q (q (w 0x15ac4988189108a 0x172409981a104c6 0x24441c804f0f02 0x7c01b801d100a) (w 0x14842f980e8803f 0xc604d8826804b 0x158c3a98a27116d 0x97c43087430636)) (q (w 0x180c17f85f501a2 0xc62e78030806f 0x102c0cc836709c5 0x282402a84bf0452) (w 0x2408685bd075e 0x11407f8135029a 0x1fdc0ff89b3031e 0x9a418a8719006e)))))) (q (q (q (q (q (w 0x1b7412f874304c2 0x148417f85c90bea 0x3840ae81450032 0x5740a281730062) (w 0x7441c801f0f02 0x14c402804f0122 0x304009401d800e 0x6407385c9138e)) (q (w 0x2114167801c8027 0x1c40d283ae8033 0xb7c2be82290572 0xabc00e401f8366) (w 0xde087808c8063 0xdc020c1110189 0xde00e818b034e 0x15f402880710fc9))) (q (q (w 0x1f9400f8038809f 0x1040d9804f02e2 0xaf400e81a7006e 0x14c0188019003a) (w 0x762f9813e8033 0x7fc143891b05c9 0x139400a830a803f 0x1acc38c822700ba)) (q (w 0x29c42cb835b0daa 0x98c51f8615030e 0xc617e856b0342 0x88418a81fb003d) (w 0x1d74434869513ce 0xfb416a87e70062 0x15ac0b482fd0342 0x24dc3f2401f84c6)))) (q (q (q (w 0x98c2b5801f0fee 0x63c004401f8266 0x19da018c9b30296 0xec4052804b0cc6) (w 0x224408d81270022 0xc5409a80f9021a 0x21a43488067094e 0x58417f811500ca)) (q (w 0x22400180ab08ce 0x26cc0a580730062 0xfb400c818f008a 0x20e429080bb0b92) (w 0x17d2008c28703fe 0xbf40418743019e 0x20e2018c5210ad6 0x2ec0804025804a))) (q (q (w 0x92020c9c7006f 0x20e400f80310022 0x13405d85c90032 0x1e041608781100a) (w 0x541b8401180a6 0x6ac113805d0dc6 0x1b5423286b30e32 0xc1401185971162)) (q (w 0x98c0d0856b05fa 0x441c8133125a 0x6421d801902ca 0x1c3db8011100a) (w 0x2003c2cd0003 0x10ec3c04001856a 0x400c80070023 0x1e1a888c28003))))) (q (q (q (q (w 0x3040e8837f0055 0x6606c87aa802b 0x7e00080290359 0xd5a011c52114cd) (w 0x96000883905fa 0x4400f801d0326 0x3143c04029803e 0xb34018c1e70057)) (q (w 0x7c00e8025100a 0xd5a012c029009a 0x441c80250602 0xcfa00ec01f003a) (w 0xbfc01e40258afa 0x168c04f402983c6 0x11600e81e2807b 0x1e02025c2f90151))) (q (q (w 0x8a401e404f811a 0xd7c19b805700c6 0x35405380c7010a 0xd4450480db000a) (w 0xb6405880810036 0x1ae4109403d850e 0x36c3fb82890096 0x1d2c00e87e51412)) (q (w 0x413887410d76 0xf405888390a42 0xf6029801d057a 0x49c07783150049) (w 0x1fdc00085cb003a 0x235c0cc816e804b 0x2405180250516 0x8a401d856106ce)))) (q (q (q (w 0x3ec1bc840908b6 0xf403b81230202 0x1d0c45487190ea6 0x6c15e82710e82) (w 0x11402785c90102 0x7400088390a42 0x2200dc05303ca 0x6c00f402584de)) (q (w 0xbbc01b401b859a 0x1bbc0924037803a 0x1f5c01a81830652 0x1d0445486bb003a) (w 0x1d0c3a982ef1492 0x42e58839157e 0xf600d88048077 0x289c4e489cd064d))) (q (q (w 0xbfc1a08a4901a2 0x1d0c3a98521007a 0x20e455f874b10d2 0x14c00087810b96) (w 0x39407888b68097 0x289c01d8043139a 0x1d0c2b188690ea6 0x2afc0ac80d10e96)) (q (w 0x7405d81010582 0xdc41c85210b96 0x217400b40378002 0xf400bc5cb0bea) (w 0x148400d804b006e 0x11400080531072 0x134000801b0386 0xde01c801e8037))))))) (q (q (q (q (q (q (w 0x108c00d403b87da 0x38c04b873e807b 0xec3bc801b0002 0x17240608123028e) (w 0xb343bc877b07be 0x744e2803b007a 0x3c0104043803e 0x65c0fa80890716)) (q (w 0x265c0cc8009012a 0x1a5c0c780990246 0x2bc2e486bb0e42 0x2c3a0874b0ee6) (w 0x271401d8023039a 0x20e428985d3003a 0x10c01b801f0846 0x416687710036))) (q (q (w 0x1e3c082c5000e 0x6a007c0e3075d 0x7c00380218876 0x207c00e8012800f) (w 0x1c40280138076 0xa044d6819c803f 0x1bc409d81c9048a 0xcfc302823f0dde)) (q (w 0x22a435d87430646 0x17d43a586970e82 0x42e5801b0a42 0x8e41c85690ac6) (w 0xa1c0c780030049 0x1f542e489c700ee 0x7c3c080b50046 0x47c01d881f003a)))) (q (q (q (w 0x20e42e585210bea 0x1c02988050002 0x4e00380128007 0x116c00980410f01) (w 0x2014001801f83b2 0x207c00e80530a42 0x400388390076 0x264c09786a88007)) (q (w 0x20e4191899714d6 0x445483250036 0x61401240238e42 0xbd43ea8287031e) (w 0x7440718863075e 0x8c4e3804108b6 0x1a5c3a980130f02 0x2afc3a0874b0e86))) (q (q (w 0x158c2b48053100a 0x172c01d881f003a 0xc28980070002 0x7c40240139072) (w 0x20e400185130026 0xec003881f003a 0x840b540038002 0x4400d40038006)) (q (w 0x1c00181c28027 0xb3400940038002 0xa1c396803e800f 0xcd422887eb006a) (w 0xc00d801d0226 0x10241e280010b96 0x18405d85c907be 0x108c3fe88c10a42))))) (q (q (q (q (w 0x4c00d8839000e 0x6a003c03b103e 0x4e00080030252 0xf1408988c903dd) (w 0xe3405d80610812 0x10ec3c08757114e 0x1f741ef84370fb2 0xbfc52a803d0026)) (q (w 0x7f4001801b1072 0x2afc00c40138002 0x1d5c4538013058e 0xbfc3c08a55086e) (w 0x20e400181fd0876 0x1c00d80010b96 0x136c000c01d0266 0xa8447385bc8007))) (q (q (w 0x3a003c28703fe 0x2406b8a77002a 0x3040be806f013a 0x1714003400f8002) (w 0x41404640078002 0x3cc11d40138002 0x4c422401583c2 0xdf40d280ec8027)) (q (w 0x6dc09684f303ae 0x6244eb85c503d6 0x3a440240198002 0x60402d401b92a6) (w 0x13cc111838f06fa 0x17140f581b70032 0x200cc00113ae 0x41c44e4015802a)))) (q (q (q (w 0x1dca00ec0010132 0x4ac07c801d0632 0x30405b807f013a 0x42fe83ed061e) (w 0x7e00982ae803b 0x7ac0dc88a50031 0x3a00cc00113ae 0x10dc3fc4021938e)) (q (w 0x8e0e180210252 0x70c3d480270f4d 0x17d408e8804804b 0xa4012802792a6) (w 0xb416887e50046 0x4c3c080bb02fe 0x400f81c30b96 0x1ebc00a8ac08047))) (q (q (w 0x254a012c1c30846 0x42441385f5002a 0x20142e5832305fa 0x70c1688423004a) (w 0x10dc03487d8802b 0x40e180bb002a 0xefc02f81be802b 0x71403082bb05be)) (q (w 0x171407d80b70186 0x14a012c0010176 0x4140e185cb004e 0x943f280010602) (w 0x8c00a8105039e 0x4009801f0f02 0xb400d8052802b 0x1e0405d813302fe)))))) (q (q (q (q (q (w 0x6e0008013003e 0x8e00080bb00d1 0x2a3c236856d0279 0xbf407480071236) (w 0x1d0c4348753017a 0x254c4028a670e96 0x6244eb85d100a6 0x8c05d87e50002)) (q (w 0x1e0400a801b108a 0x2003c013003e 0x14dc00040138b8a 0x6e1bb8000802b) (w 0x200fc5c70001 0xdf400040238702 0x9e0598000804b 0x2016c1b10001))) (q (q (w 0x13cc00040358382 0xee0858000806f 0x201ec17f0001 0x227c000403f92d6) (w 0x10e0a980008083 0x2022c7f50001 0xaa4000404b8172 0x1560f9800080a3)) (q (w 0x202bc2250001 0x88c000405b8b2a 0x17e0f0800080bb 0xcca030c9d70001) (w 0xcb400040038006 0x196164800080c7 0x2033c1630001 0x34c0004069829e)))) (q (q (q (w 0x1ce1b0800080df 0x203bc1050001 0x1e4000407d8142 0x20e066800080f3) (w 0x2042c09d0001 0x37c000408981e6 0x24e0a880008123 0xda000c9b90001)) (q (w 0x8e0098023006a 0x24c098855501d9 0x224034807311c2 0x4c032805d00be) (w 0x13e02781c2806b 0xfc1d780270075 0x1e0401a808c804f 0x1e00382c1108a))) (q (q (w 0xf7c0e3807d0011 0x15440c081d7071e 0x14402b802501da 0x1dc03080230026) (w 0xb3c00685f30386 0x602012c1ed00aa 0x241c781c70dbe 0x9401682491412)) (q (w 0xb3c0e1801900ee 0x8c00685f30026 0xb0c0f6805500c2 0x15840ac4007800e) (w 0x4c01b803b0a22 0x23414887768033 0x1e003804c8047 0x10a012c0ad03bd))))) (q (q (q (q (w 0x6f440f80c1061e 0x2dc060805a805b 0xb340088844806b 0x62c0434037859e) (w 0x4440bc810f075e 0xf7c0488063034e 0x1e418080188077 0x6c4228a090082)) (q (w 0x5d405880010162 0xb41ef80830076 0xac4224001806e 0xb3c166804d0002) (w 0x2340ca87788003 0x99401781f68033 0xae00381cd065e 0x6a43a381db0031))) (q (q (w 0x3c01c4019800e 0x360068845061e 0x30401280850369 0x3e143801f016e) (w 0x18b4535828d0281 0x11c3f6401f8056 0x2c01c801d001e 0x1fc3f281cd001a)) (q (w 0xdc2fe8001061e 0x1a5c3a086c50a36 0x29143a187530e96 0x2822006c00700a6) (w 0x1340d18005008a 0x17cc0008351007a 0x7943fb80070102 0x1600380530016)))) (q (q (q (w 0x1c2413280bf0ca5 0x7342e9877704da 0x1bc434c801f000e 0x218c51383b908de) (w 0x15fc0028301022e 0xdc2fe80710b02 0x1d0435d80010a36 0x1d0c3a9874b0d2e)) (q (w 0x1c0068053148a 0x1616682b50fca 0x6400085f30045 0xad416680050002) (w 0x160278001857a 0x40e180210071 0x3600088048017 0x4640b280350009))) (q (q (w 0x3403d805305fa 0x1c3c0800b0386 0x29c44940058002 0xc743fb818f007a) (w 0x3dc12f825d0ac2 0x17f417f851b0dba 0x40e185d300a6 0x3403d815d000e)) (q (w 0x14a005c0050f02 0xbec003800f8232 0x14005800d02ba 0x1600081c30f02) (w 0x1bc50485a5004d 0x1cc00d806300f2 0x180c15889288017 0xc200dc0070b2e)))))))) (q (q (q (q (w 0x2c00c401d8022 0x3a005c0050022 0x7400582fb02ba 0x2e3c08007001a) (w 0x2114005836d0019 0x540448a088017 0x2c409800f80ce 0x341b687810872)) (q (w 0x6a40ed80ea8023 0x44002800b001e 0x16006836d000e 0x11940ee400b81ce) (w 0x3e00385cd0ada 0xb041c481d50fb9 0x13fc30b803308b6 0x72c125801b135a))) (q (q (w 0x4c45b8a1d011e 0x196c0058007000a 0x1d04390807500b2 0x28fc510800f13ce) (w 0x1ac0ad82fd1452 0x1d4c010826310d2 0x17d43a586970e86 0x2e003851b0b9a)) (q (w 0xb0401e80490fa9 0x185c54a8a210bfe 0xbfc19a88631216 0x1d4c005846702c2) (w 0x1d2c3a186bb10d2 0x146c00685f50e82 0x1c2e680bb00a6 0x12005c845000a)))) (q (q (q (w 0x2e005800f85aa 0x5644318a270005 0x22a428d8029067e 0x2c0f187430ea6) (w 0x14c52287410b9a 0x1400080bb007a 0xb0401e8aad000e 0x6002800d0176)) (q (w 0x1043ea856102cd 0xc8c0ac803f0582 0x223402588510012 0x5c50982fd0116) (w 0x2c00980bb01f6 0xbc4131851b03ca 0x1c522874b10d2 0x14c0068001000a))) (q (q (w 0x146c00780e88003 0xf41608053001a 0xe00280070176 0x2f40fb806d0191) (w 0x4dc34b8071039a 0x17d43a588691426 0x1c131851b0b9a 0x4643a98a3f150a)) (q (w 0x17342fa82fd0e86 0x1c00280530a36 0x600680010006 0x134000800f1089) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h56 h58 h64 h90 h92 h120 h126
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u62 := (R (R (R Z4163 u56 56) u120 120) u126 126)
  have good : Claims4 f s2478386 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4073,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z1051,Z2161,(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u71 Z368 71),(R u57 Z1251 57),(R Z2379 u126 126),Z3434⟩,⟨(R Z625 u5 5),(R u62 Z1520 62),Z2620,Z3710⟩,⟨Z809,Z1758,Z2824,(R (R Z3956 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4140,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1098,(R u44 Z2227 44),(R Z3232 u64 64)⟩,⟨Z453,(R u90 Z1339 90),(R Z2434 u103 103),Z3508⟩,⟨Z680,Z1559,Z2662,Z3784⟩,⟨Z877,(R Z1868 u108 108),(R (R u57 Z2929 57) u58 58),Z3979⟩⟩,⟨⟨⟨Z261,Z4159,Z261,Z261⟩,(R u7 Z1141 7),(R u37 Z2278 37),(R (R Z3312 u120 120) u126 126)⟩,⟨(R u90 Z485 90),(R u92 (R u90 Z1423 90) 92),(R u57 Z2490 57),Z3577⟩,⟨(R u7 Z723 7),Z1591,(R Z2698 u120 120),Z3858⟩,⟨(R u90 Z910 90),(R u101 Z1933 101),(R u121 Z2975 121),Z4002⟩⟩,⟨⟨(R u71 Z321 71),Z1187,(R u62 Z2339 62),Z3373⟩,⟨(R Z541 u67 67),Z1490,(R Z2563 u58 58),Z3632⟩,⟨Z774,(R u92 Z1649 92),Z2753,Z3881⟩,⟨(R Z966 u67 67),(R u121 Z2096 121),(R u121 Z3028 121),Z4044⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4078,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z1067,(R Z2167 u108 108),(R u121 Z3142 121)⟩,⟨Z387,(R u121 (R u90 Z1270 90) 121),Z2388,Z3449⟩,⟨Z635,(R u90 Z1532 90),Z2641,Z3746⟩,⟨Z833,Z1773,Z2843,Z3961⟩⟩,⟨⟨⟨Z153,Z4144,Z153,Z153⟩,Z1109,(R u44 Z2232 44),(R Z3236 u64 64)⟩,⟨(R u90 Z469 90),Z1358,(R u44 Z2448 44),Z3515⟩,⟨Z699,Z1564,(R Z2673 u56 56),Z3794⟩,⟨(R u90 Z892 90),(R u101 Z1891 101),(R u121 Z2934 121),Z3984⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4166,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u7 Z1148 7),Z2299,Z3319⟩,⟨Z496,(R u92 Z1429 92),(R u57 Z2503 57),Z3593⟩,⟨(R u71 Z742 71),Z1597,(R u37 Z2710 37),Z3862⟩,⟨Z922,(R u101 Z1938 101),(R u121 (R u90 Z2982 90) 121),Z4010⟩⟩,⟨⟨(R u7 Z335 7),Z1199,(R u62 Z2346 62),Z3385⟩,⟨(R u44 Z550 44),Z1497,Z2570,Z3645⟩,⟨Z780,Z1724,(R u62 Z2770 62),Z3886⟩,⟨Z977,(R u121 Z2109 121),(R u121 Z3038 121),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4109,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1076,(R u44 Z2177 44),(R u121 Z3150 121)⟩,⟨(R u65 Z418 65),(R u121 Z1279 121),(R Z2404 u39 39),Z3458⟩,⟨(R Z647 u69 69),Z1540,Z2647,Z3757⟩,⟨(R u65 Z849 65),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z2919 57),Z3968⟩⟩,⟨⟨⟨Z161,(R (R Z4149 u56 56) u120 120),Z161,Z161⟩,Z1124,(R u44 Z2237 44),Z3259⟩,⟨(R u90 Z476 90),(R Z1364 u28 28),Z2465,Z3527⟩,⟨Z704,Z1572,Z2681,Z3820⟩,⟨(R u90 Z899 90),Z1905,(R u121 Z2939 121),Z3992⟩⟩,⟨⟨Z288,(R u71 Z1167 71),(R u101 Z2311 101),Z3327⟩,⟨(R Z515 u3 3),(R u92 (R u90 Z1434 90) 92),(R u121 Z2523 121),Z3613⟩,⟨(R u71 Z749 71),Z1606,(R u101 Z2729 101),Z3873⟩,⟨(R Z940 u3 3),(R (R Z2032 u39 39) u56 56),(R u57 Z3003 57),Z4014⟩⟩,⟨⟨(R u7 Z341 7),Z1220,Z2356,Z3395⟩,⟨(R u44 Z564 44),Z1502,Z2590,Z3665⟩,⟨Z794,(R Z1734 u33 33),Z2786,Z3943⟩,⟨(R Z991 u28 28),(R u44 Z2119 44),Z3050,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4133,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1088,(R Z2219 u108 108),(R u62 (R Z3183 u58 58) 62)⟩,⟨Z436,(R u92 (R u90 Z1325 90) 92),Z2418,Z3486⟩,⟨Z675,Z1555,Z2655,Z3776⟩,⟨Z864,Z1847,(R u57 Z2924 57),Z3974⟩⟩,⟨⟨⟨Z185,(R (R Z4154 u56 56) u120 120),Z185,Z185⟩,(R u7 Z1132 7),(R u44 Z2241 44),Z3263⟩,⟨Z481,(R u92 Z1373 92),Z2485,Z3550⟩,⟨(R u7 Z714 7),Z1583,Z2688,Z3830⟩,⟨Z906,(R u37 Z1913 37),(R u121 Z2943 121),Z3996⟩⟩,⟨⟨(R Z296 u69 69),(R u71 Z1174 71),Z2325,Z3351⟩,⟨Z529,Z1447,(R Z2537 u97 97),Z3617⟩,⟨Z764,(R (R Z1629 u28 28) u64 64),(R u101 Z2738 101),Z3877⟩,⟨Z952,(R (R Z2060 u103 103) u120 120),(R u57 Z3014 57),Z4038⟩⟩,⟨⟨(R u71 Z363 71),(R Z1234 u120 120),Z2368,Z3424⟩,⟨Z599,(R u62 Z1510 62),Z2594,Z3677⟩,⟨Z800,Z1753,(R (R Z2803 u120 120) u126 126),Z3951⟩,⟨(R Z996 u28 28),(R u44 Z2130 44),(R Z3099 u108 108),Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4074,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1054,(R Z2164 u108 108),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u71 Z369 71),(R u57 Z1254 57),(R Z2380 u126 126),Z3439⟩,⟨Z626,(R u90 Z1527 90),Z2623,Z3715⟩,⟨Z811,(R Z1761 u97 97),(R (R Z2829 u39 39) u56 56),Z3957⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4141,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1100,(R u44 Z2229 44),(R Z3233 u64 64)⟩,⟨Z455,Z1341,Z2435,Z3509⟩,⟨Z685,Z1560,Z2663,Z3787⟩,⟨Z880,(R Z1870 u108 108),(R u121 Z2931 121),Z3980⟩⟩,⟨⟨⟨Z264,Z4161,Z264,Z264⟩,(R u7 Z1143 7),(R u37 Z2285 37),(R (R Z3314 u120 120) u126 126)⟩,⟨(R u90 Z486 90),(R u92 (R u90 Z1424 90) 92),(R u57 Z2493 57),Z3579⟩,⟨(R u71 Z733 71),Z1592,Z2700,Z3859⟩,⟨Z913,(R u101 Z1934 101),(R u121 (R u90 Z2976 90) 121),Z4005⟩⟩,⟨⟨(R u71 Z330 71),Z1193,(R u62 Z2341 62),Z3376⟩,⟨(R Z544 u67 67),Z1494,(R Z2565 u58 58),Z3635⟩,⟨Z775,(R u92 Z1650 92),(R u62 Z2758 62),Z3882⟩,⟨(R Z968 u67 67),(R u121 Z2100 121),(R u121 Z3029 121),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4105,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1070 u69 69),Z2168,(R u121 Z3143 121)⟩,⟨(R u1 Z398 1),(R u121 (R u90 Z1271 90) 121),Z2392,Z3451⟩,⟨Z637,Z1534,Z2642,Z3752⟩,⟨(R u65 Z840 65),(R (R (R Z1787 u3 3) u33 33) u39 39),Z2847,Z3963⟩⟩,⟨⟨⟨Z155,Z4146,Z155,Z155⟩,Z1112,(R u44 Z2233 44),Z3246⟩,⟨Z470,Z1360,(R Z2459 u64 64),Z3519⟩,⟨Z701,Z1565,Z2675,Z3800⟩,⟨Z894,(R u101 Z1892 101),(R u121 Z2935 121),Z3987⟩⟩,⟨⟨(R Z270 u5 5),(R u7 Z1149 7),(R u101 Z2304 101),Z3321⟩,⟨Z499,(R u92 (R u90 Z1431 90) 92),(R u57 Z2506 57),Z3596⟩,⟨(R u71 Z745 71),Z1598,(R u37 Z2712 37),Z3864⟩,⟨Z924,(R u101 Z1939 101),(R u57 Z3000 57),Z4011⟩⟩,⟨⟨(R u7 Z337 7),(R Z1205 u56 56),(R u62 Z2348 62),Z3386⟩,⟨Z551,Z1498,Z2586,Z3651⟩,⟨Z785,Z1729,(R u62 Z2771 62),Z3939⟩,⟨Z982,(R Z2112 u97 97),(R u121 Z3039 121),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z4110 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1079,Z2188,(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨(R u65 Z422 65),(R u121 Z1280 121),(R Z2407 u39 39),Z3469⟩,⟨Z652,(R u90 Z1543 90),Z2649,Z3760⟩,⟨(R u65 Z851 65),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z2920 57),Z3971⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4150,(R Z163 u3 3),(R Z163 u3 3)⟩,Z1126,(R u44 Z2238 44),Z3260⟩,⟨(R u90 Z478 90),(R Z1365 u28 28),(R Z2482 u108 108),Z3528⟩,⟨(R u7 Z707 7),Z1579,Z2682,Z3823⟩,⟨(R u90 Z901 90),(R u37 Z1910 37),(R u121 Z2940 121),Z3993⟩⟩,⟨⟨Z290,(R u71 Z1169 71),(R u101 Z2313 101),Z3328⟩,⟨Z520,(R u92 (R u90 Z1435 90) 92),(R u121 Z2525 121),Z3614⟩,⟨(R u71 Z751 71),Z1614,(R u101 Z2732 101),Z3874⟩,⟨Z944,(R (R Z2036 u39 39) u56 56),(R u57 Z3010 57),Z4016⟩⟩,⟨⟨(R u7 Z342 7),Z1222,Z2359,Z3397⟩,⟨(R Z567 u28 28),Z1503,Z2591,Z3666⟩,⟨Z797,(R Z1735 u33 33),Z2798,Z3944⟩,⟨(R Z992 u28 28),(R u44 Z2121 44),Z3052,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4134,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1089,(R Z2220 u108 108),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨Z440,(R u92 (R u90 Z1326 90) 92),Z2420,Z3500⟩,⟨Z676,Z1556,Z2656,Z3778⟩,⟨Z865,Z1850,(R u57 Z2925 57),Z3975⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4155,(R Z188 u67 67),(R Z188 u67 67)⟩,(R u7 Z1135 7),(R u44 Z2242 44),Z3296⟩,⟨(R u90 Z482 90),Z1393,(R Z2486 u108 108),Z3572⟩,⟨(R u7 Z716 7),Z1588,Z2689,Z3833⟩,⟨(R u90 Z907 90),(R u37 Z1915 37),(R u121 Z2944 121),Z3998⟩⟩,⟨⟨(R u7 Z304 7),(R u71 Z1175 71),Z2329,Z3353⟩,⟨Z531,Z1469,Z2541,Z3618⟩,⟨Z768,(R (R Z1631 u28 28) u64 64),(R u101 Z2742 101),Z3878⟩,⟨Z958,(R u57 Z2070 57),(R u57 Z3015 57),Z4041⟩⟩,⟨⟨(R u71 Z365 71),Z1235,Z2370,Z3427⟩,⟨Z602,Z1514,Z2616,Z3690⟩,⟨Z802,Z1754,(R (R Z2805 u120 120) u126 126),Z3952⟩,⟨Z1023,(R u44 Z2132 44),Z3105,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4075 u56 56) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1058,(R Z2165 u108 108),(R u57 Z3117 57)⟩,⟨(R u71 Z370 71),(R u121 (R u90 Z1265 90) 121),Z2382,Z3443⟩,⟨Z628,Z1528,Z2626,Z3726⟩,⟨(R u1 Z823 1),(R Z1763 u97 97),(R (R Z2830 u39 39) u56 56),Z3959⟩⟩,⟨⟨⟨Z87,Z4142,Z87,Z87⟩,Z1101,(R u44 Z2230 44),(R Z3234 u64 64)⟩,⟨(R Z464 u26 26),Z1353,(R u44 Z2436 44),Z3510⟩,⟨Z687,Z1562,Z2667,Z3789⟩,⟨Z883,(R u37 Z1876 37),(R u121 Z2932 121),Z3982⟩⟩,⟨⟨⟨Z266,(R (R Z4162 u56 56) u120 120),Z266,Z266⟩,(R u7 Z1145 7),(R u37 Z2291 37),(R (R Z3316 u120 120) u126 126)⟩,⟨Z488,(R u92 Z1426 92),(R u57 Z2497 57),Z3589⟩,⟨(R u71 Z736 71),Z1594,(R u37 Z2703 37),Z3860⟩,⟨Z917,(R u101 Z1936 101),(R u121 Z2980 121),Z4008⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1194,(R u62 Z2343 62),Z3382⟩,⟨(R Z545 u67 67),Z1495,(R Z2566 u58 58),Z3641⟩,⟨Z777,Z1656,Z2760,Z3883⟩,⟨Z970,(R u121 Z2102 121),(R u121 Z3036 121),(R (R Z4046 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4106,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1072 u69 69),(R Z2169 u108 108),(R u121 Z3144 121)⟩,⟨Z410,(R u121 Z1274 121),Z2394,Z3452⟩,⟨Z644,(R u90 Z1537 90),Z2644,Z3754⟩,⟨(R u65 Z843 65),Z1799,Z2850,Z3964⟩⟩,⟨⟨⟨Z158,Z4147,Z158,Z158⟩,Z1121,(R u44 Z2235 44),Z3247⟩,⟨(R u90 Z472 90),(R Z1362 u28 28),Z2463,Z3524⟩,⟨Z702,Z1566,Z2676,Z3806⟩,⟨(R u90 Z895 90),(R u101 Z1901 101),(R u121 Z2937 121),Z3990⟩⟩,⟨⟨Z284,(R u71 Z1161 71),(R u101 Z2307 101),Z3322⟩,⟨Z503,(R u92 (R u90 Z1432 90) 92),(R u121 Z2516 121),Z3608⟩,⟨(R u71 Z746 71),Z1600,(R u37 Z2716 37),Z3866⟩,⟨Z926,(R u101 Z1940 101),(R u57 Z3001 57),Z4012⟩⟩,⟨⟨(R u7 Z339 7),Z1209,(R u62 Z2349 62),Z3388⟩,⟨(R u44 Z553 44),Z1499,Z2588,Z3661⟩,⟨Z788,Z1730,(R u62 Z2773 62),Z3940⟩,⟨Z983,Z2117,(R u121 Z3040 121),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4111,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1080,(R Z2217 u108 108),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨(R u65 Z424 65),(R u92 (R u90 Z1315 90) 92),Z2411,Z3477⟩,⟨Z656,Z1553,Z2650,Z3763⟩,⟨(R u65 Z856 65),Z1818,(R u57 Z2922 57),Z3972⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4152,(R Z164 u3 3),(R Z164 u3 3)⟩,Z1127,(R u44 Z2239 44),Z3261⟩,⟨Z479,(R Z1366 u28 28),(R Z2483 u108 108),Z3531⟩,⟨(R u7 Z710 7),Z1581,Z2683,Z3824⟩,⟨(R u90 Z904 90),(R u37 Z1911 37),(R u121 Z2941 121),Z3994⟩⟩,⟨⟨Z293,(R u71 Z1171 71),(R u101 Z2317 101),Z3335⟩,⟨Z523,(R u92 (R u90 Z1436 90) 92),(R u121 Z2529 121),Z3615⟩,⟨Z758,(R Z1627 u28 28),(R u101 Z2734 101),Z3875⟩,⟨Z945,Z2048,(R u57 Z3011 57),Z4034⟩⟩,⟨⟨Z360,(R Z1230 u120 120),Z2362,Z3401⟩,⟨Z573,(R u62 Z1504 62),Z2592,Z3668⟩,⟨Z798,Z1749,(R (R Z2800 u120 120) u126 126),Z3945⟩,⟨(R Z994 u28 28),Z2124,(R (R (R Z3074 u28 28) u58 58) u64 64),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4135,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1092,(R Z2221 u108 108),Z3211⟩,⟨Z444,(R u92 (R u90 Z1328 90) 92),(R Z2430 u103 103),Z3501⟩,⟨Z678,Z1557,Z2657,Z3780⟩,⟨Z868,(R Z1865 u108 108),(R u57 Z2926 57),(R (R Z3976 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,Z4157,Z247,Z247⟩,(R u7 Z1137 7),(R u44 Z2243 44),Z3297⟩,⟨(R u90 Z483 90),(R u92 (R u90 Z1421 90) 92),(R Z2487 u108 108),Z3574⟩,⟨(R u7 Z719 7),Z1589,Z2693,Z3837⟩,⟨(R u90 Z908 90),Z1931,(R u121 Z2945 121),Z4000⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1182,(R u62 Z2332 62),Z3359⟩,⟨Z535,Z1470,Z2560,Z3619⟩,⟨Z770,(R (R Z1632 u28 28) u64 64),(R u101 Z2745 101),Z3879⟩,⟨Z961,(R u57 Z2074 57),(R u121 Z3026 121),Z4042⟩⟩,⟨⟨(R u71 Z366 71),(R u57 Z1248 57),Z2373,Z3430⟩,⟨(R Z620 u5 5),(R u62 Z1515 62),Z2618,Z3696⟩,⟨Z804,Z1755,Z2806,Z3953⟩,⟨(R Z1046 u5 5),(R Z2142 u58 58),(R u62 (R u57 Z3106 57) 62),Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4076,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1060,(R Z2166 u108 108),(R u57 Z3118 57)⟩,⟨Z386,(R u121 (R u90 Z1268 90) 121),Z2385,Z3446⟩,⟨Z631,(R u90 Z1531 90),Z2632,Z3739⟩,⟨(R u1 Z827 1),Z1765,(R (R Z2831 u39 39) u56 56),Z3960⟩⟩,⟨⟨⟨Z152,(R (R Z4143 u56 56) u120 120),Z152,Z152⟩,Z1102,(R u44 Z2231 44),(R Z3235 u64 64)⟩,⟨Z467,Z1355,(R u44 Z2442 44),Z3512⟩,⟨Z688,Z1563,(R Z2668 u56 56),Z3792⟩,⟨Z891,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z2933 121),Z3983⟩⟩,⟨⟨⟨Z267,(R (R Z4164 u56 56) u120 120),Z267,Z267⟩,(R u7 Z1146 7),(R u37 Z2294 37),Z3318⟩,⟨Z493,(R u92 Z1428 92),(R u57 Z2499 57),Z3591⟩,⟨(R u71 Z739 71),Z1595,(R u37 Z2706 37),Z3861⟩,⟨Z919,(R u101 Z1937 101),(R u121 (R u90 Z2981 90) 121),Z4009⟩⟩,⟨⟨Z334,Z1196,(R u62 Z2345 62),Z3384⟩,⟨Z546,Z1496,(R Z2567 u58 58),Z3644⟩,⟨Z778,Z1712,(R u62 Z2762 62),Z3884⟩,⟨Z976,(R u121 Z2106 121),(R u121 Z3037 121),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4107,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1073 u69 69),Z2170,(R u121 Z3149 121)⟩,⟨(R u65 Z415 65),(R u121 Z1277 121),Z2401,Z3454⟩,⟨(R Z646 u69 69),(R u90 Z1538 90),Z2646,Z3756⟩,⟨(R u65 Z847 65),(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R Z2855 u103 103) u120 120),Z3965⟩⟩,⟨⟨⟨Z160,Z4148,Z160,Z160⟩,Z1123,(R u44 Z2236 44),Z3258⟩,⟨Z473,(R Z1363 u28 28),Z2464,Z3525⟩,⟨Z703,Z1571,Z2677,Z3816⟩,⟨Z897,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z2938 121),Z3991⟩⟩,⟨⟨Z287,(R u71 Z1163 71),(R u101 Z2310 101),Z3324⟩,⟨Z509,(R u92 (R u90 Z1433 90) 92),(R u121 Z2519 121),Z3610⟩,⟨(R u71 Z748 71),Z1604,Z2722,Z3868⟩,⟨Z932,(R u101 Z1941 101),(R u57 Z3002 57),(R (R Z4013 u56 56) u120 120)⟩⟩,⟨⟨(R u7 Z340 7),Z1210,Z2351,Z3390⟩,⟨(R u44 Z555 44),Z1500,Z2589,Z3663⟩,⟨Z791,Z1732,(R Z2776 u56 56),Z3941⟩,⟨Z989,(R u44 Z2118 44),(R u121 Z3041 121),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4113,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1087,(R Z2218 u108 108),(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩,⟨(R u65 Z431 65),(R u92 (R u90 Z1316 90) 92),Z2414,Z3479⟩,⟨Z661,Z1554,Z2651,Z3775⟩,⟨Z859,Z1822,(R u57 Z2923 57),Z3973⟩⟩,⟨⟨⟨Z179,Z4153,Z179,Z179⟩,Z1128,(R u44 Z2240 44),Z3262⟩,⟨(R u90 Z480 90),(R u92 Z1372 92),(R Z2484 u108 108),Z3534⟩,⟨(R u7 Z713 7),Z1582,Z2687,Z3825⟩,⟨(R u90 Z905 90),(R u37 Z1912 37),(R u121 Z2942 121),(R (R Z3995 u56 56) u120 120)⟩⟩,⟨⟨(R Z295 u69 69),(R u71 Z1172 71),(R u101 Z2320 101),Z3339⟩,⟨Z526,(R u92 Z1445 92),(R u121 Z2532 121),Z3616⟩,⟨Z761,(R (R Z1628 u28 28) u64 64),(R u101 Z2736 101),Z3876⟩,⟨Z947,Z2055,(R u57 Z3012 57),Z4035⟩⟩,⟨⟨(R u71 Z362 71),(R Z1233 u120 120),Z2366,Z3417⟩,⟨(R Z594 u108 108),(R u62 Z1509 62),Z2593,Z3670⟩,⟨Z799,Z1752,(R (R Z2801 u120 120) u126 126),Z3948⟩,⟨(R Z995 u28 28),Z2126,(R u92 Z3085 92),(R (R Z4061 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R (R Z4136 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1097,(R u44 Z2226 44),Z3225⟩,⟨Z451,(R u92 (R u90 Z1329 90) 92),(R Z2432 u103 103),Z3506⟩,⟨Z679,Z1558,Z2661,Z3783⟩,⟨Z876,(R Z1866 u108 108),(R u57 Z2927 57),Z3977⟩⟩,⟨⟨⟨Z259,(R (R Z4158 u56 56) u120 120),Z259,Z259⟩,(R u7 Z1139 7),(R u44 Z2244 44),Z3300⟩,⟨Z484,(R u92 (R u90 Z1422 90) 92),Z2488,Z3575⟩,⟨(R u7 Z722 7),Z1590,(R Z2696 u120 120),Z3854⟩,⟨Z909,(R u101 Z1932 101),(R u121 Z2974 121),Z4001⟩⟩,⟨⟨(R u71 Z320 71),Z1184,(R u62 Z2335 62),Z3372⟩,⟨(R Z540 u67 67),Z1473,(R Z2562 u58 58),Z3620⟩,⟨Z772,(R u92 Z1637 92),Z2748,Z3880⟩,⟨(R Z964 u67 67),(R u121 Z2093 121),(R u121 Z3027 121),Z4043⟩⟩,⟨⟨(R u71 Z367 71),(R u57 Z1250 57),(R Z2376 u126 126),Z3433⟩,⟨(R Z621 u5 5),(R u62 Z1516 62),Z2619,Z3708⟩,⟨Z805,Z1756,Z2817,Z3955⟩,⟨(R Z1047 u5 5),Z2152,(R u62 (R u57 Z3110 57) 62),Z4072⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
