import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2305139 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539301) (lf 57349) (lf 57349)) (lf 87650737709102135901454371) (lf 57729796874309) (lf 132506789404901)) (node (node (lf 24740957888517) (lf 14227767303) (lf 24740957888517) (lf 24740957888517)) (lf 58827831877675) (lf 123709085556937) (lf 8892402629997261095088)) (node (node (lf 117108525703317) (lf 11275321384) (lf 117108525703317) (lf 117108525703317)) (lf 132503030800529) (lf 5973286937) (lf 3227907)) (node (node (lf 51131384602653) (lf 15302418532) (lf 51131384602653) (lf 51131384602653)) (lf 69823216672815) (lf 9445746397716005126304) (lf 3359035))) (node (node (node (lf 1089541) (lf 3375473) (lf 1089541) (lf 1089541)) (lf 125905692598437) (lf 7969930299079227113608) (lf 7449960547)) (node (node (lf 1433745) (lf 94568200896536) (lf 1433745) (lf 1433745)) (lf 90673421238059478307651596) (lf 102157552558725185994768402) (lf 958549)) (node (node (lf 87421443301523) (lf 105565330604086) (lf 87421443301523) (lf 87421443301523)) (lf 3691405335) (lf 6241869907) (lf 3293449)) (node (node (lf 6375612447) (lf 14227767375) (lf 6375612447) (lf 6375612447)) (lf 1153027620231151792) (lf 107598678058756990325784612) (lf 3227975))) (node (node (node (lf 73735) (lf 3506553) (lf 73735) (lf 73735)) (lf 100616656707747) (lf 6241787981) (lf 15906676909)) (node (node (lf 82209907429036952849055752) (lf 92369446043676) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7449600047) (lf 1761367) (lf 1941725)) (node (node (lf 84122774184073) (lf 13422362682) (lf 84122774184073) (lf 84122774184073)) (lf 532505) (lf 15101305045) (lf 3293463)) (node (node (lf 35736342749213) (lf 125358553464916) (lf 35736342749213) (lf 35736342749213)) (lf 55530236715013) (lf 108203214782563847118798886) (lf 3178833))) (node (node (node (lf 40134926082057) (lf 11274616839) (lf 40134926082057) (lf 40134926082057)) (lf 92919941079177) (lf 647239) (lf 131407076245678)) (node (node (lf 10403111059) (lf 10470015004) (lf 10403111059) (lf 10403111059)) (lf 62126769446957) (lf 48934106603593) (lf 8658083905)) (node (node (lf 32437539397651) (lf 117660629778496) (lf 32437539397651) (lf 32437539397651)) (lf 1581245) (lf 105785658223678075989245982) (lf 3260711)) (node (node (lf 123708011454623) (lf 131956831289446) (lf 123708011454623) (lf 123708011454623)) (lf 8412634141899923931268) (lf 57731273498665) (lf 3359067)))) (node (node (node (node (lf 286739) (lf 3457383) (lf 286739) (lf 286739)) (lf 1351717) (lf 99135754527527676485861384) (lf 132506789404841)) (node (node (lf 774704907479523460) (lf 15033171975) (lf 774704907479523460) (lf 774704907479523460)) (lf 1417261) (lf 123709085556881) (lf 974965)) (node (node (lf 10537312389) (lf 13087637548) (lf 10537312389) (lf 10537312389)) (lf 8855301943827497320592) (lf 123709622509769) (lf 3326211)) (node (node (lf 85837127663781805736280076) (lf 16107724912) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 106115691372703) (lf 7181475939) (lf 3277119))) (node (node (node (lf 4630585349) (lf 3482023) (lf 4630585349) (lf 4630585349)) (lf 11611185285) (lf 8560262142083443753096) (lf 1941613)) (node (node (lf 1433759) (lf 10201096216) (lf 1433759) (lf 1433759)) (lf 130304812916909) (lf 102762974726248130400632900) (lf 974935)) (node (node (lf 118208171548823) (lf 12214460470) (lf 118208171548823) (lf 118208171548823)) (lf 93696104730988573316399126) (lf 12765570287955625000986) (lf 3211535)) (node (node (lf 6375858207) (lf 15033172047) (lf 6375858207) (lf 6375858207)) (lf 1153027620096835744) (lf 130307497435301) (lf 3375433))) (node (node (node (lf 1122439) (lf 3416479) (lf 1122439) (lf 1122439)) (lf 127005875314855) (lf 100344827939109294114897932) (lf 62129856929895)) (node (node (lf 11879456905) (lf 105563585773596) (lf 11879456905) (lf 11879456905)) (lf 16040468655) (lf 103367511432038939215151126) (lf 15906611389)) (node (node (lf 88520954912905) (lf 14362001466) (lf 88520954912905) (lf 88520954912905)) (lf 11584834534455804051498) (lf 14832803997) (lf 3391773)) (node (node (lf 53328528777241) (lf 123159664394326) (lf 53328528777241) (lf 53328528777241)) (lf 97926090784102505085681668) (lf 128108608413863) (lf 3277139))) (node (node (node (lf 92919001325701) (lf 12214919222) (lf 92919001325701) (lf 92919001325701)) (lf 128104447402121) (lf 1695943) (lf 62129856913489)) (node (node (lf 46730922074131) (lf 105564391079976) (lf 46730922074131) (lf 46730922074131)) (lf 91880723694654925561987088) (lf 6510288983) (lf 8657969249)) (node (node (lf 10404368998033204142098) (lf 131954281152576) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1548445) (lf 1843297) (lf 3195179)) (node (lf 106113677893777) (lf 56630687899719) (lf 7047274569) (lf 3318163)))) (node (node (node (node (lf 1335429) (lf 3441003) (lf 1335429) (lf 1335429)) (lf 55528357437477) (lf 119311039013063) (lf 128108474212521)) (node (node (lf 647185) (lf 15435874311) (lf 647185) (lf 647185)) (lf 26941055082509) (lf 8855378520966094717072) (lf 974947)) (node (node (lf 1237015) (lf 116559775957036) (lf 1237015) (lf 1237015)) (lf 3959840787) (lf 123709622493337) (lf 3482023)) (node (node (lf 121506840682645) (lf 13893173320) (lf 121506840682645) (lf 121506840682645)) (lf 4362592305) (lf 1876069) (lf 3440961))) (node (node (node (lf 10000343173) (lf 3391859) (lf 10000343173) (lf 10000343173)) (lf 1368103) (lf 876623) (lf 62129722662989)) (node (node (lf 1187857) (lf 13892780056) (lf 1187857) (lf 1187857)) (lf 3288719403) (lf 102762974726246480931749908) (lf 8523800631)) (node (node (lf 118209782210711) (lf 123157516910646) (lf 118209782210711) (lf 118209782210711)) (lf 12752183446) (lf 51133398294557) (lf 3326223)) (node (node (lf 14966595743) (lf 15435874383) (lf 14966595743) (lf 14966595743)) (lf 680003) (lf 129757741613220) (lf 3162443))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (lf 127005875364007) (lf 14027432077) (lf 69826572574767)) (node (node (lf 7674638256168252833928) (lf 10469629980) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452263) (lf 119311441649815) (lf 69826438225983)) (node (node (lf 7969714099905612644488) (lf 16107044922) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 11584834533905444192282) (lf 53332690034775) (lf 3178785)) (node (node (lf 53328528744465) (lf 14362329174) (lf 53328528744465) (lf 53328528744465)) (lf 112713432342661) (lf 1071984270166769830) (lf 3473749))) (node (node (node (lf 110511187435657) (lf 12886007872) (lf 110511187435657) (lf 110511187435657)) (lf 1044931881915957412) (lf 53331750395977) (lf 111225898279995991999184976)) (node (node (lf 46730922074117) (lf 11274936360) (lf 46730922074117) (lf 46730922074117)) (lf 132503030849705) (lf 53332287332425) (lf 17248952545)) (node (node (lf 1286173) (lf 1597519) (lf 1286173) (lf 1286173)) (lf 69823350956091) (lf 106390194929471084095471648) (lf 3457325)) (node (lf 123708011454617) (lf 127008023060679) (lf 62129454227497) (lf 3440993)))) (node (node (node (node (lf 1335443) (lf 3244399) (lf 1335443) (lf 1335443)) (lf 125905424130211) (lf 128106595147913) (lf 1080992019110232232)) (node (node (lf 647215) (lf 1032199) (lf 647215) (lf 647215)) (lf 59926403915789) (lf 5704933395) (lf 811059)) (node (node (lf 47832447049751) (lf 126455380754476) (lf 47832447049751) (lf 47832447049751)) (lf 1540244) (lf 1008925627905638552) (lf 3383707)) (node (node (lf 8117414157133615890572) (lf 125357748158536) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115691421873) (lf 59930162274341) (lf 3178821))) (node (node (node (lf 11074183301) (lf 3408249) (lf 11074183301) (lf 11074183301)) (lf 56628540137507) (lf 1679555) (lf 16175177957)) (node (node (lf 5435957257) (lf 125354526933016) (lf 5435957257) (lf 5435957257)) (lf 4228243499) (lf 990910679573102740) (lf 958553)) (node (node (lf 7896026205551422750854) (lf 12214845494) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 532535) (lf 51132995575837) (lf 3326229)) (node (node (lf 12819095703) (lf 1032271) (lf 12819095703) (lf 12819095703)) (lf 1613893) (lf 61029942616135) (lf 3293515))) (node (node (node (lf 40133852209157) (lf 10200743943) (lf 40133852209157) (lf 40133852209157)) (lf 1384489) (lf 14832738445) (lf 110620845065368920025317422)) (node (node (lf 3422724115) (lf 123155772080156) (lf 3422724115) (lf 3422724115)) (lf 35737416605737) (lf 118761685827734) (lf 14093889002892771967038)) (node (node (lf 972865490711117960) (lf 109964048269376) (lf 972865490711117960) (lf 972865490711117960)) (lf 33539064438813) (lf 53332690001951) (lf 3522851)) (node (node (lf 88521357631641) (lf 15033417824) (lf 88521357631641) (lf 88521357631641)) (lf 125908377247941) (lf 1908841) (lf 3408215))) (node (node (node (lf 7379382255801213173892) (lf 13422362631) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 32438747504683) (lf 53331750363153) (lf 141303419347177)) (node (node (lf 117108257235091) (lf 123156577386536) (lf 117108257235091) (lf 117108257235091)) (lf 106114751766673) (lf 5973385241) (lf 3162371)) (node (node (lf 15944730714125) (lf 14362001475) (lf 15944730714125) (lf 15944730714125)) (lf 69823350956063) (lf 123710025179297) (lf 3408183)) (node (lf 8265006124671624773776) (lf 1646665) (lf 7584161865) (lf 3391845))))) (node (node (node (node (node (lf 155653) (lf 3359079) (lf 155653) (lf 155653)) (lf 11208532131) (lf 99135754527527676485877828) (lf 128108608659657)) (node (node (lf 42334217805837) (lf 14228185172) (lf 42334217805837) (lf 42334217805837)) (lf 10994736881380318601250) (lf 132505178579145) (lf 9445818464107209818288)) (node (node (lf 10268876933) (lf 100067101294636) (lf 10268876933) (lf 10268876933)) (lf 132504104607889) (lf 123709622509781) (lf 3252619)) (node (node (lf 85835946946058649289785356) (lf 15435874371) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 69823216672799) (lf 9445746397715736690848) (lf 3391803))) (node (node (node (lf 872488965) (lf 3408241) (lf 872488965) (lf 872488965)) (lf 11342749829) (lf 8560226109437932765320) (lf 7449960491)) (node (node (lf 1695889) (lf 100065759117336) (lf 1695889) (lf 1695889)) (lf 90673421238057828838834188) (lf 1744981) (lf 7852564565)) (node (node (lf 100615582834835) (lf 12214362166) (lf 100615582834835) (lf 100615582834835)) (lf 4228309031) (lf 6241869851) (lf 3326217)) (node (node (lf 6375596059) (lf 14228774996) (lf 6375596059) (lf 6375596059)) (lf 1153027620231151776) (lf 107598678076773038304034852) (lf 3260743))) (node (node (node (lf 188423) (lf 3539321) (lf 188423) (lf 188423)) (lf 127004935774371) (lf 6241755205) (lf 15906480301)) (node (node (lf 11879456909) (lf 94568469331996) (lf 11879456909) (lf 11879456909)) (lf 11879702699) (lf 52232775721031) (lf 1941693)) (node (node (lf 119307280507029) (lf 647226) (lf 119307280507029) (lf 119307280507029)) (lf 335897) (lf 15101305037) (lf 3326231)) (node (node (lf 53328528793629) (lf 126458065109076) (lf 53328528793629) (lf 53328528793629)) (lf 55531042086981) (lf 108203214755541699262988326) (lf 3211601))) (node (node (node (lf 79790579942186610048679940) (lf 11275395112) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128104447402149) (lf 778319) (lf 1974385)) (node (node (lf 84672462880915) (lf 94569274638376) (lf 84672462880915) (lf 84672462880915)) (lf 62125695672337) (lf 5973401685) (lf 70927023743073)) (node (node (lf 50031738724379) (lf 123158187999296) (lf 50031738724379) (lf 50031738724379)) (lf 12953559213) (lf 123710025162911) (lf 3309863)) (node (node (lf 88521223381137) (lf 15436071014) (lf 88521223381137) (lf 88521223381137)) (lf 8412670170696942895236) (lf 7584161895) (lf 3539291)))) (node (node (node (node (lf 9518817198302440767492) (lf 3506535) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 24741763391523) (lf 119310502125765) (lf 128108608430249)) (node (node (lf 918828892453707908) (lf 15033491552) (lf 918828892453707908) (lf 918828892453707908)) (lf 26941055131685) (lf 132506252353737) (lf 958563)) (node (node (lf 14295474325) (lf 109962706092076) (lf 14295474325) (lf 14295474325)) (lf 3959873587) (lf 123709622509721) (lf 3350935)) (node (node (lf 85837127663780156267462668) (lf 1032259) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 105565935485086) (lf 6778806307) (lf 3350935))) (node (node (node (lf 2483200005) (lf 3506545) (lf 2483200005) (lf 2483200005)) (lf 15369347237) (lf 647245) (lf 62129722712165)) (node (node (lf 1695903) (lf 13087473688) (lf 1695903) (lf 1695903)) (lf 8707709976289488486540) (lf 102762089264516544363790356) (lf 974903)) (node (node (lf 118209782161559) (lf 13893025846) (lf 118209782161559) (lf 118209782161559)) (lf 105015642742935) (lf 1810525) (lf 3244303)) (node (node (lf 10805829787) (lf 15034081376) (lf 10805829787) (lf 10805829787)) (lf 1597507) (lf 129757943210180) (lf 3408201))) (node (node (node (lf 1237127) (lf 3359103) (lf 1237127) (lf 1237127)) (lf 100617059360931) (lf 14027432133) (lf 69826572574827)) (node (node (lf 11879587985) (lf 10469531676) (lf 11879587985) (lf 11879587985)) (lf 12819226795) (lf 103367511405016791359471638) (lf 140753327849660)) (node (node (lf 119307817394325) (lf 15033172026) (lf 119307817394325) (lf 119307817394325)) (lf 11584834534455804051482) (lf 14832738461) (lf 3440925)) (node (node (lf 35736342732817) (lf 125358687682646) (lf 35736342732817) (lf 35736342732817)) (lf 97926681079912863791333380) (lf 131407143297191) (lf 3375445))) (node (node (node (lf 110511187370117) (lf 475143) (lf 110511187370117) (lf 110511187370117)) (lf 128104984289445) (lf 1827023) (lf 62129856716849)) (node (node (lf 46731190509587) (lf 11274838056) (lf 46731190509587) (lf 46731190509587)) (lf 97318524526761) (lf 53332287348761) (lf 8657969217)) (node (node (lf 10404369013426501148690) (lf 12885934144) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1564735) (lf 53332555735073) (lf 3309867)) (node (lf 123708011454621) (lf 98530627489893313900199942) (lf 7047274537) (lf 3342687)))) (node (node (node (node (lf 1597573) (lf 3457387) (lf 1597573) (lf 1597573)) (lf 55528088969221) (lf 114912455614601) (lf 132506789159081)) (node (node (lf 253959) (lf 15436144742) (lf 253959) (lf 253959)) (lf 59926672416805) (lf 8855446076609906966672) (lf 974931)) (node (node (lf 47830433718291) (lf 117659287601196) (lf 47830433718291) (lf 47830433718291)) (lf 12684927125) (lf 119311307448473) (lf 3514795)) (node (node (lf 121508719763613) (lf 116561655005256) (lf 121508719763613) (lf 121508719763613)) (lf 8657575997) (lf 57731139264581) (lf 3506497))) (node (node (node (lf 11074084997) (lf 3506547) (lf 11074084997) (lf 11074084997)) (lf 56627600613411) (lf 876635) (lf 62129722662957)) (node (node (lf 5435957261) (lf 116558433779736) (lf 5435957261) (lf 5435957261)) (lf 3288719399) (lf 102762974726248130400518164) (lf 7986798679)) (node (node (lf 6715326495144419672198) (lf 125356540198966) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12282282134) (lf 53332555767885) (lf 3490065)) (node (node (lf 10671579287) (lf 15436734566) (lf 10671579287) (lf 10671579287)) (lf 811075) (lf 1062977070777794724) (lf 3195211))) (node (node (node (lf 13745036271621) (lf 3473791) (lf 13745036271621) (lf 13745036271621)) (lf 6715398561535624495238) (lf 14832738501) (lf 69826438324327)) (node (node (lf 1204243) (lf 13892812828) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 122060287959238) (lf 14093889002893308969054)) (node (node (lf 972865490711134356) (lf 1032250) (lf 972865490711134356) (lf 972865490711134356)) (lf 1548349) (lf 69825498701915) (lf 3277089)) (node (node (lf 53330676293657) (lf 125359358771296) (lf 53330676293657) (lf 53330676293657)) (lf 125908377215173) (lf 127558852591782) (lf 3490133))) (node (node (node (lf 110512261177481) (lf 1597447) (lf 110512261177481) (lf 110512261177481)) (lf 1044928033423917192) (lf 62128917192781) (lf 111225898279995991999184944)) (node (node (lf 46731190509573) (lf 13892911144) (lf 46731190509573) (lf 46731190509573)) (lf 132504104607919) (lf 6510288981) (lf 17248952513)) (node (node (lf 18143888236565) (lf 1695939) (lf 18143888236565) (lf 18143888236565)) (lf 35738356211743) (lf 106390194929471083827036192) (lf 3522861)) (node (lf 123708011454609) (lf 7896134315035445444742) (lf 7047258185) (lf 3490145)))) (node (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (lf 11611185315) (lf 119310502109321) (lf 1080992018976014504)) (node (node (lf 9961593105864873607174) (lf 1106046) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 90671650296583557193433100) (lf 6107619411) (lf 679987)) (node (node (lf 84022336846697872777953286) (lf 131952938975276) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1343636) (lf 977398781112287384) (lf 3178761)) (node (node (lf 1302559) (lf 126457259802696) (lf 1302559) (lf 1302559)) (lf 141300197744829) (lf 107598678076773038304280644) (lf 3195205))) (node (node (node (lf 13221666949) (lf 3424633) (lf 13221666949) (lf 13221666949)) (lf 88858040197222780681601030) (lf 13826097346) (lf 16175177933)) (node (node (lf 3288604689) (lf 126454038577176) (lf 3288604689) (lf 3288604689)) (lf 7449468971) (lf 120960776315028) (lf 13872528069060857757784)) (node (node (lf 1253401) (lf 12885426234) (lf 1253401) (lf 1253401)) (lf 450601) (lf 12839366271999406604316) (lf 3211543)) (node (node (lf 14966579351) (lf 1695870) (lf 14966579351) (lf 14966579351)) (lf 46734412161093) (lf 61029942616103) (lf 3342667))) (node (node (node (lf 40134925950981) (lf 10201653272) (lf 40134925950981) (lf 40134925950981)) (lf 2751782921) (lf 15906480269) (lf 110621361578709332567638062)) (node (node (lf 5570207763) (lf 125354795368476) (lf 5570207763) (lf 5570207763)) (lf 26941055115281) (lf 122060220711062) (lf 2105473)) (node (node (lf 1269787) (lf 12885549120) (lf 1269787) (lf 1269787)) (lf 35738221912093) (lf 69825498701855) (lf 3162407)) (node (node (lf 106113677910173) (lf 126459138850916) (lf 106113677910173) (lf 106113677910173)) (lf 117111747289221) (lf 62129454243941) (lf 3424599))) (node (node (node (lf 7379454313395251101828) (lf 13422878792) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 58827026571307) (lf 62128917192721) (lf 132507057856689)) (node (node (lf 10537312403) (lf 125355600674856) (lf 10537312403) (lf 10537312403)) (lf 132504104607917) (lf 6510288969) (lf 3187075)) (node (node (lf 51129237069845) (lf 14362894422) (lf 51129237069845) (lf 51129237069845)) (lf 69823216705591) (lf 123710025113761) (lf 3424567)) (node (lf 1335331) (lf 44535120453701) (lf 7584161833) (lf 3424613))))) (node (node (node (node (node (lf 286725) (lf 3408231) (lf 286725) (lf 286725)) (lf 11476967587) (lf 99135754527523827993837576) (lf 128108608659625)) (node (node (lf 9887797112474236461060) (lf 14362001415) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 11678351531) (lf 114912724066449) (lf 9445818464106941382832)) (node (node (lf 117108257235077) (lf 11543199788) (lf 117108257235077) (lf 117108257235077)) (lf 7084346957107568115856) (lf 119311441764553) (lf 3285391)) (node (node (lf 85837127537679366701088780) (lf 15436636262) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 96111964126363120197550110) (lf 9445746396616225063072) (lf 3440955))) (node (node (node (lf 1409359877) (lf 3441009) (lf 1409359877) (lf 1409359877)) (lf 15369314469) (lf 8560262138234951729288) (lf 7181459499)) (node (node (lf 1302663) (lf 10201022488) (lf 1302663) (lf 1302663)) (lf 90673421238059478307602444) (lf 51132995625029) (lf 1040503)) (node (node (lf 118207768879251) (lf 13087719478) (lf 118207768879251) (lf 118207768879251)) (lf 4228309015) (lf 6376087579) (lf 3178765)) (node (node (lf 4228112407) (lf 14362001487) (lf 4228112407) (lf 4228112407)) (lf 9445602264933595480224) (lf 130307766132901) (lf 3293511))) (node (node (node (lf 319495) (lf 3187075) (lf 319495) (lf 319495)) (lf 100617059377319) (lf 7315497029) (lf 1080994217999302828)) (node (node (lf 14026940557) (lf 100066027552796) (lf 14026940557) (lf 14026940557)) (lf 11879702695) (lf 48934106488855) (lf 1810621)) (node (node (lf 119307817394327) (lf 1695802) (lf 119307817394327) (lf 119307817394327)) (lf 1405158271735889944) (lf 15101304989) (lf 3522841)) (node (node (lf 53330676293663) (lf 131955623329876) (lf 53330676293663) (lf 53330676293663)) (lf 46734412128261) (lf 108203214782563847118569510) (lf 3342673))) (node (node (node (lf 79791760605864921497911300) (lf 11543830572) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 97318121824393) (lf 909391) (lf 62129856946257)) (node (node (lf 1220629) (lf 100066832859176) (lf 1220629) (lf 1220629)) (lf 62126769446953) (lf 48934106603545) (lf 70927023743041)) (node (node (lf 50031738707987) (lf 125357211287616) (lf 50031738707987) (lf 50031738707987)) (lf 12953559197) (lf 123160269275294) (lf 3326247)) (node (node (lf 106113677893785) (lf 16107159664) (lf 106113677893785) (lf 106113677893785)) (lf 8412670172895966150788) (lf 62129454243913) (lf 3195229)))) (node (node (node (node (lf 1106053) (lf 3359083) (lf 1106053) (lf 1106053)) (lf 55528088969251) (lf 128106595147973) (lf 132506789388489)) (node (node (lf 253969) (lf 15301640199) (lf 253969) (lf 253969)) (lf 59926672416811) (lf 123709085524113) (lf 958547)) (node (node (lf 14295408773) (lf 11543371820) (lf 14295408773) (lf 14295408773)) (lf 3691405331) (lf 119311441666201) (lf 3416479)) (node (node (lf 85837127663781805736230924) (lf 1597566) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 105015575691422) (lf 7181492323) (lf 3375425))) (node (node (node (lf 4630683653) (lf 3539313) (lf 4630683653) (lf 4630683653)) (lf 15369281669) (lf 745549) (lf 62129722712109)) (node (node (lf 1695919) (lf 109961363914776) (lf 1695919) (lf 1695919)) (lf 8707709976289488437388) (lf 102762974726248130400632852) (lf 8523800679)) (node (node (lf 100615985488019) (lf 116560447045686) (lf 100615985488019) (lf 100615985488019)) (lf 104465886920854) (lf 53332555817045) (lf 3260687)) (node (node (lf 10805829783) (lf 15301640271) (lf 10805829783) (lf 10805829783)) (lf 565315) (lf 129757943210148) (lf 3457353))) (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (lf 127005338427555) (lf 14832771277) (lf 69826572574823)) (node (node (lf 14027071633) (lf 13087506460) (lf 14027071633) (lf 14027071633)) (lf 16040452267) (lf 103367511432038939215052822) (lf 70927023726655)) (node (node (lf 119307280490633) (lf 15301640250) (lf 119307280490633) (lf 119307280490633)) (lf 11584834534455803985946) (lf 1008927826794610844) (lf 3473693)) (node (node (lf 53328528777233) (lf 126458199326806) (lf 53328528777233) (lf 53328528777233)) (lf 117111747322053) (lf 130857454854342) (lf 3391829))) (node (node (node (lf 110512261111941) (lf 1105978) (lf 110512261111941) (lf 110512261111941)) (lf 128104447385737) (lf 1958095) (lf 62129722695761)) (node (node (lf 15944596496389) (lf 13087604776) (lf 15944596496389) (lf 15944596496389)) (lf 106114751783085) (lf 5973401673) (lf 8657838145)) (node (node (lf 10604478619) (lf 13422362691) (lf 10604478619) (lf 10604478619)) (lf 35738356244527) (lf 106390194929471084095537232) (lf 3375405)) (node (lf 106113677861009) (lf 98531217785703672605851654) (lf 7584161893) (lf 3375457)))) (node (node (node (node (lf 1204359) (lf 3162479) (lf 1204359) (lf 1204359)) (lf 55528357404677) (lf 128107668906183) (lf 1080992019110461640)) (node (node (lf 385055) (lf 16107044871) (lf 385055) (lf 385055)) (lf 59926672416781) (lf 5839167571) (lf 974899)) (node (node (lf 47830836387863) (lf 123156845821996) (lf 47830836387863) (lf 47830836387863)) (lf 12617810068) (lf 123709622395033) (lf 3522821)) (node (node (lf 8117414157133615939732) (lf 117661166649416) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 8657575985) (lf 59930162520133) (lf 3522881))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (lf 56628003282983) (lf 12175328519692063703106) (lf 62129722466349)) (node (node (lf 2214731785) (lf 117657945423896) (lf 2214731785) (lf 2214731785)) (lf 4228259887) (lf 119311307415701) (lf 1056885)) (node (node (lf 7895918115861830975622) (lf 126456051843126) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 104465886920854) (lf 53332555767837) (lf 3391763)) (node (node (lf 12819095707) (lf 16107044943) (lf 12819095707) (lf 12819095707)) (lf 1614019) (lf 1892455) (lf 3244363))) (node (node (node (lf 22541129293829) (lf 3506559) (lf 22541129293829) (lf 22541129293829)) (lf 8486285992611741450374) (lf 15906480325) (lf 69826438324271)) (node (node (lf 1543675923) (lf 116558702215196) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 999917878962077846) (lf 14093889002893308969022)) (node (node (lf 972861642219094152) (lf 12885450816) (lf 972861642219094152) (lf 972861642219094152)) (lf 35738222026797) (lf 53332690034719) (lf 3359011)) (node (node (lf 53330676293649) (lf 126458870415456) (lf 53330676293649) (lf 53330676293649)) (lf 117111478853765) (lf 1071984270166769830) (lf 3539285))) (node (node (node (lf 110512261243017) (lf 1105987) (lf 110512261243017) (lf 110512261243017)) (lf 1044931881915957384) (lf 53331750395921) (lf 111225898279995991730552880)) (node (node (lf 10182981044251920580612) (lf 116559507521576) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 106114751766697) (lf 53332287332377) (lf 17248821441)) (node (node (lf 18143888236557) (lf 14227767363) (lf 18143888236557) (lf 18143888236557)) (lf 69823350956087) (lf 106390194929469984315408416) (lf 3178801)) (node (lf 7084274890716363292816) (lf 8486430125394151096454) (lf 7047258153) (lf 3514795)))) (node (node (node (node (lf 1597603) (lf 3309935) (lf 1597603) (lf 1597603)) (lf 15369281699) (lf 128107668906121) (lf 7449976939)) (node (node (lf 1187975) (lf 85772107743256) (lf 1187975) (lf 1187975)) (lf 90673421238059478307651620) (lf 5839151123) (lf 13651122103079349665842)) (node (node (lf 84023517438318590189256710) (lf 11543756844) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12617810068) (lf 1008925627771322520) (lf 3211529)) (node (node (lf 2214846487) (lf 131954818023496) (lf 2214846487) (lf 2214846487)) (lf 141300197744801) (lf 107598678076773038304280612) (lf 3162439))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (lf 88859811084653856798556166) (lf 1679437) (lf 16175177901)) (node (node (lf 5436088337) (lf 131951596797976) (lf 5436088337) (lf 5436088337)) (lf 4228243495) (lf 118761551593620) (lf 2105581)) (node (node (lf 84628054144109948558278664) (lf 548922) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 450585) (lf 12839352759550854397980) (lf 3227927)) (node (node (lf 14966841503) (lf 117661971955796) (lf 14966841503) (lf 14966841503)) (lf 55530505183301) (lf 61029808365639) (lf 3440973))) (node (node (node (lf 40133852274697) (lf 10469212167) (lf 40133852274697) (lf 40133852274697)) (lf 89464347790445215167578120) (lf 8707854109071898083468) (lf 132507192058031)) (node (node (lf 82814444134824463330082835) (lf 126454307012636) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 62125695672361) (lf 1777753) (lf 8658083953)) (node (node (lf 17044376608787) (lf 13893107776) (lf 17044376608787) (lf 17044376608787)) (lf 12953559213) (lf 69825364451415) (lf 3211559)) (node (node (lf 106113677910169) (lf 131956697071716) (lf 106113677910169) (lf 106113677910169)) (lf 125908377182341) (lf 7047274597) (lf 3473751))) (node (node (node (lf 1155085) (lf 1105999) (lf 1155085) (lf 1155085)) (lf 32438613270563) (lf 101553901283135817486237712) (lf 9445818464107210014928)) (node (node (lf 14295408787) (lf 126455112319016) (lf 14295408787) (lf 14295408787)) (lf 106114751733905) (lf 53332287234073) (lf 3195139)) (node (node (lf 18143888187405) (lf 15033983072) (lf 18143888187405) (lf 18143888187405)) (lf 69823216705583) (lf 9445746397716005191888) (lf 3473719)) (node (lf 2886000675) (lf 40136939708425) (lf 62129453998121) (lf 3457381))))) (node (node (node (node (node (lf 548869) (lf 3424615) (lf 548869) (lf 548869)) (lf 93469629776035) (lf 99135754527527676485877768) (lf 132506789404873)) (node (node (lf 112711552868493) (lf 14362402902) (lf 112711552868493) (lf 112711552868493)) (lf 11678343330) (lf 132506252353741) (lf 9445818463007429755056)) (node (node (lf 14295441557) (lf 105564659515436) (lf 14295441557) (lf 14295441557)) (lf 8855234388183685070992) (lf 119311441764505) (lf 3318163)) (node (node (lf 85837127663781805736280084) (lf 16107044931) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115691372719) (lf 6913040483) (lf 3522875))) (node (node (node (lf 2483101701) (lf 3457393) (lf 2483101701) (lf 2483101701)) (lf 125905424130181) (lf 8560262142083443769480) (lf 13355938164705535475754)) (node (node (lf 1433735) (lf 105563317338136) (lf 1433735) (lf 1433735)) (lf 103915728511117) (lf 46734814781461) (lf 974951)) (node (node (lf 100615985504407) (lf 109963377180726) (lf 100615985504407) (lf 100615985504407)) (lf 3691307031) (lf 6107586587) (lf 3162383)) (node (node (lf 6375596055) (lf 14362992726) (lf 6375596055) (lf 6375596055)) (lf 1153027620231053472) (lf 128108474179749) (lf 3342663))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (lf 127005338443943) (lf 7315628109) (lf 1957999)) (node (node (lf 10805715081) (lf 10469457948) (lf 10805715081) (lf 10805715081)) (lf 12819243183) (lf 103367511432038939215151174) (lf 17248788669)) (node (node (lf 119307280507017) (lf 14227767354) (lf 119307280507017) (lf 119307280507017)) (lf 34638576050203) (lf 14832804045) (lf 3195163)) (node (node (lf 35736342732825) (lf 14228111444) (lf 35736342732825) (lf 35736342732825)) (lf 55531042021381) (lf 131407277777063) (lf 3227987))) (node (node (node (lf 84122371432581) (lf 12214255623) (lf 84122371432581) (lf 84122371432581)) (lf 128104984289447) (lf 1712335) (lf 62129856946225)) (node (node (lf 15944596496403) (lf 11274764328) (lf 15944596496403) (lf 15944596496403)) (lf 62125695639569) (lf 53332287348809) (lf 70927023611969)) (node (node (lf 10404224882845128286226) (lf 126456722931776) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1548461) (lf 122609909481630) (lf 3522857)) (node (lf 123705863938201) (lf 1630279) (lf 62129454243881) (lf 3277149)))) (node (node (node (node (lf 1204357) (lf 3391851) (lf 1204357) (lf 1204357)) (lf 55528357404707) (lf 110514274869385) (lf 132506789388457)) (node (node (lf 385041) (lf 15301927012) (lf 385041) (lf 385041)) (lf 59926403964965) (lf 132505178546321) (lf 958515)) (node (node (lf 7822122132367603810436) (lf 13892943916) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3959840803) (lf 123709622493385) (lf 3449251)) (node (node (lf 103914654638229) (lf 13422420040) (lf 103914654638229) (lf 103914654638229)) (lf 1581121) (lf 6913024035) (lf 3408193))) (node (node (node (lf 78582687194285503361908741) (lf 3359091) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8412490009117514285188) (lf 745551) (lf 59930565189677)) (node (node (lf 927837191354318982) (lf 10201194520) (lf 927837191354318982) (lf 927837191354318982)) (lf 1433647) (lf 102762974708232082422267924) (lf 8523800663)) (node (node (lf 118209782145171) (lf 117659958689846) (lf 118209782145171) (lf 118209782145171)) (lf 12752183462) (lf 53332555816989) (lf 3293455)) (node (node (lf 12819112095) (lf 15302516836) (lf 12819112095) (lf 12819112095)) (lf 581699) (lf 127558718357668) (lf 3490121))) (node (node (node (lf 1630343) (lf 3408255) (lf 1630343) (lf 1630343)) (lf 127005875298467) (lf 15906513101) (lf 62129856897071)) (node (node (lf 14027202705) (lf 109961632350236) (lf 14027202705) (lf 14027202705)) (lf 12819226791) (lf 122610110881943) (lf 69826975227967)) (node (node (lf 720660063086346376) (lf 15435874362) (lf 720660063086346376) (lf 720660063086346376)) (lf 11584825526706189451290) (lf 1826911) (lf 3522845)) (node (node (lf 53330676293661) (lf 131955757547606) (lf 53330676293661) (lf 53330676293661)) (lf 125907840344261) (lf 130857454854310) (lf 3424597))) (node (node (node (lf 92919001391241) (lf 12885426183) (lf 92919001391241) (lf 92919001391241)) (lf 792726454291169416) (lf 1712209) (lf 62129454063665)) (node (node (lf 46731190542357) (lf 109962437656616) (lf 46731190542357) (lf 46731190542357)) (lf 106114751783081) (lf 5973401625) (lf 70926084087873)) (node (node (lf 10604470418) (lf 13423370312) (lf 10604470418) (lf 10604470418)) (lf 35738356244511) (lf 106390194929471084095537184) (lf 3440941)) (node (lf 123705863905425) (lf 98531217821735768159698950) (lf 62129454227529) (lf 3408225)))) (node (node (node (node (lf 1335431) (lf 3211631) (lf 1335431) (lf 1335431)) (lf 11342749859) (lf 119310502125705) (lf 1049465172316979368)) (node (node (lf 647199) (lf 16107233392) (lf 647199) (lf 647199)) (lf 59927477723173) (lf 6107603027) (lf 811091)) (node (node (lf 47832446984211) (lf 125355869110316) (lf 47832446984211) (lf 47832446984211)) (lf 1540260) (lf 1008925627905638600) (lf 3547567)) (node (node (lf 8117414157133615939724) (lf 123158724870216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 96718788228421268288176160) (lf 57731139018789) (lf 3547567))) (node (node (node (lf 10000375941) (lf 3375481) (lf 10000375941) (lf 10000375941)) (lf 56628003266595) (lf 1695949) (lf 59930162339885)) (node (node (lf 3288473609) (lf 123155503644696) (lf 3288473609) (lf 3288473609)) (lf 7449485359) (lf 120960776315076) (lf 958569)) (node (node (lf 7896026205551489900678) (lf 131953610063926) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 104465886920854) (lf 53332555702301) (lf 3227925)) (node (node (lf 14966579355) (lf 16107823216) (lf 14966579355) (lf 14966579355)) (lf 1630403) (lf 57731273482311) (lf 3260747))) (node (node (node (lf 40133315338245) (lf 3539327) (lf 40133315338245) (lf 40133315338245)) (lf 8486322024707295297670) (lf 15906611405) (lf 69826438291503)) (node (node (lf 1812111379) (lf 117658213859356) (lf 1812111379) (lf 1812111379)) (lf 35737416622125) (lf 122060287959190) (lf 14093889002893308837950)) (node (node (lf 972865490711134344) (lf 13087801408) (lf 972865490711134344) (lf 972865490711134344)) (lf 35738222026781) (lf 69825498701911) (lf 3457315)) (node (node (lf 87045020344130017658339344) (lf 131956428636256) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 125907571875973) (lf 130857387475110) (lf 3359063))) (node (node (node (lf 6198790635083801870468) (lf 1597575) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1044931881915941000) (lf 62128917192777) (lf 111225898279994892218925104)) (node (node (lf 10268876947) (lf 117659019165736) (lf 10268876947) (lf 10268876947)) (lf 132503030833321) (lf 5973385289) (lf 141303419248833)) (node (node (lf 51129505521691) (lf 14228676692) (lf 51129505521691) (lf 51129505521691)) (lf 69823350956079) (lf 141302345490649) (lf 3359031)) (node (lf 8264866511433774596240) (lf 8486466157489704943750) (lf 57731139051561) (lf 3375461)))) (node (node (node (node (lf 873787397950718084) (lf 3342703) (lf 873787397950718084) (lf 873787397950718084)) (lf 11611218085) (lf 8560262142083443769540) (lf 7315742763)) (node (node (lf 1302673) (lf 92369177608216) (lf 1302673) (lf 1302673)) (lf 90673421184014633310388236) (lf 6107586579) (lf 958565)) (node (node (lf 84023517546408279781031942) (lf 12214288438) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1499191) (lf 6376104027) (lf 3227913)) (node (node (lf 4228128799) (lf 13422805064) (lf 4228128799) (lf 4228128799)) (lf 869299194305052832) (lf 107598382910851810972958756) (lf 3211591))) (node (node (node (lf 1105927) (lf 3473785) (lf 1105927) (lf 1105927)) (lf 96218610196643) (lf 5436448837) (lf 15906676941)) (node (node (lf 5436219409) (lf 10201579544) (lf 5436219409) (lf 5436219409)) (lf 7449468967) (lf 120960574849172) (lf 2105533)) (node (node (lf 88520954929301) (lf 1597498) (lf 88520954929301) (lf 88520954929301)) (lf 532521) (lf 123709890928845) (lf 3277079)) (node (node (lf 1318945) (lf 123159530176596) (lf 1318945) (lf 1318945)) (lf 55531042054213) (lf 108203214782563847118798918) (lf 3457357))) (node (node (node (lf 40134926016521) (lf 10470088732) (lf 40134926016521) (lf 40134926016521)) (lf 97318121824421) (lf 663631) (lf 131957436039342)) (node (node (lf 10134659219) (lf 131951865233436) (lf 10134659219) (lf 10134659219)) (lf 35737416605713) (lf 53332287348821) (lf 8658083937)) (node (node (lf 32437673631771) (lf 116561118134336) (lf 32437673631771) (lf 32437673631771)) (lf 12953559197) (lf 69825364418591) (lf 3227943)) (node (node (lf 123705863954585) (lf 15301853284) (lf 123705863954585) (lf 123705863954585)) (lf 7822338331541218279556) (lf 57731273498697) (lf 3490135))) (node (node (node (lf 24740957921293) (lf 1695879) (lf 24740957921293) (lf 24740957921293)) (lf 58826892337187) (lf 101553901350691461298487312) (lf 9445818464107210014896)) (node (node (lf 10537345173) (lf 131952670539816) (lf 10537345173) (lf 10537345173)) (lf 132504104607913) (lf 6510288921) (lf 3219847)) (node (node (lf 33537319477269) (lf 15301640259) (lf 33537319477269) (lf 33537319477269)) (lf 69823216705567) (lf 8302034753247350751392) (lf 3309881)) (node (lf 3422871587) (lf 57729796874311) (lf 7047028777) (lf 3506533))))))
set_option maxRecDepth 524288 in
private def p2305139 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x87c54a42a9862e0aa42d64af58c7216b2552caa5003d2ae63e7883d0e952abe13a804d04ee055407b8af914011c4e3a080b9016e02d402b80530162009c01280290046014438988a7115a29e42ec86130c16184445e88bb11721a9c2c3869f15fe1fdc38c88030b82193445f4a79955e216c4558ab914f222ca577ca010626038a55cc8b110b61a8455c80af14fa089445c836115de0bfc45e85ed0c66168c3fd870f0ede22941ac82a495df2bbc45b81e115e71bd41d44aef8d4220ac1ac88a495731a841778275059e2bd445b86f514452abe57788a08e27044405c80b500ae02c4012802900a200843898af312b221c44ae895705122ab410f8aaf0c2625a455c89630a2a055c0aa81df01ee02bc00f8ac985d608fc1374aaf90e225741398277058a2abc0578ab912c614545644ab98d422afc27985350dd22ae257fc5870bba1682579caf30e252bf644788971126161c35385a10fee1c6440185c10c9a226a550c9811542270257dc01f15f30ed41db842495ef10dc4b9846708d20f942114af5905613cc55f853506a61f341d0870d0db61fbc2ba4af3843e2a6a578c69f0d4229bc4e04aef85ea087c13b4aed8ffa20a43e8471380ae1c4c573cae712b12a8e1228aa295d7007c574c24106591c4e08880b9016e02d402b80b1004e0094014802300a200843894adb858e2b5e0d780ae89270ed41db843912e6124c2104ab784820cca558c9c5150e270a551c38706591d862338469084d1c4e3898ab1120d1c4e56b87610e26255c55186130c162b6a551c95710e22ab44fe83530d46257441589630a2a055c0aa81df062602bc13982c504ed20ae5518abe8fa71f540c6874f8e2e1d3a389cad70ec229bc53b87130bb2184c3058adb12ee25f44c486a1157e18cc37486770f9a2124411471394ee2b5c3b08a6f0e262b941da83b7087225cc211849305fe1bcc1b08a23075209d41678a2a8e271a7c00b804d1106222c13a8abf156e1f4c31985ed0dd219dc389882a95cf25bc43d8ae586c227f2502ca050ff12b8e17780ae956329dc48a886512122ac43508abf0a6a1f3c387874b031a2b861a989fc95bf208c56ec8490ff12b6e56d89fd112e224c543835910d92b6e1a9836112d22a1c4b349fd93fa2b6610b831695471f3c29a8aa295af089430885ad14da18441128277058a18e41848a7d86c20c5a3b0ca6f14fa270429a84f30d4212cc3e6870d0fde15d436f89de8e830154029808f011a0c9c3b047078e0e1d0256ac427084a112c1f24ad38d422afc29a84f30dda2ae2568ca0f0d952b3e2718acd892a12ba3b8c7cd0e1a1fbc2ba86df12011d3614d818d0ee220a43a64acb862e0c6407b8a3a9593077c0ab4ac787e2109a562c63d0d0d2b0e2ec860b0b42161c45d4ac187e2174a55fc53509e612ca110c22115392af6423874695770d845594ab785fe0bbc44b8989136e2adc00f4ab98aea295e52b87cc956f03dc05781dd029d2ad629584ba956703dc18c40f981f2038a558caab12152abe55782f505ee25a2557c90705fe246a556ca6f12bd2aae537891095530bd410f826e954f2804552c0f701c52a8e387874b03192a7e2898a9e9543144c00f8a9f81f2055254ec6410b592a6e1ae8316953312bc54bca0d10712a561b383169527087c48b4a67811e00143b48a6914cd2a46537821701ee2a3e4bb801e951b122c2134a8b844a26624fdc981042e27ea544c883134602ba543c5870c66176c152859f0ede2a1641e87fa950724fc436801e9503089418b4a7f94fa29b4539c8f914e629fa53ec9d314fa29fe28a815694fb25940f889d294f722ac42d889f14f30d845224a778a2a07c40ab4a7591de2664307899c94e723a40f888f894e329bc4e08a6d11e929be083851302a929b6308822504e529ae17f868494d310cc0b1828294cf1ecc3a38091011a001c001816b14cb0a0421a4761800a000c000811b04761cfc40d876094c71b4c530ca470fd9297e1bd86d694bb026c21a8729108e1eca09ac32f066606e409a4a5b877212f252cc54109751fce3fa87f294af21243f74a55948e2082529c0fd0631201e41e880694a3041c527c361063129364678a4b8a6a29260e7856e948f21344254a45862e0c6407e8a00948720f441d4a418c0a173a51fca1f106d28f62ab856e94770874116801e8ef720f43bd4a398492174a51bc4c9146b21443edc83d0fb528ce07c84ba946325bc08381030b5e16b422a83de945f07bc0574a2d905e1a72515c1dd015d28a604d80650e4e211438d4a278f4e1cc604d870b0e6128960f081f3015d0a1e38987d2840b0ab41558205050d28661998a1904dd288e1b083a094431fdc50fc84d10051dde4268776943b007c12a80df0665286e0078019045d28660918a00942f06340c3808102c2057c50ac00b01361bf442387289427002c3818700942320a43fe47958e2e1e52507c5470875283642487cc9417150c21d4a0981ca0c72503c00b086a1c0441a87b4940b212441c47758e4e21143ba4a03843e0c5a500c2170446007a4ffc609049209d24fec317063227ee11180f7003d12ae255868d096527e623985370ae927de29785510add27d627484ff116927ce4de84e9137d27c61e984b693df24bc274893093db27ac4ed85e313b927ae2f685dd13c127a649985ed126d279e434833910e1) (q (ReplayFast.packedGroup 6 0x258c4d5888b12fa29a419c80af0f9a24c44fe870d048a0d4c3c7832d06d60e5a581cb030dda2c264ab887115912c0e445897d15912bf64bb888315912bde02880b100ae02d405c8111011e014c04688cd10be233c53788d514d21f3438687ef15ee2c0c19c8afc9607234c42f88cd0222008400180010236231439d86ff0e8e05a429188d90a2a05540ab80f703be280400f80af15d20904163826e95ef217c4668af715fb2b944644af78dc22382577c96f10f62b261b489fc8ae312042c245238a4a148c2b84ac5919229dc46c4a698d4229a254ec48b0a2a1612534c08f00a60234012802900060004567811d0e761bfc3a381690a4e148c2584a6784ea080c13b484b848a02ba3b8c2f104e90406080854909751d3628a81e702ad1d0610c8272896718cc3a0408f80aa014c047889f00ae23bc08880b9016a009401480510e9a29bc53988f50a6a13cc350877109651da61158a9c8e9b00840288029004a02c402a80b50222023c02b88ef00a6227c43188f311da02e453788f515a61c4e47c851502aa055c07b81df003e1c4c05747418552238a389c33911ca092c19942a984362a520a5c8490e91023e3a0805700a6024404680270052001c00180010e26052c456808f0bb2184c3058611117a22ec15488b88b6708941e986390b651d0e1b3870b8c7a1b2a047c0530296023c010885b11561c4c0ad811100a229145778273063603f400f8241098b0ce4451444786ce0c221a3c2f71589023e029814b11661a8404784dd004a00a402b88ad016a02e43898ad3116e142445a8495095e1f3c387876f0e961f2c38c884b0d521d0405b80b101220234013802300a2000c00083470916200c450835b054a0a6c378818d0c52111c33e8a670c8e1bfc39d811b117e1b841ba86d4868f1a8400180010672046c4518743098a1c2c3d3416b86ae2292047c05302961c4c047835306b6280c450408f8296014c0148025016a02e438988b315a622dc3508057115a0e3c3a08171016e02c4048808f011a009c0118051000a000c00083390236228c39d873f0dfe1c143a387690f461314245880311421bc4564852b031a1d343a48a690e1a05ac3c78347117e1b841cb4ac98afa16140d881f49007087c17b8276898b0e3c08888bd0dd61314196827304ea0b1c10f8308898b001c000824911761a9c2f188bf0c9a19d441088250e321c3c401883b0b8a1aec26283ea95571b8445f4aa5849209ca54cc4dd0a2a14344df8acd139127ee4ee8aff13c10aa637586a70b0e1a7c2d087f70ff21c6438688031072170c35d84c5023a0fac39f881b0f45052e0a585d90e82044402b802700520144154804d10f629b4309860b15e22bf2154c71302b6044405c80b500ae02c4012802900a20084154896f13222a844c98ad3132e15ec54c890b06ce27f22bdc15702aa077c07b80af003e280457b42a98e26056c08880b9016a00940148051004229bc1548515160e2b24199824115490aa60288111029618445788a6f0c16184c2ec8713017202d40588027004a00a4010815702aa03dc4fd821f05522aac1da83b712ee124c4c4898508421bac3538aff0af61fe426a870d12f620e427186ba955729bc0ab815501ee087c00f8ab115560e3c0b881f9035e2ba4564caaf15a62c12154c9af13020aa400f8aab83be2b2405749fb8296184430586130e2602dc013802900462aac4c08909131227ec4c24aab822201440ab80230052009401380b5016e02e4389814b0c26182c3088a6f1556077c0aa80f70162008400f8a01156202bc57bc23f04de0b0c1034ab1886e119c23483e508412aae1548af715a62aac1ad8ab095ef24544eb89d513f70d6c54342a9960627020a5c713022202e405a8057004a00a40288021029621dc026804f10f629b4537888315aa2b4c28a888a82971c4c0ad8111017202d402b80b1004a00a40288021029625bc4fd84dd1542264c56986a11532265c485850b043e265413b86a9092a0bdc15484af133a26643e686eb0bda1c34553c8390d752a860838a4515de0c6a54cc71306b6137402b80b9016e02d4029808d004e009401480230006000456986a1132e142c4ca8495095e1f3c387874b0ede063414d853914ce1bfc39d8339023527ee4c8896f02ae055407b8107003e28044c9827315a608fc584899682971c4c3a08111017202d40588027004a00a4028802113f6052a510c3f109b127ee537821f04e609dc17b8a2109ba145428682a915e227ec19c8aa1137e275c4e486eb0bda1aa424a8a990d752a863768ad3138a26f449685ed0d52092435d89c3107e284457f4a21843e09dc5378a21055227ea0a5c7130e82056c08880b9016a02c40138025005201440108aa114de288428a8b07154e09cc57b814b029e03dc00f8241160b0ce4496414b82960c6a57bc31b160a03dc120801e944316445378af702ae055407b8af91402007c139823f14422c260ef80ae94431a7c2c8801f15aa090412183e716122b4c4e186a714412c2634f893113aa1aac510c5dd0b0e2bfc51085c2960f25dc569897c960b2b4c557c33912612a863898111017202d4058802500520144010838f14de2a844fd8a6d044a0b1457a830893f726bc4e08ad313a614540ab815503be27ec05782c504e52a8613a8277155e080c112851515422c0e56989d29603) (ReplayFast.packedGroup 6 0x4ac26c41b3877e17bc2d140e181c206ca54cc53514fd2a462d08697095d29fe2788a7e950f0efc5664a7f877e12aa53cc36b065d29de35389e294e718442d64a6982560cc2532c6050b5928be17f86869417184c3434571941607c428a85709457090419747b787b216c2382c4350e0a1eda4bbc2310b8524fe1e68505096d06ce0d9816e8f9f1f3c113893e8f630ce41a087b0927f09cc2d685af08aa00d41ef48d383be28ba436c33b06861ec649c88bf0e4b04ac19940b98172114c21d408588e611ec21a80850f622114392482b909a1f5a3c4c72d10361e22411c22704e51fee0d880cb015d1f3e11383dd0b5d1e8e09484d68edf18e446d474d824e02ba3a4c8d3119a10ea389c2f1015d1bfe03583d508491bee18182f3015d1a5637d87b10869129634e84a50b3515ee0958a208a4719342ab86d889271a7c2c3859c830b11ec33b416b87ee182c1f940b98d9618ec21d40b58c3a18842cd408f836e159202bc4950991015620280b90805014e34d84ae804f1a5436b4025907a1f3a010c1f115e5000602a800100a6227c001805500a6000444f805711de023c08880b5004a00a40118051118200841c78a7314de009a010c0550002230401088e8804f061447a402180420154000886311da014c44f805711de23cc0478111016a02c401280290046014453788f5030a1c4a000c053000201440118029004a009c0588057016a02dc05c816b114e216c45588ad06c2149c18b8a45113a087c11288b3114222e43508a7915861764309860b0ff222f445d870d117e18cc41186dd047f1934338416b80a6000411f87a302d62272175c7b3086908fe0008053004a008c04780b5047e060c564423f80a6000455587490e1a1e3c0298001016a02dc088839706720dac19888a28003023c08880b7016a015402b80b1004e0094014802300a20084000823f01fe053c0f28b08847f2b9c537823f05d6217c438888314ee061444542eb86a629bc17585230dfe06163508abf0a6a0612175c2eb12c625f457242eb86a6145424989fc847f29bc11f885f10e2220c3a68a77111508fe537823f155a25dc572423f94de1a8411f82eb0af61d3437fc8c9119a2b922bdcac515322ae40c142eb94de124c0ab8155105603dc500801f0af61d3446482eb145515ee2498ae512c508fe53785690a2a29dc562849302ae0554415818303be03dc3a580af1402007c387823f0ff629fc1398aff0c16259a000c08f022202e405a805701620094014802300a20084000896f10f62b84001887b12de0e3c46781830e961c3c3e7857b1326041c550814f02aa06ac28881f88af721ec4c8896f0d422b4c5678997132a142c2bd400180060002291c97713f9001e112831a800703fc1b48318800301440888a6f017202d401280290a461454001800106a629a41a98b0713f9000e42f888315a6222a000c5230a1a145426e8051022229bc04780b9016e02d40298091011a009c01280290046001c001800110da233446a88d911ae1a843768acf0f9a1f3c19c870d0e1e27f408d87ef0ede0d9c39d85730aea231c46186ff0a3e14cc14d87b314c921b6286851509ba060c3a4874b0e1a1c3c3f787cf10da26fc4de86ed0ae6155c4e3486d8d422b4c54c45238a4624fc42f835710d924fe1a9893f14d323344fe493f86a60d5c49f89fc8a4701440888a6f011e02d401380250052008c010852310ee0134027885f110629b40c186a1111e2b543a5860b0e1e224c3fd8afe8a470084028811114de20ac0aa80f702ae023c05b80b501620094011852311aa25dc548801f14d21bb437589bf138a077c30980af047e09ca534c1830e921c343c7839706720dac574892c8a470084028811114de20ac04780b9016e02d40588027004a00a40118522905725cc415452382aa03dc0ab8523119a280400f82eb015e06bc57489fb86722312175c23f14da09bc13988db05d60bc430588c311be2a1c46e45238d42055407b815703062b4c3a4874b0e1a1c3c3c787fb13f60e5c291833906d624fc575891e93f71bac3708a691402007c4fd80af03be27624fdc23f14da09bc13982f10c1627ea291c1830e921c343c7839706720dac1b889d902ae077c057852312712bc62ec86ba9563259431c89688927255c53b849294d32be4309898890571d843088ab089272be43098492830b2ae40c2474d8d4220aa3a3c5570dad148e122832c83b303fc18c408f8222015402b805300a2023c0ec88ed11e623bc460889f0e8e148c36d86ed11f214540f38af08e8f03fc47481e5029d148e02880550222076402b88ef00a6227c04788c1017202d4046800300020ce4537874d023623d447c873b0dfe29a43a387cd02d21c343f7852295e315142c2848108752bbe1b4831c83b3014c0ec808f15931e8c44e4a7181f60c623d1c85b1156149e1b48319062e03ec50041d980ae2bdc577811100a22bdc07f814f03ca076418f833913ce255c56441d9961604440288af701fe05542868a6f0052009c058805700aa02d405c808f029e07940f38b0309ba07640298091011a001c001800102361cec39f86ff0e0a1d1c3d181690a4e149429187ed0fde1c6438687d70f9a1fe45348a89137a24b435484c7048a0fb45368a7115e22bfa585c11100a202c405a80b715ee03fc0a781e503ce2c0c53781d9137e))) (q (q (ReplayFast.packedGroup 6 0x1e06426878095b7032c56d4b33825e0cc2598c8390bd21aea516c84d14591ece21a86590f66211c40b4b2f948e20da596c4e309f222d2155c45708b20aaa578c83915e12cae09584d4965301d40ac444d889a115c3414b278d4e178c35d4b2587e2259a591c55f0aba2972590c4a709512c7e2b683fb098d2c76443854f09a92c6e04d81d70e4e21143a84b198142027c1c6481b88d6119c2c147898f12026a396c81b0e592c5e27984f9116d0ab610482ac962b13cc27189c892a7252c4a9855712910f961da83e496270dac1d244a78d2e129c2d04b11824a135a587c49509592c36072815290970cc4197812710952c2e091814e96130dac583c6470da929de3528a76960701d40ab4af787460ea40dc8ae295e70e241c380ae95d72bac2ff85e911f92bae47785eb13352ba617e8ae295cf0cac1374ae58256055a570c6bb09962b5e4158836958f01d45634ad388da119c3424ad1892a132a411c06d10452b362a784d695970c042a8c07304e9126e24d8551098d1be642286f900152b263548ac58bda1aea41ec07504e920ee35d8675104b20ec41e88248e3f20d438f4ac3818e00c40a4807895730d8418a47bb8f7610d2556c1c7138d2aae23c8406948b0ccc19882cf15ad28ee24a84e1077e12bc576859a943b01d42124a0f877e2aaa500c54f09b527f612081348eeb0fa42e142f985f20bb405742e985d21dd404d47f9839215d227ec4fd0d211d1624286bd137626340e389c7141e10ec44d83d90b6212fc07e8a3a8e2f1c5c3a247298e52026a242c7f9117e26340e389c71136121452286c4890b1fe445f8361090922661f4886d8b0e16fa3fcc9bb131a071c4e38a0f0876041c25f845515a20d844b5833f1202071c4e3810706362ae419c89388faf041c18c47cd86d2042c18c4485868225aa0e3c1c712021214388470d844a29ca161c2c30509071e242896b038e267c44d898d06720d0449c88bf157201d418d80f70206007c1208333065e09bc09382c7071515c6124832e890b226c4c683610ae224044fe88bf158a0d842b889010632263444d83171402037c10f891d1502277c351820913fa22fc0e3899f137610ec551833306620924131825f0712278c33080af090a13e42ee86a70f9a1b6c37986bb13ca20e4319870d0ff2124a3e6c6a70bba0ea434281f313ca276437486330e331aec50284928e03006406f8a1d06660b3c198457186c20c5c18c803901ca1c044ef85f50d46071c4cf898d137610ec44d833b068624e445f80ff01ee238400f820310da0ccc19789d10222049c0a18141070e1aa42718495015e12142b889d90a6a12b43e587cd0e321c343eb883909961aec1f386db0dd2108405c89e48ae31bd42b8444f889e1134365482f952e12b23d8c36b07451c061b08700894b0ccc06f8318838f226c4c684a513be071c35f83171596089445f86c5868624020e3c98d137610ec25289df0c7e13dc3d8835306c20da4362836712d6238448e81c70ffb0cfc480470f8c0216b20e3c6a1044a16b42d8831b0bb2181430783b9089603944f189e50d4e1bac17086bb107220ec386870f0f9a1e4455f8acf13b227440e38339072e24e41a0836b066204ac45f41c7837e071c2c2850b117d1ec64c689bb087612944ef863f0d96114c2d8822512021c0644d898d15960d0c45f44a58be61292348c4770ae9129634883bf07f226ec44d898d09ee1294480833b06860cfc49c88bf12d60d8418b83190412039401c80f7155a007c38682030fb221b419989d107e6044435484950ba6132c1f489e28a4f04bc19944a589ee0efc351898d137610ec21e889b131622644dc852711c21ec441b88390e321c3441787cd0ff21c04104831b152a039448e84af0956085410786930d2e1a6c24b84990ffa12923d8c98d1136149c47084f7077e1a8c1fc84a3137610ec21e898b113226e43d8896b06c22b9418c8317117e0824500833d0e02037c49c870d06662a8c40282310492097c4f183f50d4e161c2e186bb07d21b6c4e883a909b2289428e47b1913626341a08339117e24e44fe8ab906362b0c08180f70d4e1aa400f89e313a2090c3d84ab9913626344fe852706262804091833101c628660da816c8d230efc1fc889b131a13dc55c836112d61a4419f890104da09ac1318341067222fc50c89388d230efc27b83f90d220c6a381c20906351c063fc87cd0d462ab42d080f301d61a5c2c4858b001612a438085310e061ed63da843495730c64348c89b131a1a4455c83131402098c4fe80df117e0ccc562c33d12712ae63488ab90e1a20e418b85d906c225ac56186a70d561aa44f1893913a209243d84ac386c225ac1b386c50d860da43518591094626344dd843b11361aec1a083390dd61bb445f893913ca276408180f7090e0f8c00f845d04820224197809f01420e2a55cc0e50bb21a8c4c689bb087610f44c5889913721f343fc8831155a12bc25586930d2e1a6c24b8499094a0c5c1b3891d042a083c3fec62f140d1a462ec85911202186c348831706c21c4619f896a8d2326344dd843b0c760394351889b04120c4c01c8aad0e1a20e455c87d10e221ff42d086910d760cec1a1833f0db624e445f896b01ee007c1018333024e04fc37d83a8957312bc25586930a561aec36d86ca955b1a8c3e687f915212aae2c3859a9543) (ReplayFast.packedGroup 6 0x23225d5c5550add211622f84650ce91a563dd869500161e64187884507952ea622f84630ae5110e2568443095d14ee38287e70a752e9e37a86f313ad2e961018332830306042564529892e058c2988b9f0a512e8e1d883ad095d2e864d486f113692e7e24b851f0959068624b852d0aa614a20cfc19f03421b5a5cec46508c61b4a5cdc3b1076628b25bdc55b16f52d1e33b867308e62d1a5ccc37d172f194436a4b959702168c1e182ea971723cc5c54b9384520c525c8c0e501de0c641b488c0971f18c43da4b8d86e21b5a5c5c013003a006c3f44b8986e22d125c3c36316dd2e161c486fa9707193435686d2970318ac2c4859c96ff125c29684ac96fb192c315867296f70dfc36b4b79879e180c2d54087810e08125bbc64d168a2dd652a8672832f0b4c32f416f82de065c0874835802620d25b9c11106652dc60b0834e96df0ea41d1838905f12dae4ea8b6b13992db6197836b168926364ae898c96d712545aa4b69948e2d125b3c37706f21c225b2c47d0d2a1f025b1c4050b422b743d54b61900216825afc63b16ad2d7601c822e96b70dc43a34b59842216725abc92b003a004c00d881495bf2b7c3394b5589ea03bc29a84ac96a70cc419982cf04a92d462e685d3169f0b4432f4b4d8da628d42634b4b8a9e11bc2c04b4988f211c459c4b478c960baa3a3c6af0e8d2d16356864d0da92d0e44e80fb104d2d0638487a107d92cfe2c385c2924b004c492470b86c61c2a59cc5530ab6297258fc27d0b1e1caa16dc2db00fe0a9258ac90f123618ec4b9c01312e52a3e00d8808942b1264256498d803a006c0098812931318cc0d949858136207432c498184360c5a4bec47314b925ee2fb8b3892e7006c00e87e492e3082418b496f841228224abc01d0036209a492c01d00362a0a41ac01d1069242614087b291db09e450a48cd8f961fb42558575077211bc21448ab85ba19da445c461144e0fba441c2e10ced21fe43f88c306aa231a1efc5af0b5a11541ef487f86ae0d6c482487784fa0d22060c07f08f2030243ac2f5073d21ce4d584ff1161213642689aa90bf27d44e484ef116d213627489a69093115c22a84be908f162451648458b1628b241ac01b106120ce1da84be8e030054380401f912e007a414c88b1051209e42d8826902b21a440a481390e2204a418c883151d20464438810901f224c407480d90be2032404c88f10111fd644d87f48fd3218c3f447e590ca1f923f1c87b0fc505ae234816a887721fc21d47df90fa1f7a3c5c03f0f150ede02783b6875721d41d543f788d20fda1f9c46907e50fd623483f48fc321fc3f043ef88c20fba1f6c46107d90fae23083ea87df0ebc1f743ed875e0fb21f5c3af07d510ee43b843a803b007421d4013802610ea00dc01b0875007e4c4801e905325f400f48279156007a40ac925003d204e4ab801e902325ec00f480f930a007a406c8cd003d20264c0801e8feb263400f47e991da007a3f2c909003d1f8e4b7801e8fc325cc00f47df92e2007a3c5c873003d0ede1db801e87570eac00f44398872007a1dac3b5003d002e3c5800a8ecb1e2c3b247398f161ce2391c78b0e4510d63f4843481371fa404d47218fd21c823d2c7e90f49128641a84a08ebf20d43af473d906a1cf239bc8350e6d1e8641a87a085d7211c17546fd908e1bf23e4c8470fc91e6e423879a8e2b211438a479d908a20523adc8450eb51e5e422879c84031e5c100402f8f2e00ba3b3c7970ecd1dce3cb87728f7321243dc475590921d5206ec84901b91e0e424878281831fd406047c78fea1f7a3d7c7f50f5d1d5e41487568e5f20a4397472790521c9a3dfc829104d1ef641488088f5b20a43d64759909a1d62294c84d0a511cae426872a8d3b20cc34e47b990621a72313c8110c4d1d6640686268eaf204c3134755901e189a294c7e10a511cd63f1852889431f1c25047338f921282224c7bd08911cbe3df8448886b1ee421a42018eb20802395c75504011c9e3ab820081bb1cd406e40c18e66030204dc72f01351c56393809a8e131cac04d402f8e2a00ba005c7090015285e1ac8a1695f3139c58f4af780962bda380c01b0e01021622f80848f9f004c3e74a918d462a423d9c4650f6528ee3518a3a81730ed405c4ad595f22b52514c0411451129e34684a683671a8c0d94ac98d3e2b22291c6e30a452afe3508abe9597184c565478983e21e2237fc5130dfd124e2ee849282d70edc0b54acf8d422b3a536c07514d92bfe34f8afe8477011411d411b8086046a11ec045047912861d884a08cb7119432d447d88be11f21e5c3ad0795196623286588ac3118c2b043c9875a0f22032c04100c9018e020806287df011c1f743ed808e0fb21f5c04707d511fe22f847e823f010c08f411d808604723fdc46b0ff50f7e1da83de80f7012403d4077809201da03cc04900f1124623384908273012c09c4133809604ca09bc04b026d0956026825484a701341294257809a095a4f9cb1513e51596235856487c30ed41f043e3876a0f8a32fc46d0cbd159e235856687ef0edc1fb43f3876e0fca330c46d0cc10fd61db83f495870124561408f88d6023a59ec64d1677161c2e04a9d87e2173250ec3f114391cb6396809a8f131bdc54e43858f120e1237ec6fd00152ce61df8404966f17d42fd89dc966b0d2c3c3c7970f0d)) (q (ReplayFast.packedGroup 6 0x23da064c271019209ca113c22704320edc2e94a5794ae15b2571c3e90d5e139c2ab8ae30d2e2d32535c6f314d531de37486dd13b1175630583f10ba931d616582cf040d31ce05580ad071931c61ac834a98df12bc636c6970b3531ae29785530add31a6091833298cf11dc2b64bd38b122f4a632c64d0b810bbe17e82ef15e602bc19ac1270669318e095850709b12b063058ac098c31b7c2424c5f8a5e154c2b646f98df21e641e44c5d824e055a62dc159035a0552159c2b70566170262cc6010b55315e1df8ace98ab08946034c5383ca0ea2628c65314b9313e36b8a610add2dd65ba86d4989b213c56e859a989720ac5684c498f7a1f421bcc37706f22972623c3b9097d3116328864b14b9310e018803904e5310601a803d04e530fe23b85e503d130f6169838a983f307c3f740d581aa046a57cc7f315f212a261dc4d706660b3c0de838a90db176c356864d10d92cf62ed8b3c98730b3c1c548998d5e193444c4c379826133261ac4770ae530ce0818a8298632c044824a37865e0ccc1b58111146e1b62617c249066530b65598a829857041c25d4a5794ae12a2614c495098d2e3e3158b8e904319d45b48820984f0ef42014c25900e21445a24c23897a12ec2a383e092fb11ec4be42c98d0e19f4164866097d7174c1018bea984318cc3394c1f941a12b260ec5570ad92f9652386d295c716fc11fc80710a22fca0f4c6e3047d076e0f48be515e6076c57183a083d307a460dc2fd0751306629a87d9892a12b42638a0d0fb12bb62cd8aed095130360d885668f6f1edc60686a1128e305e07e810d1505305610e83168f6f1a7c350894d128e08743db492586c22a023dbc94518121edc49240b98c7202e42d54c138f8e202a5a9c12316a5304611182171505303e4a28924981325146044c0d8d3e2534527893b067e001c4734c0b844a0c52604c63f1249301e3078af48bef1a8c1df85f714fe2bb42d1471386021c4a602c039021d300e1dc8420980308c453c4bff87d61e843da4a278b8216fc11a8a2707d52ff60d6813297f7122c2144bf9896e12ec01d83e08e9b2bcc197833104a21d325efc62f17bd2fde1e4879b0e392fd63698a550ce12fce35785570da52fc627884ab16fe0eec52e4bef85f60d741d44bed86be0c625f5c5d30b9a0b441294be98b361a5c2544a6394c615b25f3c22d0fc92f8646e810917c12c3e4628109102913962728b0e8c4318845164be595e60e8a5a5c3a307520dac16a8b4a97c7058c0d04be191ba03ec4074bdf8b122d625eecb2f0dad06760ce81a70add2f6e187858b0f712f6618884990f712f5e2c4859a97ab08c41974bd38f6a162c5094bd190ba232c52e4b9785d62edc5cb8a5c979f181c5e6c24f0b9d2a6e1158a9a97972b7450683c704262a425c8c37b0da9195632a86d49453192c36a48d991b203ec084882892af117c231856c8f630ec41d684a883a3162c4ab411f935a25fc4468a5c8187030c473889f023e0d04474836103a21cf436588ff0bda2e2c31f88fa83a31bcc47f85f90bda178c47788fb11fa1af45bc8b8a823f23d4350889f09f2047c1a088e90e7a121447f86a503a21aea39ec3610d9618ec5c541d1906e291c5cc883f0f7e23ac43088f106c21b2c3148b8b087a113c32188e30f621b5c36a854f0c96160447c855316722dec1718b46823f23d4350889f09f221844788341067a23a41b086f50de6240447c88ff17221a9435d8837108620e44208a470e9e1c5c5068add0fe62e645bd8b7f023e07440e487291796230208fc8e506320c5c01c88f311ea218c08f80b108f62bcc2ba8535118203ec5cf87e8823f23d45bf83190072082444f88eb10c223c438487290e7a2e545e588fb1182043c1158b550a6a034c47184950aea047c50b8477027a00145144bcb91d623c418c831701f6042410487e9172a087447d4bc98c9216fa5c2c3a9170a0e8a5cacb81172a18c417540c381862f1e1a188b2906b18ec070416f8c8603864d18834818703841a18bc71162216c365833f0676229c45183a907462e1c18c838915e60c5c0618751007218fc117801902dd1d4645880130ea12f1e19f8bc586c2229a5e1c3b90b612a3e5de8a8e9783263431d8968977f18f43218bb0977b18e431f8bb1936e00740098bb0951f27744d7863b003a004c5474bbb8d52015a3b7c76f11bd2d2e33b8b4b0dad03860708bb9868622925dbc38307021ca25dac55b0dad255e106859c81c31a841a188bf0d4a0cfc45386f50de62c5c45b88bd0bf61aec41b8839148e283419d88a306c20c6418b80e500722dfc07081710a6a043c256801901be125445a833106660dac1c386d704aa153c5dc47519162255a335c1cd0ae9038645383610dea22dc3528b170d421bcc45e85fb0d7620dc5238b7b173220fc3df88410fe61ebc4578859115222745da86d70daa2d143a3864b01c22d1c173866b0e2a2ce43a8853303ae15d2070c8b51176153c1b086f5176e2ecc0ca80e11773136c26b83f10a392ede31488bb0de622f437a88b7116222bc42c88a9003a10f43da8b390f420fbc15488a10c6622e410e85b116f20ee402a88ac968f19dc5a3847b0e512ed61b5837b11460c6418b8bb3173f080c197453b973e12b4221853a976703ec08488269763006c00f4baf84120c725cdcb9b0616248a5d6c36106d2) (ReplayFast.packedGroup 6 0x10de18b831915b2088c67b426d93560b541a989bb12ba02b4055843706720d0449588b106d225141c5874906e2073c1cb878d148e2d6c53489a6814700844db80ad0156119c2368679071e028c3788683067e0ce41a088f3125622c4135831b01ee040c3f0838b1455028e4db8679014626bc307833f11e5028e4db86790bee26ac376838f0bb210dc19f8339068223cc49588b10c261d844c886bb1072283405180e501fe041c3a48a991345028e05580a306320c6c1b48217044609b40fc8b0b0fc1243e0ea87308cf300844db846708da257433c88f305fe243a33cc67912b928ee234846d0bad243e3798682909b0d8418b8c05063119e619d8343125619e4458476188d211ac26e8d028cf703fc5f64679804226dc21b86f306c21b2c18b8ab3063200e43f080ff020e080c2a683330286206a010cbbd15a6008468345f78d4a26ea010c9af136e1d8433c867b0bb233f45698629162a084442689b30c0e264421b834311620d8418c802101ca03fc08389ab0e92268c29a85f6909b26ec352821108d211ac2c3849315ba20e41a18a3b1162243c35d83610632213426e83a9027e1352553c33b1255243e35d834309ba34123b0ccfd15a626dc5de8d090de631844d785f50c52119c236868505f6243c1088b5d13661a9c249876115ba342c5534b5d84b211b419d892b179a0d8418b8b5d06311d864d785f508d21a9c2498add06760d0c41c892b11621aec3b08c63109931864d7862919e626cc2c38a3b8db617d41a188b106c20c640728107134628ec63089aa9477206c28a850b132228ec4d34d0b88ce11ac26e87610a8215f2684cad31a0f0cfc4ae4d05903622c2681cb2b1099206e0f8881a9a0300e43f04cff89a6269a569cad311e533f634f8a8e95a71af45694c73820e0c6a569cc73136e119c2368ad312ba0bfc342826314f933ee09584da95a726dc6398ad304c633e6361831695a72b4c12f838f015a02ac18d838b067224ac120833101be1f840818341116133de07b87e099e711a423685cc98e726dc6398cf719e624aa67bcc73015a02ac67ac38b065d33ce19c895c98e71bcc17f86c315b2288c18b831918e6088c19980df0fc105360a6803100ed1d864d184dd09ee1d844c84ccb93b6332c4e94cf1966e23fa677c8250ce50a7e14f8c8e99db093c1974ceb91ea17d44e04ce98aba1b5a555c05f1555339e2a38b5699cb03a450a4adf8aa61b4c332856c853f193456f4085810a0a7a671c5f319c30efc27b8c6e99bf290c35d4cdd8dae0b04369481d8136207266dc37506e2247a66cccaf065e081c165838a990701bc0a74b978d622e5a11fc4df047d14ee5d1853a97ff0ebc5ff4695875a1a525cbcb9d172d2fc66418bf0968f1b8c5a3423f8dc608fa66bc6e3168914ee231853a972b1a8c5ca4c8d8d66335a5a4c463169131ee26f8c8c98df1a8c6374c4588ca31124bec45f12f92c8e2318b22969b1abc5a64b3988c62ce25ffc46317fd04b600a812c8df30eb437c4bd180220f7a522c8d117a103060e680c0904732ac52247cf90461f3a2bdc50d0af5089e302822693fb005c4fe48998bb6226239ec6f30e792c7e1878b1e8e03003c3804a0f8bbe283a3b0cc7b0ec1321e3588c8696b71b9c5ad4b898dca2e225ddc4e31775222e023888a962b2efc58a4c598c7231625d9c0ff17651c2e379870a92e7243c4b945c9809a17220b5c04f02d50fde02783f687eb013c1fa4c498a2a2fea5e4c4970932002c3d387bb07d62f2205cc3610171138606f8156895f161c351849507d213841df85c3189212ba66bc4e107d2125435185870bbe0efc2d087f70ffe20ac3d7828709961014257811100a23356072815499a7040c668c223063504e662d8138999f18bc32d4ccd87a612f2665c999197a272a664c5870bbe1672663c2491985331617e8c80882b136c20a84d6958309245604bff8aae154c5ff48238c22208a661c6050ba533062a38b8a997f0dac3a34135995604d21f9c04f07e50326064807904e530061b2854b0d95148e50f8a47190a30042914cbd8bca19343718ae29977088c18b4b3f8bbe2cfa4fec01913f91d661408758997304bc199833101c609140da838a996f04bc26d4cb588f207542ba4cb388f215ca3bac5df0b0e1dd2658c479081132be19981b9065d32b60de84da993719843424c4b8222312a324c8db0212326a313c6490502189a507c6a3141d32ae025804d06650c2613880c9061132a60728702994f09c40198274946f191c3578a36994b07f411d43778d5a0ddc32b86d4983f073c29a8c1e9947085c11187f49943042464b4c9f86f61d1a64ec209044a323c4e94c9b901203ec46d4c9986d6313a587c8c506d22c3a64bc22306292c3e4628a71062e0c6410b8b0e95eb089457a43e588aa0f9264ac96105c2244a11fc4950d66155c11f864d046228da649c96705c2246211fc6af047d324625d84b701fa0ed25dac6b1176e2ed43944c8f8b0e176c2ce4c1f983e15ba646c6af0aae20ac5238057064a1d1a59ec6ad1679322e2ab8c898a6a313a096caf3025a02ba11fc64d047e3212643c30b06f60ca2642c5870bb6170263dc43708ce11a463d841e825b04b41984c8387620eb42584c8180e609da63fc6e70e8d29662818a5898fb093c19945c98b920fd263dc03507c931e647a88f909be)))) (q (q (ReplayFast.packedGroup 6 0x23a44b186df1a36106c4b284170246050c18d821d045a204a20dc69f0bea1aea20bc333066231f4128838b1a6a0cc40d7833304a231f418c831b1a5a053c1b38417083a01ac20d822f18b2197c2e64d1b906e291c4158d2f12c625ac36f8cab1a3625842ab8cbf0222048c0a18bbb0636257c3a3836b065e26341278547087200f425f4cbf997e0cc268dc12b0a1a0ccc63e82511a3634d607b8103102534be6978d31867e23e2697c7fd1a62000c69a86ed09ba34bc088833f11ee2304473855716b6073c1b88a3510aa23d43e387f30a261334264857311de1a341ff86ba9a5f1bb426e8333066231f4128836b067e23dc4608557039e313c29a88f50a2634ba69acd311a6934de2ab8bba9a6b20dc523833f11ee34ce5ad88e69a6304ac199825118fa14346984d1b9a360cc2698c12b1a5f0cc41c58d2d01ee040c19f87e89a5b346418d4d2b96b62532694ca7912c1330e4ac83f30be6330c4b24a79948e092453c8746996707346594d278e7e337439641c18382072c38447a58f4a1d8a692c56f015614b41754d238aae30a25a0c46116813486021804715a2221268fc8d716b6231a68ec837148e2d6a590c3bf15ba28345908a7e9a370c6c1c58d19813e06bc0a7803300f5345e54a82290436345618c80f7106128d62ab8747146a015a689c2490c12174a633c6e318cd2be624a884f10aa28343e38af89a2305140f1470f8c721c3a0f1c1e30bed023e09780e3011e32da687c31b0446308a234c12f08d2038a686c249042e3362685c033007a108a4d9c0191365342667989689a0f101402a80629a0b151c3a84d0384920cb2177c24905dd0c0e18186869a03159426d4cff81ca053a67ec1ed03ba02ba01ac4bd006a308a67dc12502a90406283810099ef004c00d801d101133ce38989fe977b093c2e9474184821d025c3c0a103f12e165c284df09e226525c2c9bd09ce264a5b7c071015d2c5645f86b1114505ae2eb816b0b9d2bde1b281da95e71a9c35489cc881712ec20584be95d3151c5124adb95b627742f9899c95b717e42f68998954f09140574a598026006c00e8810944b006c009801d10510f7623e856c87b30f741ec89f1887626ee00d801d076926ce1278134935f0f5425c49ab803a1f8a4d3c5ff0bf626724d1c63b090619f24c8c3f509a52576025804d06591a463778690928b08c4495c36b065923ce2a3898c91a71fac2b0402180422ba205cc02101710bbe01082ee825b008409641db8042076a458c02116dd1d36010874c8e270084389487380422e12425c021170d004e01080128037008400d42f980420be200ec0210039208e0108af29037008456d47cf80422bda37dc021109517de01088228a93008437d446d8042234a235c021144902be01080ae88d3023c26b44418c0a1102233c4b7007612ea220c2270f9e032221bc39d0661060628289f0815b17c42ce40ab8ade11042b940a38a92151c3a440218bee008405580a313461a8405689ab0dd213cc35d8b27030102b601080ad0bc606062f689b308da26ba056c0a313461a840558021015a22c427c8180815b028c4d186a101560084056899109ee060647986ba815b028c4d186a10156008428a80ad1036257437583390d7624ac2718aa6815b028c4d186a101561b6c37a86bb12ba138c19c89a7162a24aa051c0ad0a82251437a895d014626442878341185622c2051c0ad0a820084233846b0bf2028c26e850109da15fc45889a7030204fc52c40a3815a251437a895d0db602ac05186bb0d3e0d044d78679116102b601089ab0dd202b44588873086e26ea056c0ad08d211ac67f802113561ba405580a309d22ef2056c02113561ba405580a309ba02b44588507134e2ef65648679135d02b605689bb934e0d0419e895d177a24aa056c4dd004226ac37480ac928b0084233846b0a8215f426e85110a0622c44d3843711e71b744dd4437804202b605580a315920d044d7892512b902ae21b895d01560ce449540ab906e291c4dd894512ba008405680ab17120e2c47989b2990b0ee421147578c961d5a21bc437137528ee23d866a886f10dc1b58837148e028c01080ad01561b741c68b451366092451d4bed807a0f825dec0a306c22b64234846b196e0c6468083168f4f002c3d3487583ca21d221bcbbd01462fb41b0843698c3088c3f04bed92560cf44584bbd906e287c01089bb11e626cc326832f046232144d78925014523ce2b880a288db028c234846d0c0a1732051c0a311e52d761f484c6954f2c544d3418188d211ac26d40a3954e0cfc4ae836113762d745de89a7030226ac051836b06620cbc09183170632080c680418196ba26ec35280210dba0602051c6a500421b742fd84e90e8e214452180a30d752ef6234846b19f52d761a188b081472b2435089af0146268a0c0c33f12ba00842fd846708d61bd440d81f109ba144428585811346269c29586a1092a1aec41c8a0d095a039418c417f82fe060258ac46908d62caa585ca4717052b4e072831a936f12542ab8c1e8fc3040c18a476186c20ea2395c58b0e5509b608884cc80430084350869f134626bc136895d06820cfc45888f30cf3041c003426d80421a7c4d786a113460d84051ca53182a0c5c11687e0804311b42338021136e028c33e86db0d021bcc378895d04da0cfc1a088f31162) (q (ReplayFast.packedGroup 6 0x26e44c584dd133e145c2f483e9020e0c6c104821f044a24744ef869f0b0e1aec41b88391056287c56e849b0eea16fc2d08493057e0ef4319862f05d6280640b865a9203278c4ec84dd0256141c28689c707ea267c37686a10bd21aec42087f3120223845008a4a943306d407149a9866206bc5c3838a911332f400f418799962772047c0d5030e023c0918143128a0c6a047c18701aa023c07b844582062adc414408f830e105c06a8963011e14344e48513137e125439c83f90dc222244d489d509ba0c6c104821f044a251448a89d301a6177435d88371072291c56e849315fe111431783c712960dc46748694928b085c1118828811f1b844ea84dd07ea265c2f4808f1392145c1f481070636085c11182251052274c071869f0d7620dc50f8b3f04620cb40018a18811f2adc04780f7020620a2047c08f19a220a2495c6fd0eba08ea0f1ca471289061e06a81870e0e078c091814306361f6e10b877f8446204a383c6a10d3e257c33c896483c7061c36f841712ce035426e87db12c2155c495851300ea257c24a81e301ca03dc07f81031192204c29a8241042e0d162568273141a2bc20f1c51312be125403a85570dbe096426e831f0276053c0df81e3119214d42b787ed0fde16e44158a0d177612b40d280eb068a046c383877e83c701d40f1492b92c213744ac85170bd20fa466f81070d760c6c41b8225143e259459f823112561b5a3edc6df082e259c26e850d06620fd44ac836b15551c360038964830f035420b81870222012c095812302861c3434f831b042e088c11288088e1b13743868513000629243ed895306351f6e2ab86e7177620ac3ed87ed10a2292c68f4a498ede0c6a4a9c217044620c23b7c21704462042386c6e709ba145c18d8217044608944088a4d0006155c35d8a4903371fcc42041878dce035420b84dd0336061c28980750e721c344e189cd0aae253c0f18b5b0ede237239cc0750d421a7c4e08611044a1d0418d80f7020620c2386c0d500ea144c20b819b07ee1b9c26e870d0aae26f44a9837115c6078c46b81cf0a6a0d5c53086bb0bba272c11287410e720c6a530c3710dce20dc4218841148e1e543f98b890daa0e5c2ba89cf0c8e0b5423782770d02108c111822507c91ce607b810310211c3603a85130dce137454586bb164e17740f187390e1a29844e289c1044a18e45394a618dce2e943b7ca6114951c363b7870d11b52e9624a86e71a3e2d6c60f894d01ca001a39cc6e70e72252465687ec83c703fc0f1814e95171b9c26e88371082291c3f980030e72347c5ad8a4b128d1ce64de8a4b11ad061e0cd86e701aa105c26e813b0a2e128c083831906360d4c1048217043e088c1128a4d00062e9454584630aa6155c4bc8995122620444e588d701a6038c34f81cf02b61aec42188390e9e2b7457f8cc907720ef41e0862f097e1eec295873901ea061a5d2c6e7139a276c34f86bb106e291c5ad894e9517105c06a819b0a2e041c18d8225149a1b9c26e8ba50d761a7c54589cb19be2d6c3db4ba581aa066c28b81070636089441b8a1f148e34441b58371065a25244a0894d04621dd2526ca4d133617cc4ed4a4d8bd21774545419b81aa105c283850d06660cc41fa8231059e2404500819a8567040c18d419b86d61b9c26e8a4d138626844408975132623542f481cf17ba1aec34586d7189e2e9442b885510a614dc29783530f2a1fcc3de8397071632cc2e082b3033631425eec6e717b9293637384dd149a322446e4a4d8d421b9c26e8d1110aa21443f98a430d7617a45264d118dce1b5a480c0ff120125164158a1f098e1a5c36b89450b85337e2f483e91a952926419880d0a562922656ca4717192bae66f885095c71b9c2ec86bb106e291c3098ae30aae254c5c489ce954f2574553832c95c717645ee86ba8b731fb43f8882b148e290c26386d90b721aea555c5e90d7620dc5238d40920304ac655833106663444167814f00de32b405740d581aa1c46388890081ab105c575896712c623a426e80d512be141c289810712c2256418d893b0caf17ac36f8ae30cae155c1f48d4b10de256c18f813b0e8e2dec1b58aab08361aec4b2868b0d1a08b410e84c710261f7409187bd12ee0cb2555c837108220ac3d784c7099a2aac24e8d3c81ab105c575896309ba1b7c4b388e90bd61a8435d88410fe620e45068837148e20ac437895b063e04ec00188c90a6a34bc4b08557092a2eec2b784ad033a03540e68d269a5f04ac286833306620fd41678d2e95d734c420b833f11fa1b9c26e8d4711ea141c28988f715d623bc2ab83e91a66352e42a88510f8e290c263868d0d75351e350833f0dce137400188c1039e14d46a388f70aae15bc3f68a471a65351e19f80031182073c43088eb11e2105c47e86e709ba04ac2868d4b06660cc457588ef06ce239c16786bb11c609541c58837108621040fd8d2d148e1d3c3f980e51a8d32260e78c88974b0c6418b80f70206041c0a18ba51061352e095833306620b3c12a8d4984060c5a6a3c377196a285a6a2c54b1449350e238856c9a83280436b4d3f875e0ec44bc8557098d34f6396873f023534ee69b89129a73010c02384cc96df01245b74d2f995a0e2a20bccab082e0924199832f195e04ac0a38cf3032e05aa68dccaf065e0e2c20ec2d302d5105e26e8d2f12d6) (ReplayFast.packedGroup 6 0x34a44b08caf106e155c24a86bb146e330c4b2807515923422113c15112c6257c27980d50e0e023c4b3822700ea25641fa86570dbe2b32113c08f01aa183c0a8896712c6257c27986df0e0e21c441783f712c2155c0f189590a462ac4543823f12d1054606a808f02a201240378069044e293412486fb195e1072034c07500d2041c18d8225184509a65b48836844f03540a8806f011e089c07b81231711089e04780d502a201d41fa8aa100a2089c13489d5137e265c4e489d30dc227cc34f85dd07d20efc35d84050f5a20fa134c07500de01a402486e704d21ce42ab8b850dce1a7c2dc89c303c6264a2dccb850dce1bec1b585b9101e2adc0888a348b7312542ab8b850dce16e40f1826d0006233a39ccc1f13b509a60348811156e0504524422780ea01a4112831b02820ccc13483de82a30354047860f095e054455582270c1628e4552821704460eda113c249195e33cc197860f044e29342578739137e265c4e4894513a6275c37089f304de2b2440d883902b2283407284448e73092452683f314721764197860f044e12bc3738b850e7229e441b86bb0e831a8434f89c08e732e144de89950ede272c351826f0d76206c41c8159141a039407f8a9911ad12be08381550636334c0258217076a12f20c3c60f084a2b54536874107ae01341da4151830e023c06a860f155620bc1fb8ab10a4605444eb89d518ee178c4f987390d7620dc523894a82a30fdc30786e71112155c274815115e2270c4f084af159105462ab86e7150e2b8c4e28739164e054441b4ae38dce1a8c11f89ed0d7620dc5238b5b12a12a1e4ee873914af2f7459345239562184c2918ad5044609da444c6e707ee0fe430789a5110a25e44e689bd139627cc39c85870bba000c52486bb11ae03940818837107221040e7853515aa204450f8a0d0fe612ac30981fb095a15d421f83c71792273a417c12b12822a8455b882e895f21043f9826d187511163518a86830f0fd404780d50c1e2a840c389d5137e265c4e486e113e617a435083e90d7620dc4158ad1022211140aa4187811e03541fa8aa11556183c3738b85095e22240c38c370aae2b8c4e1899b13c21a7c24a83bf08ee295c29a8c3b80062372571cae3132608fc4ce4c37939a17742c38c369113089418d81031112292e1208cd8895f2e14373860f095e148c13b8a67044608943b7880f10122b8c3f1460f81ee048c0aa45238e260c0409385f718b912be5c286e70bb2183c25789db139a270c4cd869f0aae0efc35d8837107220ac5068bbb159e044466a44af8c1e17645c286e7183e161c61b8557000612bc46789930d3e2e9413644af9496314407280f7095e044409385230e2630ea257c333156e08c4257883098a3316c0aa87130222048c2918c3b846209bc1048c8d12a5292e081822318b605543898111149609ba61bcb850dce26f44ca869f077e1aec41c8a0d15ba1684104800311ae2b4c54c4c1f970a27044e589990d422b32444c8110fc622244074b898bee054a4a5cb8912952f765978b82953f2a7c08283b683c717a41f481e2974b066c35d4227849218141138aa4883b10740574a37849228dc52043d380ea0f4c3088424970f01240aa4af193b61844212874107ae203a566c5e915992b8e34f85dd159b0fa42ab81e383c61aea558c0750c221d04213842507ae2bec0918157019a17da555c0a5014e0e2c4ae41e383c620da525c2310a4509b626f8a4a83c720ac13681e294b721445668b828caf2a844b045238eea139c1f48c3682a3193429140d582a20354047865711d2259c526896114b6257c0838a8b91e612ea52dc4950d4213cc36f8003119214d452d87cb106e12a435d841b077217642fd8965156216aa52dc5571056291c2648111197d2936095894109b231f44d4c0f7105f040c1db41a5834a132232bc6e701aa023c32b80e5067e23f407b80ff0206041c41788c111ea23dc63c86a1136d20be09584d918fa0eda32bc08f067e250447b84e9128223dc2ab86e70006239c4608371039e313c2958535097623d206ac0d502a323e419f896281ab035447485eb0dbe054432b896109d2039407f81071192257c29a86a1092a20bc35d4657811e26a20a8c0d50dbe23a42f5895512b6023c18f893b128225840a884e912be0c6c32b820912b233344b2841b10722b7452d8afe8b7b02ac4fb8a5c82a3155c36f813b09e61a8435d8837107221044158a470fe62dec6918bbb17e616f4088865317b2054c08d81bf1a4a1cea06ac0d5020e05424d4c12b18760cc20a8c0d50dce16d4047815100060c6c104833f11ce23dc460837116b6155c27481cf189e213c66f852b15ba23bc25c83b907a62bfc47d40d5949a03544f98a610dce000c4d440d5811e04ac26c80f702060ccc19883b7049603541c54a4d811e000c4a089f3149a298619f88f4949b1b9c4d4c33f11ce230447b8371039e322a4a0c12b081f05540a980c70bed054609584d907ea135c25e840f0aca06c40a84901817e15ca20bc837148e2d6c4a0434588de15d206ac1bd09ad023e047841701aa25ac48089d113c6276426e86ed149a144c03a89c70e7212544d480e501ee03fc0818ca311c21fd429a8241068926a606a808f1352048c651831a93530354047841713c625ac48089d90dda293403a814f000626a2526c9d113b2))) (q (q (ReplayFast.packedGroup 6 0x229214ac38f09460a52166c12f09ad0aae2a682058556116422682cd04091f0e1118217003d1f0628e89908e2b32bc389826e8cab1b9c2ad8c4e88fb11f43e187c105d6195438a42958682023c45b8b17067e0ce444f88a3153e27bc44e85350f8a039458088a10d421b9c557835306d20c4c44e81cf136e22d414a88bd05c20e5c3c687910f26291c52187f30daa1aec3348574852b22740728c0711720a5445d86090492310c293810e955f039435086e7062e2b641128a35176622e444e81cf06b626dc45a8527049222ec14ac5dd0d76210c41c87950e9e2b741cb818d052a124a54fc6e706320c6c4528369146a0dc444e81cf0a6a313c2ab8cb9116926de37389b6951718ec3654a35842e088c41349ef86d22b645d947c586e222921eec73116721f141ee48cd857a1702441cc450da51c8e39187c4905f0a540c147ef80fe060a3f0c3c309551ece2a587508efb297462285890ea91dee2a986d68ef313fc58b88b2823b316c389408f823a023c49c866b867225aa2decad91566328c3f087f4895f03dc18d4177956620a208ec11d12c6023c557411d905e0474257877f06a6041c0478921175a0d9c49d890706f60c2c545886f12aa256c26e85070a261b7c4b089590aae1d1c42b88550f0e1fcc63883491966057c0b18279050216f452e81771a8502d62f980b48bdf041c34844af823a20bc04785ef067219aa034c069095d1a4618d82251a1d19ae08386e7161e336c0e7866b125e27bc2ab8ab5189d19ae335807514de0494257466b820e12ec2958b0f039e336c373892709f6313c2a78b110b4631ca2f7c11d105e141c289808f09ba0ce4373892f124e155c587891f039e2d6c42a885119be1fcc5218935186a24dc2dd89330d3e2ac22ddc60915e911d63198b74878b0b84194c63316ed09a62f7863308ee220a08ec691159a09a436f8691105e2a7c35084f30efe2eb429a893b06f604742ab8a350e8e313c0888af9037e2c0c4ac411d8efe24ec185837b06ce241c5d6853506a613cc3508961023a20dc35d85d9078a256403a8475046216ec194811102ae05540df80e5119916ee1e289590bb214d4437895512b61de43be877b0f062144638834916f61b540b182790502191c2dd89650bda17743d9865901060f0c31b872e8b7708942dd8a9d12cd16ee5a28c0712d111d603a85d914da09cc4b286570bba2c921e2c5d90be617e44b28af512d104764b0830b06f60d4c27986a110de25544ad813b0eee1e045238be318e20d245bd86d502c209e413e828108ea1fbc3f88a0d14861aec2dd8c87023a1cec37e82eb01e60f1455f45bb8c8e08c42dd89670baa29044ac85f312c911d60b08b7b12c20dec29a84f310de25544ad813b15c6321c08e873b0e7e0bac39684750cd52b8e36a86470dae21c4437895512b609641188ae312b201d42ea8967168a25a4309827504e61c4c1898c5a95c714d427986a1169215d40e6817301362fc43b18a0d166208f2134c69104d22b3619c895e958f2b64559883112a61f82134c6df0d2220bc54f877f175a14d449d8ac706ce09a44834ac786f61a8426e86df0a2e258403a8557092a28d463d8c4f02221f2c0df8cff09591dfe56c8ab318c2204a134c6a109ba14344ac877f06a62eb429a893b06f60c2c1348965077e17cc35d883710721e045068add16420d24254828f18d909a628684dd044a001c07b810310262f4460385d90c0a25a435d826912cd1dfe3508a810efe259441c8ab18be61aea3bfca0d0d421dfc4648535150225942f98a9901ca2ebc590477f95b203fc538877f06292a7e19c86908d3b0a1c34e4a7f88ca118c36c4691811e2484496882f047e1a443878cdb09e61b9c58781cf0a6a247c6278557125e156c2a78357153e24cc53f83970f221e4c52187f30d7615d42ec85f30bba11bc4938ac7126929fe58885a30a6a073c27989291246219c16b82e105be1c543e08cd3102a0c6c0fd80e5142e1d2c0a580250fde2afc53f8575078611f254fccdb0dce2c3c0e7891f06ae089455883970f1a1e443c98a4714861fcc36a86bb0aea19a454f4691811e20bc348870f9602240a348c08f09e62484373892310ce20bc58781cf0a6a0d6c66d8c4f0aae24bc28689270d2224cc2f983bf0d7620dc42188391082291c3ca8add0fe61b541cb80b50aea0b5c5a44691961e0d6c0e78225159a0e5c3c8879314861fcc35d86910bd224dc3878934959b0894558c2e1153f301c49b45a3842e088c40a459f8b3e1a2c2d144e78aae139c6334a8795fe259a53cc4550c8919664be86590f66207c23a8730949b311436a4a49837e0e5a4a5c2a912962a5251bc1031725265e07b81030fd126164b78a7e8caf2b5401e84248427084c32b494b8452203a480c21d045a203a0bdc17b09511da63018768905f240441788e8921f18d46224901811e20bc444c33911c907160e2890e905f023c3d34523843a148a3d3c33f0676248239cc7a707d91c4610485a0817702ec480470788ca261232bc3c70b4116e6116821d0fd1148e1168814883b0efc57f423f8d4224b206acc23007a12f2047c08f047e089c06a44058256318c4a08ab7153d035606a8710847f03544e380d5038d05462378c0281ab023c06a8151044f01a430784ae82a305444b186df01aa1c1c438808f12be13cc1138a4d0492) (ReplayFast.packedGroup 6 0x238c10488e707160abc1698bcf11fe2b2425982e110860d6c3ca87870ee60e5c15281c102ea02045098311069516e628a846d02a605640938b6e823702cc1c783f9067e1e4408d83bb044a334c1f9831b01ee331c525880e82370fe41c788fd08260c6c08d86548827040c07b85b908261fa23c8c0b3071e1e441dd895d12db092468d495d89ee1a8444889b11306276c4e683bf0be6000c3c788dd107221fe5068add0e211e4627b833f0d4202cc43088eb11e223f447d83bf0be61e3c41c8a0d15ba000c460871111ee1cfe285812b128231f44cb47118d42125456784a901ca03cc07585390a620c6c5e987108237048c199811b0661104e1278cd882373464128838a817f014c37380b309460e3c2da80bf067e046c20983bb044a334c1fb831b0e7e145403a8611030d1cfe3508995136e138c23a44138d4216d4477841311ee138c39f847511fd1cfe3788639091618341644475968a2cbc593411b8166046c1dd84748e77082420087c30c66124a1ddc50b025625041dd8ab7135111d635085b501660e3c1fb800316021cec28a80750c1e1f144f68475092a138c35d8837108620e44158a470f2a28346908a7f0daa0ddc36b8b450ca615742af89870f86246c18d80e50886237c2228a5c88eb16d44e5895d1226193464a84748e771a844b6887913322654467890b0bba125427186bb106e210c41c8a470f2a283436a83770dae194c2228b230aff14e41e184a8888b0d6c0e5887e823702cc19f838f11de1e4c28a80031182104c08d88f688271454095894115560cc4199810301ee0b3c3f4846d0716080c0ab8563062e1e44209857e82371774478886111de1a8424a84e30d7620dc41c8a47141a1b5436b8b450ca6153c2ae88ff0de2122c2be852b08fa12a401680eb07861a5447340bf8b6a014c37380b307f20fd439d86a10bd21e3c27b8837108620e4420882b148e1e5450687af0776348408d822515020c6c1a980e5088a12540f183e90aba157c2218ba314fe02cc2b486d506ee194c52e853b03960e5c05f80b7080d11161128b45180e273a1ddc50b1541046e35085e90f1e20dc41584f7063e348439f81e30abe15741f484950d4217a43c78837105613dc2658a4714fe21043d7883915ba28344218795016615a436a83770ca60fa424a84f70d42334c08d831b01ca111429d411b89ee17a41048217083a25fc40480d30776046a222c49501ca03dc22284431012047c1548ad90396245c1a9887f85be0e5a39fc6a10bd21e3c41b882b09ee34845238a7f10722b744218795139625e40018b0110fe25242c383bf15fe283c46b891317b20854107829306ee284c0e083968e7716d41fc83f500a61b9c059838f0bd20cfc39d88f70a1628c239dc6a10f1e20dc41c8003118228e447d88410f5e2834523882b11e223ac43084f7063e12540f183e9099615742af8b6911fe18e4539831b0caa034c36a83770236194c1ddc73b0e7e0bac39683bb00a929ce07280f7159e19545e14a3995ba283447888eb10c213dc3508587077e2bfc5078209152a0c6c47188e701ca085410786370c5e14a45ec8a06946304ac59583330662158c61c49b78b2229d4518495d87ee273c3e2c61315191e4e19f88fa8f23142c595478f89ee1aea1e2c21d045a007a132c3af076616fa029c0b3071e0cfc44f8b011142014c45d8249065e0f1445e8265117208943028a4105a60c221e2c249195e0cbc55586f10c1233cc3898ca70716028403c848b0f250996124833302220994456860b14720f9c1f888b5165a2b2456b8ad084cb18cc2f686a109ee0efc35d8839141a2b746378ca91311014e19f889f078a22f40298c551171014e05983c5117a1bc419f889f1602228435086e7071e17742c38053115a184c24582650a122aac3c88231048209143c7842717f60f9c1dc85c3100a201c56e88510b3618a4583867c84cb02cc1e288bd0dce0cfc44f8b011142014c456848b0c26177437885b50d420e3c59683f70d7620dc41c8a1f15ba0994565879395560cbc6578713015e0b4c34242658c26161c11885c10c8e19f4342862904ca32142cd40538bba1a8427b83bf0d7620dc41c8781141a2b7457f8a0f04120a5c14784d706360d240728052878b0cfc44f8b0111421a8437385e305c20f1445c8225168a2ddc428862914861aec27b8a7311591e3e284806d00e61e3c4134791995e149c3898a3504e11e3e0578563059913864348247048611b427088148dcf336c1b880b30f1e22943738ab318220cfc47346e786d625741b88313067e239c6088123065a098412286e68f1f0dc4452836b06e20cfc473831b19a603dc5158a828aff15fc36385828f1b0844319829e8dcf11b40a746699182088c4064655844a16e22cbc5870bc22d6223ec49509c612b2018c03100762fea200c401043e085c11187e48803238c114821b0fd102ce059838f011e0a561a088b6829708742d640b386821f1414a838f011e2c5c19f889f0d4222bc45488590dce0e3c19c88a3153e2c0407289ef114221fc44e81cf0a6a195462785530b2e0e5c3c6878f0f221e4c523814b141a290c3f986d5031a2afc35d8575010602cc200866908f9165e44e8535039e0394350820905220b840c688bd0e96301c0128a4311722afc2cb86ba93232c0445047c5871e023c1b884d78682)) (q (ReplayFast.packedGroup 6 0x2a1e5438964956b080c09a4ab1820e14440ac4aaf83de33f40474aab8d461b7427c8ac4903b119440e865a94ff0ebc1d884ca9417294c2004219843209c24cbcbdb07951f862478a0a882b136c20a83f48f8b14cc3f0476980e6108a223c20d0df911162f185fb0bf217b447e88ef11f61da4471420b841608cc58f43bb81621c3a1bbc9a512f2221452e43298766168212bc837148e2e72018c053116600c446a833f15fa23d2018c053116629fc059833f06ae270447a888113421a94370838f067224b458083bb19a624444de8947132e270c1fb8329138a095c01888371086264c52387950f8a1b5c1bb84450ebe111a194c5dd05c20ca24cbcc2f1a1a048c41848038c26200a3e2ca47143e1b841bb89970dce0c3c11d42578d4a1b8419c892d077626f455289930a2a184c03a860f0f8a254c0278256954b1a7c2f984ed0d75222655988c701fe222254fc96d0d952a3600a800d104d29fe1b8894700a71a9402940b38d4a0e3c04780b31165200e03a8802947b2294534894889d713ac51e4a75848232ba4f8c467096e0f344f84a7385c223fa270c5db09c1009e0af855b004e31c243bc30f10ed299e6508a7115b220c252ac10b15dd28e61118a31821a0c6a50ec467192127ae08680fd003d26de309871314cd26be08289ae935704ac61783f4935300f41da42578a2a01d43e28aa504ae0fda4cbc781143e291c1a486e706ee32924b6c63b0ea11b963e6889c86531b941944187821a03f441340bf820608b418d4031817e14543098031030d257602380450b85207e3b2881e92af2e6c49e423f8d4a08fa110c22112092226608831486af0d5c1ad8c3111cd08862ec85ed0442253243fc2490e4a05aa422c00311811e4e302822088270d9c2098a948397125442240ed84c6072a02cc0ed00b11e4610c8a4a830f01d40c345e185ba1782278c4f10f251de627687908c4f18b431344df89be1de23bac60b0ee902e637980b887bb255c1ee48458d262f220e0c6a90381072e12481ca80b30f0402c465988ca19623d1c1b91a59061e11381868f1b1b8c56f473b84b21cea14fc5db053d17862f0878c8e2b32ac38a47938d462c8223ac6dd08e91e463598cde87670ecc5e940b58d3e02d23c7c6a10f1d084e35182128ef31abc69147758a1a287223ec6a108f91c3e0238b408dcf1acc3ba466783da320a332c5690ef116ee2a08ae88b730d8456c455f8bf6227a258c697096104c60258131015d13865a28587189911b600d80131355111e2af8708884f269424a846108ca118c5a643e5875a0ecc2cd43df973a295442243d788020c5a11fc34100a5072e122825f19350166040821500b200bc5b0417b8c261c4c08e824504e104763098713190202ba064cc430191014e3708052817f145403a87c502aa04ac1fb40538dce014c05f84c5067205d40e587110b7605d40e587110c120e3c4f380b3094624cc0bd873f0a2a01d42458c490de208fc11185a307ca03dc08e8686847f01d428a860904ee09cc3898c5b020613820bdc17503961c4430484a3047e248c4948867071e279c05984f70be60efc35d883710721e045238a0d15ba1bc4587891f06ae1b5436b817b0c8e153c43f86290cfe173c389850b0f45072e0ba838f13ce02cc1ef873f0a2a182c03a81cb044a29b42d7824707ae11b4270815883970f7c39f8663094608fc491892910ce05d4059838f126627a4587891f06ae109c2e784e3159216e441b88430c5618c452387950daa1b5c5cc86671646072c1cb442780ea182c28a83f1143a109c56a8657091a040c6208277062a091c22345b9892a138c564883710721e045238a0d15ba1b5436b817b0c9615741e183c70d2a0c440b0834a87bf128c11f89231252219c0ba85b507f22c3c48f85b9126608943028cd307bd16e62fc878f106e291c36a8b9906ae21043d7883915ba283442187950f0213dc1df887f02f6199c33283970806067c0e5888a82f7166c63786990d2e05ec1a544139566100205fc0530dce104c2dc80bf02970ce449a40bf817e052c62a8710829702fc388838f13ce02cc251814b0e1e1cfa388c339126d1c3e03a85150c26122c3e286f118920fdc12b822307ca0b2212bc61300ea14541398277058a1c4c236812902ad052e19c84a310ce24a44918933047e2c3c2f484f70f1e161c48f883710722f645238a0d15ba1b5420e8a0f0ca60824580831b1206039410782150c6e14a450340bf8e221cfc03a80bf14da08943088277058a095c60a86c3029502fe19c864d0cc624cc4f48b4510a61efc05f870e8e7f0ce449347118672128c11f84f708e9173e19c892e8b73014c262441380a605d61c787a711110546681881b02ad046e0378158817f0b84610405380a602cc1c780bf023605d41dd896d071e02cc35083bb112226c44c1899b07ee273428a807509c6183c3e28af113d6278435d8839107e283456e87bf00062c0446e891919261c4431981510ced0abe237842082eb014c05f811b01660e3c0ba833f11de23f455584130b720c6c1288c690ca905d63738053017e02cc0ba833f0e7e23f20bac11b01660e3c350833f0f2623bc47e88f7092a138c55581750b720944197833305a604440e0c5d70b9e0f9c2ec8ae082eb000c46088f111d621841c7810301ee1fa40fd8ced18fa093c154812719b2) (ReplayFast.packedGroup 6 0x93400c425184a20062123c2470031172e2e580188487090c00c424f849e00621f8c3f10031173632e80188b8f171c00c42498492006228bc609003113ae302801889cf182c00c44918b6a185a228c603003110ee303801884ab16d412a43f78bae00621fac5d1003107962e98018814f173400c40a58b6a27b204ec5b507ed013e2da8660809716d430a40498b6a0fd201fc9ff0031005e3008018802b16d430c400d8876005c00a800d009200fc2a18680809300fc36d889b0dba1b8444b887106c221f4365403f89ce0ce404e80a7014a012c544803f09ce012400b887110d207c4558404b8096013c1b08870809f0ce4273404b802e003400a804b102608fc275404d88a21242025c04b10b600fc0f884e7063e029c05286f5071a0e8a025c33d09cd00fe3fc874b09ce1aac027804d0092005c006804b002a20a43c487a5112620c40f2853511220ee445d833b0f82218c35d8aa9107221044328a0d0fe60d8443d88870a2e11f453680e501d600b4447814f062a06fc104857513ee00fc23788970c26108a43dc017001a00541b088310a1a21ec1df8a81111d22463d284e70d56023c00b8015001a224c418882903ca14d43fc874b09ce1aac19d886306c21f0435d8839141a2b7455f84a901ca1a5c18a8c0b041222423e0c4e70676218c0268049002a176413a827305fe19543e041e58f4a139c355808f001a005400b880d0f4a0794024804b01fe053a45dc4e70d56023c3d248938f4a139c355808f06c21f5c3d248918b42223a43ec63b087500fe42087f310722b7443e803f0c6627e41d9859c8f4b139c00b8868847b0fb43d2823c8f13005c273878910d30cf45464789802e00540068789106220a43fc874b09ce1aac027804d0092012c434815715ae06fc0f280e5101a14d444886bb06761764431827304ea195417f8ad515b522463fc804f009620e44208a0d0fe611f458e856e90d3139c407c6ab011d1fe626e84e7063e012400b800d0096005419e89e710b6055c3c481f1106213cc41447c1911e17b444b4789820e2b5a3a5c09d014e02943508a890d3e223c273831f067a279c19d885b06c2218c0838c0a8d0320a42cac6df0fe913ae00b800d002a1fd2273ccab10d111ae0de856688b70b4c33041c388ee317c27385570a6e15cc65981c31105051667e814515450f4e28983d281a314d406844378a1a2b92208c63b1801086624780a10c26326a0a5c241043101f628384ba803301f44b380190295098605080a903ed01f61b0807c8437043418a40d1838615ba045c5350ff101f618c8019062e00e403e880f042e23f419d893480fb0c6400c80f711760cf449a4019929e2c5c449836113c6006436d86df0dba27544f0807d10e60e1c2354019962e0d8418b83190072006404580d114a62ad440740d1811622ec58b8361062e0c6401c889313c600644e186a101a216e45f0880f01be2a8c130821b0dea0b361d483a30712008210dc9cd13aa2dac0e4821a84c3273444981bf08d627545b5821b8a6a009601284ea81a3022c58f88ba8117022c58b836113c60c5c18c803901ca082400c8af3139a26c44c188910cf6041c55988dd1386240410d8b03101e1a8424a89db123223f40fd85f5083620dc41c883f148e283456e8bcb0f7e2a4423e844318ae14a45ef852b0a6a266c50389d517b21bd40f887890b2a2d2c4f0408b8032273458b84e309de270c52888ba80fb0e841d182f308d5006658b8a4f129e2c5c53e801917c203944a588bb15f2270c27c8b1711260c4c01c880f166604bc293836b0712208c1c389e304aa0084131826114062a0448c89db06b22c8421b83a900fa1bd44ea407d94ee278c0b888bb138613e42b485350392313c2a787c1059a32dc20880d100fa022c22d818d0e96198452186811556278221bc0b10d4206fc21b81f3019a275429a8a17193627b250bc35913c629dc4d8898311221aec41b88430f02291c3a78c9b10ee1b5450b865113c12c8636d86df075207cc4ea4019929622ec57c8b1700320044087835f16412be658b836115f2043407e880f129622ec590cad9163f0d0c47e4af9949e2c5a4a5cb1702560ccc1b0831915660c5c081894b1606240457c4b1793c6259c58b823f13852c5e4b38b1713aa2c7c45d8511044e0cfc47e4b1f8682259a58bc96713c615a4352808f068222ea588c01916a5009e1bf80269607334c10b880e843708a410d880e8e73132426381130e710f2e01683ca95f3080c1174af580ea182c139440580ea141c202475785021d5a578c12509b123b61a5834902be0584476446988d222ea348c0fd0d2126ee09f80df17f90f361ea83cd1375193e21d801d0026006c1da84b6846b193c11a85c48fe3196c2e044eb8fe213aa234c053071e216c566833911462bc418d8a35042e11a2578cd0d030d13362ab84cc80a7014c4594aef86fe0d2c0d186d69077108c212846f09ba20ea574c6a5117d15060c3831888d31374234854114392b8e45683cd0ea12b86502859e89872b7441c87f7148e287c36e886d1706130c35d42bb86fa0d2415d86d495bf2b7c0838acc95bf03f43ed4a0b8d3e1b74319829e90bf282c18b446989ba11a442f41398272055256bc04b170d29ce4b28907042223a216cc2d914e52b3e2ee8808959b2b144748343114d2b161a0833f113d))))) (q (q (q (ReplayFast.packedGroup 6 0xb9417088f10f122432213c60507b227620c0c9b9130606044ad88d11342109c1e684bc930726e446889a10302256c08389cc91a3060411f895a8903000c46844278a2627320c0c36103021b6c4b189b90dba26d44ea854315150606213898306c20604231846508be12144ea86a513b626cc53189ad10a214ac34f8a430d961aec31d85ed1369109e4c1818106c2119422f899b1342121421389d50d4a0fc428484810a8626cc36588530c52115431d87bf083e26d42ec86709307060426e86b91336268427c88af03e2260c4f0c3610b0a113c4ea41818dea060435cc4ff09e622bc52889a083031bcc4da86b913721a9437a846308ca117c4f086a114c62684295818093c326e435289e70d751ae61b08431085e10ac04c8097012217ec2f688f11502047a0c0c9b90302279c35286f3136a1bd4218842f0856026404b809113c226b42f686bb09fe13a445788dd06ed0606218842f0856026404b809108c61194230868d0d721a7c3508b4d023e26840c0837693cf26e412bc6a504ad278e5f288369307150c4ea492b86b2260a0f1c6ad03c5130e2ed84c28ddf011449546af8d662d7211ac5e70469133635784cc84d31bbc134483d8c2620f2076c50d01d926be3588b90912f1ac452f44138512104a2c1c0a1112d15a628989ae8a3b15a428e45198ad214620fbc56903ed07e62b481f88a9b15a42a645658ad21592047c583011d16062c0808e8afb15f404745858b0a023a0f7c1ef011d07ce0f9808e83bf077c04741e183c2023a0f8c1f1011d15e62bc808e8a07140c047450b8a16023a284c509011d145628a808e89131224047448d891a023a245c48b011d158e2b1808e890f121c047453f8a7e023a2a1c543011d1206240808e83cf079c04745458a8a023a2bbc577011d1bde37b808e8a23144404746f18de2023a0f5c1eb011d1bd637a808e8a1f143c047499b811e143c4cd49e193aa276e31f860093b308fc4d049d7935226d24eac01d0036004c3ef49d387e207924e6c341115d272636f84fb0bf2095c35d45df8b0e177c47c49c39056287c26389bf8d2e23e24dbc8f91826131a4d9cb9d137126c637484fb164d26a636e89b8907b0bfc41e49638dbe26e24a2c6e1137124c6232883708c6291c36989b8920313b45ae48f988c211942df48d98da215ba1aec35d0631217e480803e83db0a241ae885e823707b408d46678cce203e41183308557092456588230ae10706160865a82ef06f41d1408f838235140e0880f12c605dc5d389d711b20d8404782ab11f224c418c8873027e077448ac5d31099077648c81dd0a9104fe1b08317063200e445b8a1b045e213409f874a85570d8431e82fb055523e6047833b11f122de00b80b88383203c4b1817706c225145124177811e23e433188d9137e1a84407896306c2276463b83171352274c0bb8203130224542f088b7067624c45cf874b070e0444095865f139227cc24a81c082ef203c4b18361011e23e40bb83189353203c4b18361011e23e418c8c1502ef05dc45b494593ae2e9c54548d9811e23e4407896314a222de1a188b6901f023c6984261879a12fa076c3f115e102ce2838940811f03b4130808f101e24c2047c0b304c2251407681230c2a1a9c04740b384c204ec07689630636041c05989d89053145c1fa42958a0a1742130c0ed052a258a076c3610b72293c46c817102ee22dc4d489d7174e0bfc3b083a104c206bc05780cd1052037c18b89b101da0cca4d8c33d126120a61b085b9149e05dc46c8171105221320bbc10302ed26a64d48931067a22da414ca531052251451849a986c2280c18b8319124a24544a289d313b2294c07b80df0d3e18cc35289bf116e18545558a051939266e2dd89f0930721dc438496790461bea4a7c65f07ed252e4438156926b10140248c62826704cc0dc81ad0749246643983a1070e221a480c57100de208a42dc24910b523f609380ae91db2c2419748dd820e01f245dc3a3058a06b406580ae9163040c166cab3003d003600682cc9137003457b4145801a051244bc00d155d0f3600683cc912700344d44151801a0542448c00d136d0476006811c911f003450e417b801a05ea419c00d10650bbe00682ee910f003467e465d801a1972010c00d0041076e00681da90ff00344584603801a180a389c00d0e2521ce00688729097003442542f9801a0be21dac00d076921f60068afa8873003421c4823801a208a40dc00d10351bee00686fa8a9300342a447fb801a1fea057c00d015d21ee162825290e30d64476419f8ab6067c2b74869801a0e3c1a088270d4a023c21c8869047e20c2434c5690a2216ec327486585ba19ca3b4caa10256142c68045b58c26123c3b4445b8b6a116a10cc5b50431218e2da8b108033299400c485b95ea00623fcc5b5150d10562da841482a3054400c47c18b6a326a3d2c87f003107060e080188f27331c00c47898f2600623bacd1300311d365f580188e9731f400c47019a1a0062177c2ef00311a064d980188cc3290400c45718ae2006232eccf3003118665de80188c2f1dd400c4615985e00620b5c16b0031110622080188c172b0400c457b8af600622eac5d500310b262da82c88c132a7400c460796a20062302cc590031180e3a680188c032de400c45d7979a00622e9c5b50e0117465108018849b) (q (ReplayFast.packedGroup 6 0x8b41128343104e22b4228833b085e228a22fc36100760874116822507b223d44188ab3178d10be2e98318879f0d8401d821d044a01441ec87450b5602e41dc889300362acc22983cf0d961b6c37a831914e203942178bc711e910be21786a508be1e3c2fc89a711fd117e41c8a0d157e2304218c343113910be47783431159014601d820907b21d142c886290c7e18e454785a5181219042d480e1003600740098973076e181c356864d085e1f8c36e86a10bc6195416e8b770ce620ec1b5837b105a0144291876717aa0972217c591151e1d1401d85a50c7218fc00d8013003a0edc303864d0d5a0f64070864112e618a42f2865505ba1b74677878e807700ec18d442786f611d2125c1df0ace15f201dc24b084e18fc2d8803b07b20c5c1b0842f11ea257c1a08339116624b407b8791076910be18b83610496109c31f85b100760f3c3a286a1047e23a44ac893b180e006427b896908ea0dac1bd892114560cc406f84388497109c31f85ad0b62114c1e7844b0e8a0f6412c803b01ca1a9419f8343062e2a5435f8361175a257c4ac88a70f4e1a8427b80f7076a3364127824b0b9200540278683060a027c2c187690ace25842c0855707d23062213c01b003a004c1da842e87b30f64213842f99f216c2213c3d90862109c2a384bf043a03f421c442787b210c421387450036007421744318072004c2a384be885f2e2c434881314a20d0c3a8442b931a006c00e801310d1109e1ec82250b621b0c540440786d611d21efc91506310e6618c85d30ca907760ee887286ef0bfc1d0426d844a2a4a12dc48d03e6023a12bc9bb0635066e3fd857c83030fc4284841e823f13ac1128a810ae209241cc827081ab089425740cf81aa0c6a04cc4870a7e15f2048c09912b626e44ec809912b60f7c04c895b0122033c28589cc813302440c083610dea26e404c89b504ae1b7408f8377131e266c4d084f9115e07c4232845f07460ea41b582d51041047e0c08099136a26e436e825708c6096c5c1409981221bd42d740978a861b2a048c963084e22bc0c0811f080e256c2dc8361086210bc2158099012e024422f86a70d7211843ef8a5314e2268452286a10116066c1364461880e256c1b08cbb023d109e08f840712b616e41b08ab318c21f7a203c11f019e060419c8341125222bc49a89a105cb08fc0e3411f91e20cfc4b1895b03021ae435388f1023e26cc12dc1810d4e214c42887bd148623e4345826c823f17ac0c040cf830210c4217842b0132025c048825b1342033c2ec85eb0bd2178c2ee88f1131e26d42d9811e819f033c203895b0dda2694274818105ca1fb41a08ba9115e073c2404407934a033c27481810d66118c230896304ae0b9441b840704d9095e0c085e304ad09b60c08b270d76095e12b89b484b7269406784e903021acc23184610d4230a4415883704da256c12d89b50dd22c9a136c46108c606044d286b3019e13a4614882b0fda1bb41a0826d090222ba12dc46108c606044d286b3019e13a4614882b106e1a8412b89630d75095e0c08431085e10ac04c80970122177a067c181134a1acc23184610aee095c4ad83610dea033c45784ef04b626843508c29105620dc2e284271369177e2ec85dd0172047a2e2c18113522c9a12dc6f506c216ec2ef86cb090a275436e863b1369033e12b895b0dea06041b086b3019e137428a8511131e26842f486a105ca20dc21389d70d75033e0c0825712b60d8437a81f107460ea416386b308c611844f0808f0a5616ec06789a1015e1a8427181b9161a1f6212bc1810d66118c23085c513421a841a0849509c622bc26387dd10561ef441b85fd136a095c4c7848b0c0a2e8428a808f03be096a302c9450d7517f63758b268b8b25142ef45779372171437a857712b608fc4d083df867e0ce41a083de8b8b26e44d285c512b61b844ec85df83021acc231899b131e1de44d945c586c205de2b381b102ed101e345868d136d0b96359846308c2270a12dc1810bb217ac2f185dd11e226d4547871309161a1a12bc45f030217a4276846104ae1ea420386b3086210bc2158099012e024423285df0b8a047c62a825b11e1095e35984631056287c4df86ae830326e40c086db0dc21b7436f895b0b5e26d20c0c2e50302263c2f9869f0d4a118c232825706c2256c4a189d906e21b644288a430d760ce419f834109ba0f7e49488f1044e22ba12bc31705ca06044c783df136a095c36d86e10dbe256c2d7c361084f109c0f881e103e622bc2a4833d0742208c4944427875221cc17f8929067623c21bbc4dd0a0213dc45789a103e216ec4f042578302263c17286a5086210bc2158099012e02442d788f104ae106c55284270a020cec1bb8203115e1c9449445af8302263c17286a5042e24c4213c5f30d3e1e3c35d89a109ba13ec2dd888e87bf17cc352846308ca117c36e83df11e2087c486863317e90f7e36e85f30d3e1a94218842f0856026404b809113920f7c20d878f154a14044d08377115e16ec46e43df8dba095a172c43101220264215842f012e047c17288f109d608942d7801908aa2752172c43101220264215842f012e047c17283df12b50b960c0843101220264215842f012e047c4c785ff05ca109c4da42e58dc21a9417243df8302263c45b89b50bfa1b7435283df05ba2a6c48642e587be) (ReplayFast.packedGroup 6 0xb2c0a08aa681c3005400cc0e10c1a257c1b085c904b622cc0b780e100320bfc1b086b90ec20e84050809f018e19741c6401984b622cc1a188f504b622cc00c899301c2086431f833d12591ae61b0876114ce0e840d781f684330c0410c463f84b622cc38480e105fe208c511425b8c7e23d412d89c68c7f271c09d8031055b177c4af425b827600c44af80e106c207741564019803224b431f895f067623d42ef825a8b9320d42e4425b8032096c496463f960a00664e380190bd6257a00cc63f137a0fe402480e106c229f418c81dd1166006428e834311ea254c06f84d88c7f271c35c87050c7e1c261a0895e8c7f1ae4382813b13821a7c0f1801981c200641b0887308c218fa0f1c4ed0dbe155c0f1470581c222cc018895f06c2077235cc92d067623d44e385e50d72257a375c5df11651b6610a83c10b411a562a681f08c730d844b840e181c2251a0a1c0df12a5038607083610c710386070863902861a5447a8177125a1ae62ef825b867a22ca0bbc82303e600320a1c9c1138a038431c869506d617b434f8019122218cc12c82dd06860cec459892d1046271c35286dd0bc22dd43238a7d063200e4117824f0e96175c39281430c3605dc12d46ad82c2058c2d546958cc223d41a183a303e222ca330c3a107460784010463f862e0e841d181eb03c221340108a1a8c73257c306c60d068222ca306c13b0c710386070813b0c1a257c31cc031138d183607089c5138e1a9437489c10bda1a7c00c89110bbe23d42f0833b125a29f430183190072160c11783a3049e0dac39289bd0b5313a40edcaeb0e8d038645980e111aa0d044af833d125a076c0b7c34311e9038633288b30392038435289c681c3271437489c10bda1a7c00c8911110225d435d88371072210441f8a470fe61efc4e389f90c662dec5cc8c6b0a460b8c2d48281095d00664408975128e05bc31483670d9614ac00a848501c22704352854b0a861a7c46a86df0c72271400c862b0c1a22cc33281c90d7620dc4208a470fe62dec5cc878d12fa15d231cc36702de18a424286cb01c2005410282fb0bca257a22cc3f3014d0d1e2e6838a810f0e841c38087104500662fd85ed0bc623d44e0821f00310ab619d892c82df0d9c00a89c101c2113c0b785d919d617b41a389c482df0d9c0b784850d9603842a1854b11aa116400a89c10a56251c44089750c1a22cc15689c5040a0bdc17d8acc855b1b7c34f86a509fe072435d88371072210441f8a4715ba1fcc3df8b7b173215d4635897d0a462e0416a82ac8c1b0d9c68b460587e2186a300c1e103e602ba2f5c0150bcb0d0401845df86c22b1a2e9c6a91549172604b80e087b3150c215422d825617da0b6c12b03e2055c038c071104629a2032cbf700c901f6587817480a301f451981388077284c21740158076014410e801480a308b401d40158e8a0054215805108720f642e486010ba623a43d38acd0246000c07b80e306621e8c0b645d3844a00ea2e4c01507b200ec2e4822511d1172600a8745085610e412c80150f4e218c56645c58142013c34143d98e8a00ec1ec833f044a08fc47a4091812224aa2d9c091171d16be04888708b5b02445b245ab8122281a194c09106510de604883788b5302443be43b381220eca0e2c09103890e1604883848b4f024458d41cb8122072a174c09105d116960488bb48aef0244513452381222d1a284c09116cd13ae0488bb6895f024452e44a581221a52244c091172910d604884348903024438242eb81220baa232c0910f75118e048873088bf0244396445181221ca204dc0910135110e04887b4885f02443844427813e12242c085850a16159a1e7c5630b010e662438584855f1e4c124852707e5005e1248660802b014401d8745044a0d841e785d908be0abc35284f7002a2e2c32a8ab3113e005c47f86dd0f1e21043f9809708ee022c53888c0812f1bd404b4017807608941b086551566227c00b839904bb0cf4472401586c200ec10e822d002a2a0c5598bb8802b0d8401d822b043a08b400a87e51566017e1a188a0802b0f3c1b0803b084e005402f8ab30686018619d88a280bf0cec291401588be0abc27b86a10e8a1a941fc83cf0bb20d8401d821d045a089418c80e504ba0104030805f085e2ecc00a84510dba1e3c41b88391082291c50687f317322e8c23182510b92110c19880df104e20344438a69074620440e186f488870c64072836b06561b5436b864b0a9e136c2218811156622d2221cba3092a110c591425d86860d8418c87450d4a0abc1fc845f079e176401d821d045a0894104842f002a114436e878f10861d9c12e823108c7129419783b7070e253a230c1f31045114645888bc885f0d8401d822500a20f64379801707bf1b2c379836103ba1ecc1ef442785ba0b541b0803b0676109c55983c50a461bcc48c442786c200ec112805107b20d0c3a888bd11461bcc00b8c0107bd0abe22f83cf06c200ec11287450d420abc32a88e711de2acc228860d113e0e6447f84f9084e2392157c36100760874116822500a20f643a282af0de6005c30687e300362acc60083df0676249a157c6a10b4e1764115821d045a10bc55987e508720edc3f183c506320b74228833b0a460abc26e84e315422962157c64d0dba2c9c23a883f06d61efc198867502860504157442f843a))) (q (q (ReplayFast.packedGroup 6 0x13a43748ac88b5f29f452882cb12a5076e26e85110dbe076a264caa31295046e264811b070e1bea2d3caa3110e053a2c9c8770b5d15b603a851502ad137e1b0839e8993221c08d88fd02a511ae037896685df0924392860301420bbc42f865f02d5111637486df13c910fe0f781df015d063e0c781f487a7150c5d8408f83de123404743838486274a1c0c5670b010dde287848b0b090d46243846b0b010c862dd84b8855b14442dd8a3282ff0d8455988c10b7220343348103157105a628a8b2882331e8422140b982320dec3db80b88177155c41b884110561fcc26380bd18ce1c3a05cc11906d60dd41bd833b01720f2c0bf40b989d21b7c35581690d7620fc3df88410fe60cf405c811907020e0c1bd837506d6155c19080bb08f615cc33b81cd12760d4415688a486a304641bd83258676239a156c8c706ca21d44828633064d08861e588e7114a24ec2dc8ab9156630ca0b4c169041204641bd837507960c5a0b4c33b067a04641bd837506d6155c36f832506a21db43e587ed055a0f2c274849502d205fe473893b12a21bcc1bb416982d214d42b7856d095a05fc337866d02fa0a94110844486a3155c4158bbb055905a60b488e6817b02f42b743218aae20dc4158d39098234fc42087f3148e0c84387849b17e6192c622897d015615b429b85a68643155c41b882b1a72130469f88410fe6291c0e185a7186904862b68573039a14f205cc33d067604641bd837509d21b7c35583210d420d4409088370d7617642ee80b88243048419040b99276254405c894c86a3155c27486df14ad0c9e00a894c864304641ba837b055b251c45283cb020e294c38441198aae13a436f84c10d560ce419d833d0232027419083510d161a3434f86b70e8e215442987790f8e1ef42648111064e170432683ff07a60ab21ffc01511f50f4e1e988a7117222b445e861101710f4e1e9899900ea29ba1e9c107044a0f4c55c895887970d8449d43518642046419e833b067213a436f86ab0e8e11d44288a430d7617642ee83510e520ab452980fd06c21c321a8c8e911fe02e447d43218d421aac36f84e9092a04642ab8121106e1aec3a3884f10aa1f1c5dd84df064216dc3dc41218dbe31ea08cc11902421aac19c833b067a19e42ab84e90dbe1d1c63d88550fda20dc3e386bb09be18fc1a88361124a2b6c17f86f30ec206fc2b9856f07fe14d44568c53119d0d4627486bb11de2a942fc88fb116e23fa08cc121092a1aac19c833b067a19e42ab84e90dbe0fe431f81190e8e31ec42788550f961fb441b87c70d762eec26f85d906420f9c1f687b90f3e1e6c1e5852b0e7a181a08cc6df024231ec08c41699112229208cc6ab0dbe13a419c833b067a19e4090863f06c220dc35d87ed0f960fe424a855709821d1c42b884f10aa1e1c3e38d3f1776137c08c811706420fb43dc89250f3e1e6c55e83cb0a5a14cc29a82eb02d218942c48351111222e21e5c4ad095215b42c9843f079518fe24a855710de255447488a70efe2eb41b38535120e24ec1858c9f18f6313c42b87cb039a1e1c25680f30121177e03a851302b1048619c833b067a177c090889f157623a2090c5df067a0ce41568a53178a03f418d822514a60d4c355833906760cf433c84e90dbe18fc4b2893b0616327c42b88510f0e290c1a586bb15922a940ad85d912d204844ac463f86c2294a090c0e300ea144c090863e855b0ab445945df8d560ce419d833d0cf213a436f85df10a2290c35d8729113e23d452888e88e531cb44af87db0e520c6a396c3610b721bac3948c0b1572088c51a8893101212f42f985130fc5177e64f87090e5222cc4af85df11e91ca6083810d104e229c2dc889e8e13239c49d8c11157119e634f86a10e12259447488a70cf2257a384c3610e12227c47a88fb1566041c32a83148e130d844928ad91172270455981071012088c55c40bd817a15b205dc6df0aae02ea382c89d1182144411346b981fa043421c4659802a236a202c6df0d3e1a9420286bb106e291c3a388d70dae154c36a864716f621043d7885d119611d41248b990c96293444586590baa309c467440589e613fc27d84e911aa2274467840511ad1ace46088e102ee1b7c34f86a509e61aec41f87bf0d6620dc50f83a10de6237c35c86f797aa2cf235cc57111811ace16a82ff05fa0bd446f8823118618cc339864d0ae105de37a800d02ee078401083a08cd70bfc33586f7074119ae37b81768ccf13ec35d44b181e60f1c25882128c7f091c31f425b8cce096c1a088be8ccf25ac556836114a62b64651821b0fe9197621b812b0b0617da31fc1590c3b160c0574247848e1dc2306c249195e197229cc6370c5e1832015c4f70be60efc351859b19c2167c5eb86970b1600ac07584a9001614c429c846484b7096c55644a78d46283456e84a90956125c24c80f3094e183610785aa8b93283456e8be884b731cc10f891d19460824083825b13be262c2e482cb044e02cc091896b09ba144428989d10c2a1bb44cf86b30bba161c1f48aa5106e20e441f882b143e2b743df849b0dce16fc2498269057e18dc30e85bd85d6280212dc0d5044a096c15987f484b716f4112831b06ce0d844b583391272090412d82068b9324e42de83610cd50b2e07b81230ccd0a162ad8553167218c4291425b85860a1413780a10152) (ReplayFast.packedGroup 6 0x1ab40c5439b867623ba0c2c2e303090e2619d88f686cb1bcc070434b937a02e449641d98f9a257c1a588f506ca0d0c0ec88b28697257c1b28a66843b2dfc2d5405f80be240c19e821d120e0d8402f890311422acc1a5833b08010d2e10e8a7d120d0ab628184ba84db041c2ef421d80be0ce448141db8dea1b2a0b6c4bf10922fb418e411f8d9629e425b40bf8be6199c278883880bf047c2ca80bf0bee017c30240bf8bee24740ed86a500be05b448584170236123447189130bfe02fa08fc1db06c2047c4508a691226105c0b6890b03b6046c47185ff123a1a9410e80bf8f1e02fc41c421d83b6047c450805f03e20d842a4411f83b60d8402f81db0dea0e8c1d081e1004216ba02fc91d00be087408886df0d4a05b448584ef082e1a8412c811f080220dc097882b1a7508760ed816d082e128c198833306d60874489805f0236092428e804909b1017e36f86a502da242c277841711c617fc3c788390bee0d2c02f421d8dbe1a940b6890b082e1a840f18747049221444718a430bfe1e3a0b6c16d043a0cc212ac0df149d08760b684ef03b62e7c527803901be1f920b6c16d09de076c1c38389043a09b41cd88a10686238c20082ad042e0954293439b910e10da136c1db123a1b7c352836b0896105c35089130e8e214452185f70d7618fc13688a111c607742fd891a843b05b40ed891d0dbe1a941b5844b09de105c350839b073a244c3a38851148618fc13688a111c62acc20d821c873b076c1ce891d07120e1c1b5844b082e1a8421b866f0cda2282337c4750de6246a21bcb6f086d19b60ed82ad0b5d09560ed891d10460e1c1b5844b082e1a8423a82550432246a10ec21d122d18fe20b86a104da16ba0b6c5f702d9189637a83a282db05b4302c8a103b605dc2d7416d83b617dc37a808f83e214540b683a30712208c2b3808e8a93076c36d83a3070e0e242a4891c8bef0d840ed444b882e076c26e84f909e6112a2a4c6db0dba1b7c48d86010a920ea22f4c8bb074117460d680ae89df29f40ed441783b60d8420b411f83b6046c45085010d7617cc2f4811f122d09b60ed811b1142165448e86a5122613bc35d826d12160fcc2f985e90f26245a136c5d910460ab466285dd04d9105e48887d7082e22842d7c34311c5169e2eb860507ed16560ed891d070e1b6c36f86dd0c02246c1b08872855b092427382ac8843141421044598a1e140c30d84588b271bdc2b8455184622cec12444df8b0e1934436859b07f619c2264c503096d11ae2df85c3057e08ea0edc4df121611ac4888907002a247448b89050d4a1a7c2f9837109920d04450822703b6001a26fc90708d6244426f85508acb153c2ab85bb0a1e1bc4245857c843b08745f34551868222821c1c4e70705105e56c84170631137e289822709930cfc471446b88d6241a1a5c0bf12261c941018ab306960c6205fca0d062e2acc18c80bf01ca315c48b448d85961c9408180f71a921f92235c23f12390f5e55983d68897138c27b88a1122605b4485442187e2174426981bb0ac9105e529810d0fc90e7e25b8bf9089616121a5c1030fc90cd6040807f0616164a195c6f50ec10bbe12484e70ae20ab61c488230042154205fc0bf045608743f2411d8a220ab408e42cb8a162502146c3e716e62b420dac00303f1054e09383310ffa054c083823f14c1054e0d787fd036a049c09d831b0f46053c0a9806b0a2608fc018821d106106d609380f714320cc208ec893064100f62da803d023901be34c834a800f001c037850d135606d4003812b09b606f42b28268829308fc470406f800e2a840038725049201bc4a0814900921a9c32e406f836a001c095815700ea01bc392824504920a340574269836a001c095850b0e4a091412482690bee02bc2b6828d837a0124595426980de07bc0ab41b594d2001a0a2c00702562adc08d8615066234d44a0850d009205146698812828b2504285812b01c632dc0da8564820b1a7c4d8882504d1001e003800311ad001e08d896113a21b84352813b000e00c44e581070fae089c34f831b06a6137428985110412087c3b78995039e244c09180e30be618540ad86bb129220dc421883906e21e043ca8add069a0e5c1468492800f046c4b08007020e08fc4de40d5820a046c4ac81450d4e04ec4cf86e101aa2664018869f126a089c4ca84dd0a22105c35d4105933e046c4ac823f13260b2c3f1810519a10b2e08d8959047e264c08382170635052e120821704e505162ec85e30bd217744ce8999028a052c05f87e2829717a42ee80d513310516120814b195e1c4a08dc46b05961c941658335004209d42ec85af0d420bbc3538a7d028a13240888123073e13cc2dc811b0072165440886bb106e20ac195411b828a046a1cfca7d042e29f40a281f102b200e4264812305de02741658335004216bc1048893102224944048c8d0fc61084246882306260e7a0a2c2cb0b7231a40a2432b9a6e1fd20a2c14509ba0b2c2d786a105de1a9c53e82590c4a1954567832b15ba20e435d86db06c20032195c2590caa2024104873b083a20f43f142cb85960cac53e825f048a221c26f42cb848a221c2d785a702ae0cc431f800d06d6137453e803904821a8417782cb04b611d4379801e8c7f169c1898a7c8c4b088c53e433587120cd2308c513044d181e411832e8b6f)) (q (ReplayFast.packedGroup 6 0x84419c83e90d4e16fc15f895d09da11ac0808763076229fc04d81a70d5d03662c386a70d3e17cc2d08add072a20e455240c988561212060c8f7113e318c47a408d86720d04060808d019209a428588f6819322cc28188b481832394451892f125a141c2f7408d809216440468269018222cc18d8187048203243a8804b090e14fc38a8ac30de21612060c26911661a4451a408d91ee2a8444f407d8d3e17cc36c40098d4e1a7c2f9810509f61bb435d88371072210450f8add0fe601f41d683bd0312073c19f808d05ae0b7c19c800901820364219826507f6112a06cc5870be61a9c4ae842f0ebe118c3f584af0c5e124c107823b0dce170432985608183161c2f986a709f61a7c35d8837143e2574217875f077a0eb442087f310722b742b785730a5e0fec257846b0c5e083c24940098312073c35385f309f61a7c37686bb10821fcc004852f1755002635385f309f61a7c37686bb1086062406c83410672023416b835b039e0cfc03e83c1077a0efc1d688410fe620e456e874f106e287c3c0858707f2012406085bf0b820fa41fd857303460024317849305160572004c2eb08861d7439b823b0012083c07a882f0925030635385f309f61a7c37686bb0312036404682d706b6073c19f807d077a0efc1d688410fe620dc3c0810507f2012406083e907f615cc2ad81a30b7a0ce4311815d869a247c26b800702ca23d2060c69f020a1bb435385f309f61aec41c807d075a0ef404682d71086062406c834106720d6c0e7833f07822b743a78837148e287c3c083f90092164459f81830c5e124c10780c102ba1bba0c1c2eb102e196c0138c7f0062247c4528165800e318c47b40d987220232060c20f052208ec37781830eba036406d862105d502360c4835b0dda073c35385f309f61a7c35d88430f2a0cfc03e8587106e287c4ae88410fe604141cb8121011a2cfc37385c107f60ff40ff8573018206a436881d2811b17cc353858709f61a7c37686bb106e287c0c4835b039e210c3ca839702420ce419f807d07820ef41d6895d10821fcc3b981c10b32083c11d875f0eca0234217807f01820a5c15083fd08ca188c2df408d86d60d04046836f02ca28f448f41c18be61a9c2c384fb0d3e1bb435d8837143e06241ad81cf10861e541cb812106720cfc03e83bd075a257442087f310722b743b98105092618bc1d782eb0eba205c1b681fd053601fc2578379035207042b983fb0b7d09961498574838b154c3694189867e01f40e283bf06720d040c4828f0dca22ca0ffc4fb0dda1a9c2f9869f0d7621043f982970866161c41b8a1f12ba0b043af8265103a1b441ba856f0ae614841fd8a2d167e07fc23542658d4e17cc27d869f0dda1aec42087f3106e287c2c3855504ca15bc2b9852107f628b40ff8b3e85832064284865a852f32d423c82938a3e15ca132c1a906e615cc1fd846a83a7118c46941c58d4e17cc27d869f0dda1aec41b8a1f0dce161c1f485bf057e20ac24d807d077a0efc1d6895d10821fcc41c8add148e04140e28bdf0d4e17cc27d869f0dda1aec41c8add020a20dc4158a4710821fcc2c38a1f12ba01f41d683bf077a0fa42df849b0dce0afc0e2862f0926083c1e081d30f921bf429e849d196a1884186810083a70afc3ae833904750716175848108ca205c3f381c50cb614f446c8c7e82cb1a9c27d86ed0d7620dc50f882b0672040635383e90b7e0afc4ae846b0dde1d8c24e809b0996069c480407d8b0e17cc35384fb0d3e1bb435d8837143e257441c8add141a20ac2d0859b0412084410a820f0c5e18dc132807d039e074c0b282eb0dfa127c0ea810107d2126a0eac52d0951040614981d5098a27ec57e81010b9d0a4e47b889f1182040447a41d5800e0a4a0b2c1d303aa073c35384fb0dda1aec41b8a1f12ba21043d78839141a1c74683806307d210242b5833902ca062414782939166295444e428f800e21120c4cb0f11c905962548499092e16aa090c2c1119901f62c385f30d4e13ec34f86ed0d7620e456e859b04ca18dc31785a1052e0a4c1078215042220dc50f895d10821fcc3d788430f2a04141cb833906820dac14c83e902ca1d7440b828f00fa062429a83af09021f9c1b685c103820de4368847902410db615e823a851f0dc41b6823b0fe1059635385f309f61a7c37686bb10722b742c385a10422166c14b82930672210c3ca839706d620dc50f88410f5e0854107834105320fa413286370c5e0a3c4ae878105d61bf41d7807d062205941a743af8a5e062203ec341147a01f214cc46b1a0e1c843b142658d4e17cc27d869f0dda1aec42087af10722b7442187950b0e0ebc1d685a108060844149829711d609942b5839704b60dc449e42658d4e17cc27d869f0dda1aec41c8add0b0e0eb42d08209141a06243d888cb14aa25d20c4c6ed09f61a9c2f9869f0d7621043f98cb50c5e161c41b8a1f12ba20e456e88430e9e1e5408281cf06b615d42b78189075e0eb41328b3f0b420afc149839703521b4440e41898c6e18bc2c385f30d4e257434f844b07f6168410a82990312063429280d70a71112e2c3895d167e16fc15f8b390cb6207440b855505d510de31b862f141a1a7c2f983bf0f62129a20bc35918e221dc356439d892e14c4254418b877e13dc25587d50fa21d3c508841d141e085410786370532) (ReplayFast.packedGroup 6 0x12bc41380b101be203a006c06d0532229c00a88b9001a18e41b088a70de600fc52788730526064409f82fb0c7a021c3a8403f917e227c37981e10cca2ba436f841b10722b74249862907bd003600a88b90532229c379806d11661a840f0866515d20bfc44d889d0a6a01cc00683a1037e22fc1b588230dbe08640638c4f115a147401f854f0aae02fc02488b504122b9c26a407385322f12036c23700e6017c14c88a700da04c444f8d050386091431980ba848b22f437983610d95070e0e1896d1179070e314813100da227c05dcae903c21ba405d828b083502ee039805f00da227c16e81e10dd208442fa869f09460a640ec889d02622ba441c883f15ba1efc5c0859716b204b4339869708f622fc41f87bf106e291c41586e907f22164454865108420a1445a89f50dae062405d41318532229c14788ad002a22e434f806d113e17fc57481e10dd211dc0d1883f0f7e01cc02f812d8c6622aa039c299114e0d845278981030d01b600a8299114e2ba40f088b90d3e22fc36f81c3115a01cc4118a2b0ae217743038231048a04b4413806d07aa04c445e82ff0de6184c1d387c104ee06fc2378039097e12f429584dd174a15d2098c6df052e2cf426e89f5100e04c452d4073838622b414c88a705fa01cc14d824909ce09d214dc299114e070c4568219117a22fc0f088b9052e0a2e14589f4852f17b436f869f15d21aec23a883706d6287c2c942198de6086415541c38532229c0e1828f917a1bcc0ebcd050525070e57488bf03c21b7c14c88a7114a22e42f9869f09f61aec41b8a4716f620fc3df88410fe61ebc50f84a310b222a45cc81c3052e18c4315828f08ee117c59c84af0ea630d462f81d6852f11dc12c867705d20a3e05888230b25070e0f0847710b222a431981d9187e19c433b889d0c960b8c0e18c5f1116118c613846484570bbc45641e1917e034e14d8297051e229c1b0801501a629f418c81770072060443f81e103e60be441183a08303227c45c869f117a17b435286dd00be08bc31982dd0bc21a04127832f06d62dd432385a681a7228c115828f114e0a6c1b0833b113e19841b585b9002a22e434f8297117a17b435286dd10b222a4365829d0ea222943148b0106320c5c21e844f08aa0c2c02f818713de28d4459889d01a60aa445682af1702323c2cf859d09ce0f1c34b858b0766060420b86ad0a6222d43c3855d0e690abe1ac830b0fee20043c08a470ee631c4577833502c6293417182a4855317b44c48a050f1d0a761048a7d114d0a6e37a88bf051e229a14cc053117d0a5e37888bf051e229c115829386c22a7a115c5430ea1073e21d8608811b08ac02f4053871e2b34046805315b21502046c08d051e0da444e81cf046d0a3e04686e100a61a942dd801513361d4445c88a5115a1a7c1b885f30d7620dc52386d50c8e0a3c31d86c30c86212435e8455117a061c08f84c908ea0ce422c89fd11450a3e452808d0d4a005445c869f0dc2014c4cd88ad0be61aec1b88837148e1b5432386d70a9e20e456e88430f2a1d442dd838f0526017c1aa833f113e0a5c45e8475067218cc451828f06361c040c342978de2121c341858105aa2922149c33f05232c0444f428f8412085c2cf8187188d0a2e3a88d05127d02360298d0509ba014c1458053002a22e44cd8ac504b211a402984a3115a13b4046428b89f62b8c25b42698552017a11dc74300bd08de00a88b8839f22fc37080530d4a0e3c34f8acd0672228c0e786bb0bb217742f685f3049215c438088bd115a32bc1a381871a0a102c1fa41cf871e22941b8836700be2b340e783530dc21a9441b8843148e1e5436a839705aa0b8445e82370476099631d842a8477191c35f867e846f184c28b8009115908d618b8adf063108ce33b82b70ce1086e4f186ba83ff1b8c50f8b0b0bce193423b847b08e6155c2ad85770b1a2ce45ff823483fb0d845598c15078a22c418a41d38aae12545a641cb803a004c00d83b6838327e425741a98a8615143a441a78dd225f433841a58b1a189a00bc017049223b20d1c5f90ccd06262ac81a483070c2c1bd834882ff337405e845082cb163c1198c64822b0454441415d9096017a08cc2af04921102082c0bd19ba0f72005c46503f6002a080c36103e2189205dc83710561b4436686cf0c96194432684c701760fb429b852f0231026e12c8ad9013503d61b1805e81b3161c1df83c30395008e46d8259004602d602d88c48137294c334821b1019016e19e817f113901565ed8a12804717b41c782590b7229f45d6866902ee294c47088d50d6617b41b5882301621012002c3e909da161c353869f0be60154002821500fa03645b187f710022b7402d80230672287c3b9883908d61b9c2df86bb0bfa1d7c15f86e10726206414d82a50c3e196a02ac3e909da161c353869f0be6015406c85a10fee20043ff8add06720cfc1a08a1f0ee61ebc41c82991a0e1b9c2df86bb0bfa07f438d82370dc20e4c14e879d199d01561f484ed0b0e1a9c2f98211041e015404d87dd0f5a0ce41a0829880ab0fa427680090b0e1a7c2f988051016287c56e87af106e166c20180550bfa18dc1a0847f0e46341a04dc20f04220fa427685870d4e1a7c2f986e70b7e0afc04d80550f561ebc56e8841016a1aec2fe86e10672196c40f846a81371b9c2f98587041e)))) (q (q (q (ReplayFast.packedGroup 6 0xd0c44e8319156604ac081874b1019015602f805b118a0154460811b00460bbc08c405580b6238432c86a50dba1a8427985fb0d7620dc5238b7b173220e456e88c500be232c42e863900aa122422880b10686180c44e40558a5a015202dc33b00b5017e02f82e51191017e00a805f11be1bcc1c7816511820bfc0bf8bad0d960e84148874882ff017c46f863b0e91059602f88df0de6128c19d88c5003209640aec6f3071e2eb453e8a4f03ba092a02fc8db0b0e177435386a11196217402f86db0dea2384279864d0d7620dc41c883f143e291c56e87bf038a231c01188c117b207fc0b28213142616cc0f4405f82ba017c460415d82ba0cec462415d91b60d0c44e815d05ba084450588e082bb03d40ae8887070e087c1d0405f8046231a00cc01505360064172817f00be229c102c01704d234d418c405f82fe0a6c11d805f00a619ec34a822e82ff0d0c0bf41a784b22b320bfc1a7002e005414d801905ca121411d829d11d210ac0bf8204853b017c14c429b890a08ec2a3842b14a2014c1a18299818e2e2a14bc25b0d89026625b846707c2121c04c8c0d0b090a4e2f483308523116c226424b84de301206dc0db0e6508a605288fe834b126407584ac811b1f8c14883b7011a20442868aa1102a0cec2008228811b0ed41258809011a06942d8424b820e20c407280ff101a14d423e8a0d10721aa427984390a9a16dc5d8824b0fd2106c36d823a804b009427240d9878e0362148c017063103c61e380f115210a3e08381868513115422b84b683af128c00f406187522c6416381d680bf018402f411f8512047a102c20500bd0a2e1ae805e850b28dc02f41ed83da017a13bc98100bd09be1448a1a84ab0a24539424b9006017a122c41300bd08fe1448308846f21fc02f422f97de017a115c289058508a654a805e844b0a9c02f421f85da017a10cc2890c8907f617a805e83f70a241174089851202220ecc2890609075e14483068387190c02f41a78c7a017a0d2c64100bd0606114805e82ff0bdc02f4173843e017a00fc9c5003e0d840d2401f938a05cc279817f117a1a8405288ff003e017c172896903fa277459b8445030220e456e8bdf0632283405288ff130e225407280ff11622f2c3e28b7f11be07ec2d58535142906961728968803f2acc51b8981003d060605288ff08361a944f2417382fe22f40d2810106c21bd40f883a9058e06040b941a18c36175a0c0c0a50d822ec45df8427060d05fe052834311fd0296052817f030105ce1e986ca814b02940b9833d117905ce0d08361030102960d386a7034e27140c08937002a02944ee81c30462161c0b988df0302046c45e80ef09f21a844f28a7d06c208240bb853503921b7c35d80bf106e20e44208a1f141a1fcc2e085c30f8a15bc3298bfe838705cc4e28181126e046c426818113ca046c45e817311be149c4e784f9149e0d8406f8177065a14d40e486df0aae32620d3c173030224dc08d861504aa2132052cadb014a0bba0c0c9690302070c0d2871113ba069c08382270636144c10f87c3133a017c09180090c2906960d28968838725a40d28969044a0ce449b831b149627aa0d3c3411179068663081a0830325a40c081a5938a08fc4f241818262069445e4173830222f40b981a5868225a20c0c0ff0301068656c82cc83030da455987c3062905fe2dc836114a627ac3e18ab882e70d7c5388ad91942007a0b3cc251679012e137827100ea012a06bc0ed07e201d427383830dfe21f205ec921000e23a2016c4970d42154c21686a50dc6086c35d8651106e20e44208a47034228343f9819f02fe2dfc0ea8181017a15bc217879b157a00b40b980d71426265c0b34055847e125c35085530d4a1b8c2f6821b0d76194441b88391082291c0d08a0d0fe61dec0cf8b7f03aa02f41c2842f005a035c02a418189f6319a09fc43f073104c628885bb185502ee24585150de216ec1258376810f1ba44324053801a228c02988bd010e22cc19d8a7a80a71bcc02981d71165014e029805f114a02ec44e8359001a228c18588bf06f61d4421e801511722c540f0885911521a8c29a86df09e604c44568483027e31c40c1833510ee057c0b1816104f20a042d584af078e03cc0e687d3095504fe0f086df0f0a1e0c521884f08361aec36a889f0bb2191c53541318d4617cc3c783bf1072129c56e843717ad02ee3a8838f03b2021c45e86f30821021e00a88b900a6017c00688a3114a22fc1bd8751087a2c540f08859115218cc37186a30bda13cc35d8837107e291c3df8b9916f61dec52682e30a45014e029829080c3190c1b186f305f608143854053801a018201fc053114d005e1b3805e801b078442c88a915d20a64453806d11661994350800d117a1ba401f88a5017604c404386bb106e20e45238add117e2e645bd8017117215c41b588230ef602c42448450826322fc00688bd03c21ba4036866511661a84593883f0f7e20dc5238a430bc600fc4528ae910b222a45cc8b7b0c9a2e0c0e280c7034a25f40d386750c6a0b8c59c40c79602017a05dc2990539021e2fc822a807f0a644538639002a00fa039c2dd184100fe03688b30d42003445e8ae903c21994374855f0d7620e456e88b917020a644538361141a20dc52388591152229453e8a4f01ca00e45bf87c5117e06045cc8b7b1302) (ReplayFast.packedGroup 6 0x284a04bc2490269022613e82810b5500de08c86f1012e0264132812b0b7603243658487027e034c0658145026204dc0a9836901961b2c0fa80a9035600dc25f80e307b60ed411d822b03b2085c1218206806f12d422e8225006e02220a9c57d097606c40c741318232025c13281310255051609f80d30196206c04c832f066209442e840d38232025c13286f1025616ec06484870b0a160428885030ace034c1a881bb066205061a08140827f1bc408c809704ca04ac2dd80c9090e026434386830a2e173409f8acc826f06b44dd82ad026d04fe288813e8257046404b801501321bc421583d9090e17940a281e102561a1c34185170b8e1734474843f0b02109c05781bb06661e9a095c119012e005421583d90de217940a281e10d960da400c8487013204ac47481530b9a0b1c162867d07ee10ec1f98a690f4d054e21f842703b104ae2438cd306020bc4044812b08ba14541f141458de21b2c1b48097090e026409d8acd0a2e1a1c0a98713079e05120a9c09702761bc400c8099019607d405481ad03b218540a04145812e0264378815306a205120a9c81b028b15c40a0412b890e066c1cc403389ee283456e80328133005404c899b0de202642458119012e198c2f28bc108560f6416486cb0c2600d41a181e10a2a0e642be81df03de159c11687a6821721bc4aa85870bba1a7c3fc859b01f3085429c4099812e0464215863b0de203e40708487059212441ec86cb00320da40858683009e0284054809911ba140c0954099812e1bc404c851103ea0e02085c26b04ce08ac18d82070d7103e63788097023210ac31d8487059212441ec86cb00921a9425185e500320da407c84c10216334c1f1845d0112160c213410b8a3604aa07cc63b0de204641ec86cb06d2121c4b080f901a604ac08585810ac6133c3898683009e116c168833702830cf4490410b8de204641ec86cb06d20b242bc8415035a042a095c4870c7604641ec86f1073215f40d8810b8e2617140fa40f992c205142858af1073213643ed825681830efc1e183c7094902ee2c4862f0b39025e05d80c106c2025a060c013003a030412c86f106c2005400c81fb062d033e08c834301a5030605d86f106c21b2c04b85450b76004c00d8b8b05fe0cac18c81f1021d02ee08c80bb01a618ec1a1833d17162d7c1b0866a817707c431d86f106c221cc1d48b5f05fe0cec5c5407b8b761444327406b8216002201ac0110069019e1b48008806b0d844744033886e00aa018c0e501fe11f429a800880230e3c56680110007000c0044011802205d41c78acd00621a2434786a10d3e1ad447a88fb06ae041c288850711ce071447b812301f204640ad8557171a0dc40bf403182ea0d04018803507fe0b9447a838f159a004428886ed0a2623bc47b86a90be6239c08c83710b5100c6008838f159a00c41f9851300f500c6008838f159a141c03d4011871e2b340e18119002205d41c78acd10c6071447d869f128223dc01981590d4e054c1a080310b060c6c10484010f9a07e42dd84b907722bfc00284c311de02ec114403589820b940604033871e2b3401a803303860c6a019c20300661fa201ac175071e2b34392801106660cbc0a081c500ce0e3c5668175066605041a08119006a00c2033c8fb0bba1a7c1b588f70d4e05d41c78acd02a60d040358b6f0fd231d408c820908021b8401885a9017608a416c84b3053d00460ba838f159a054c0338011019e2dbc1288c69065e1fa416985d708320fda067c38f159a070c0ba838f159a183c0ac80110fd21d2c09588f70d52033c0a9838f0b0606d2067c175071e2b3430781c502b200443f4824f065e019c1a0843f05a604642eb83f700621034190401180ce05d41c78acd02a60d040078011020601ac4a081c502b223dc35481190b0600c418d83190ad2064c0fc811c80cf05d41c78acd02a60d0403381c70c1e079c08181c50232033c01841e78fd21d2c127812b065e23dc1f986a907ee0b4c30e41c782b2070e083807b85ca23d2033c38f159a019c03d80330565019e0ba838f159a054c05080670386103c09187e9049e33d20e2c6550635070e07b81410e961fa20d9c1c3171501c6038865c830f079c004417f966a215a0b9c24d03c905760fe80f50751016e286805a8233071c08c896b06c2271c14b87d7117d046612d87fc813707ac004406d807207ea011c5f30ccd002601188d500120d8404d88c114a210c2004c8c9023223240ae801511b601b400488cf004623541a0833f067222744608611118905962ce859b042a083c37c415d9192008c46a8341067e2274460810702e60c6a0a4c47709f6102208cc339118a008c46a8341067e1c12076c6a5173101b603688c1067e232205ac1070682061a036c8c9067223142b886150372008c46a88c906820e2c03682d30f49017e2f68add141a06cc4b78ce080b7139c03a838301da21f2011c02302922eb2011c2e51192008c462833b0169008e17288c90046237c37981dd00be128c00a8319003221340ae805581be1852011c8c705ca232447086a50d421b7402a86f5002a236c01185ed11820cec462863900b6235c2718495159220dc41c882b15ba2f6c5c08a0d092a138c02f86a11196217418c80e518ae2f2c29d88cf0e72023c44e405b918e0b9446480150046230419d88c500be)) (q (ReplayFast.packedGroup 6 0x148a05ac04f141a20e408c80bf026e04144b280770d4e1bcc1b082ff0ec2293c18b83a1024606bc07b80fd02e219943a080a1019a1aec2ec87c0809f02d402780bf91f602fc09fc33b126502fe082896511f61bcc1b081dd02e9013e08289650de601dc1b082ff0ec2293c18b83a1035e048c07b80df117205c405080cd067a24cc199804f017d02d60828965016a13cc27f81cf138102d6082896506c202d40d889c0821f0d0c47d40b5820a259405a80e5149d02d605a89dd0dd21a845938535094604144b2836108fa12b44e5869303461aec4cc8b37149e0c5c47d813f044902d64ee86e9020a25941b088410fe6072c0de89c10e8213cc05a88b9039203bc27e847d1332272c19e8933149e29f401c801b021e182c599840704b502d64ee81bd138213cc3a0810512ca0d844bf888d028a23ec59b82dd03a603945bf8119016a0c9a0e9c105149e25920e7ca511171072e29a89c1037b04144b283610363294c18b812311f629440bac343117105561d083a3043e18020a6c1f3183505060868ab8827f085c09f41238446085c4044105800a0462076c837148e21043f9819f0209035636f84e9183902d636e86a509e614d435d8837108220fc3c08a470fe61efc01380ed1476148c22886350c5a0baa008c4710475001e28181f4800b054c1c7801106720d0405a803f00ce041c002851304da01d430884bb02aa316c66d89330b761b1c364869f00d207a4092819b125e27a404c400582a6004405a8017071e00142a3842a800b00440a9838f068200fc08386e111ba12fc25d83b90a22050451c831b000e0f8410b85570872048c30a80d5000a1de4695414186721b8439f891f125e24cc68e85d2816b2b6452980b5192e21a2099c1cb07ed04ae0a084c5114d032e28b824904e102fe131825f0d09029e19d833d113d01de08c801386c2004a00dc317149e09bc01c810e802702fc21d86f30256004c00780a70036120c31d89a301961b2c11685cd08a6108c03b81dd04a60792053c12b002602fc21d86f30036120c31d80cb045a029c33e412b817e1bcc21d801d090618ec06581d9045a19f40538619083e108c3a6814d0639029e32380a7017e1bcc01b83e707e205d2009c0a7017e1bcc21d8037025604cc0d88013090618ec065822d0cfa191c0f283e702eb05d41a586df09e6074c1c4892e836306c42418012836310ec01b86f3002618ec1e8822d0d0e19f443d85cb03ba146420f4133817e10ec1f880130906342c53e412b817e1bcc21d83b7076a10e409581cf13a6173410d82530b6a0bfc02d80af0266136c0de81b10749086e37981dd0eea1d441a18b8a8257029c05f843b006e1bcc52c80b916ae07743ba8519083e10942478076814f1bcc05f812b0a8e10ec01b86c10396006c009801d0196079405382d10436339c12980b905fe204414a80d70265086e3798175904605d2095c0370dbe10ec33186cb079a18ec54784b703961a7c05384dd0a0a191c52c8565017207145ab85f50eea2e2a05fc6f3017e0d84123863b0396006c009801d0d8220cc14783431716145c17f877502561d8410d83a0848f1bcc05f8361006e1b7c35280150d9614ac2a380a314a211b467b84fb00a6008c0e4834310822e2c3f98345045908ee31b853701060ef4397422f8d4a1b7c33388410fe620dc52384fb038a3374659870684572a6454b8022843706bc1c640bf8de6005401b80e1043633dc23683bf0be61a9436f84fb004620e45068add017e18a4637859f01ca082455c40bf804620e45068361040e261405f421b802a08ac10d422d8a2e28ba115c6f306c218ec0ef803701c2081c00c86a50dbe293c18b8039041202fc1128ab303ba10e449985b9067623ea112c03900a6043c19e80df04de1854499421b8de60d8431d81df0032005452783170072086c029810f067a037c1378615124d086e1b086f3156607743f189270b720e6a0efc1e703be1b2a103c52b0a6a079c36541ff8dba291c5b6409d8a1a02720fec6df0d4a2dec2fa863305ba2e64016852283f304ec56641f79336064a0fac28917f107be24a870f0995015601c81fb00aa204a0f5c10901f6204a0b8c17103ed07a60b881f8832b05c40fa410f82e2043a004c1950011042608480088323064400441e786be002207dc0fb001103fe07f800883bf152c00441d98d96114c00d8013003a0ed20c5c3590315030635180c083ab0d6419a41c78d462bb20e2c6a50435047e00a811e817f1a8c05f409f8d4612c204cc6a90131021e2fd8086807b027c01e415b8a6a056a0a4c5f90291008e34f802283871a8c2bf412d8be204b2039c5f100e5068e37481a280cb125c0ea402980520192045c4f5011506ee3168756836b1a9455540ed8dba03b20d6c6eb032506ae28b824683370c043f0419981ea0a12062c0a519e1004619f8010809b0314026419382a6257a0c7c6a50dba226451f8aa482ff1ae4424417585260cba0adc0ef0392063205bc0b71961054e2f5811881af144c06b414598c2051418a8217156620220a2cc6101ee16e4404413f80ea1434111880901ee33ea016c52d005904de36f8036826b10bc2578a1305020c445b8413183320022095c2f30742038e2e682cf07e9034e31787588197123c18140c9806e25a2054cbdf0b55026636f85a880b31a64188830f00b2) (ReplayFast.packedGroup 6 0x3bc01286a5045604ec00584f30946177435d88410fe6022c2b7854f00ca147402484d313290196237861300ab0bfc3798a6b08b60e8201ec361001500ce00580530016000c01983610de601dc0ee831909e6013c34f853502321a9436f85dd0d7620e450681a50b0e20dc50f895d01ee2b744ab80e5157e2dfc1e3803d11ca247c10580a8807b13cc027869f0a6a046435286df0bba1aec41c8a0d034a161c41b8a1f12ba03dc3c0832506b202240c14033809e0d84630811b05fe1bcc03b85b915661d841d08a830f160eac21c8815110e01a423682cf1079002e005813b159a046425181530006002c0e486df0a6a013c34f80ef004a258409d86a512aa21bc0198959007a01941c1812b0632015418b40658232128c0a981c90dbe14d4027869f01de00944b0813b0d4a2554437803309e6161c2ee86bb106e20e44208a1f15ba03dc3f9856f025625c418b80bb0fb62ffc4bb8526807b04642518153009e1a9436f800312aa21bc01989590c26002c0e485350d3e03bc012896102760d4c1e5803d07e204ac30a85710372038c1c5403d8392013c08c86a50dbe128c0a9895510de00cc29a84f30d3e161c2ee86bb106e210c41c88410f022f8c3a78a0d01ee1fcc0ad8b55011615bc040807f0d3602442d686d101a5002e08c84a302a6013c35286df000614d4279869f007e00f43bf88e90bea106c41c8a0d15ba03dc0d2809f17be0c64437895501ca34d45bf800a807b04642518153009e1a9436f800312aa21bc01989590a6a13cc34f8353079600f401a85f5083620dc41c878117c6283456e80f7034a027c5ef83b3011203b408181830aae082c490857b12c100f61a981190946054c02786a50dbe2554437803312b20964035861300ea019401e89610172183449040658232128c0a9804f0d4a1b7c4aa886f0066256429a84f30d3e161c2ee86bb106e20e4420878117c62b7407b8bd90fe6042c1dc83c700ca0224237818301aa02f2019c535004600cc41c403d80ea016c28680a507e206ac62d803d03d101ae1a981190946054c43789550a6a13cc36f86a5009e1a7c0728d35062608ac4ac861300ea052c1398921048602e41bd85dd12c21aec0528837108606fc3c0874f03aa063200ec12f0fc5000e07c800303ce1bcc070806b01461b2c130816c800703e408c801301f2293c02785dd02321a942c3869f0dbe000c27f86bb106e287c4ae883901ee2b74506883f01f218e434f84ff01ca2dfc5d1810901f61bcc2ee858703ce048c07880bb0c521b2c0ef8207032233942568c0f003a21cc2d5869b0112043c40a40f982320014033800302760c640f58ad91599000e0018053017e000e08c8003007d036e0f1801101f201661ac8119148e1e0402784430902016451682bb0942036c25781610fdd040e08c804f0a6a2f8c10981a50b5503fe311841681f3194c06940f78a6618dc07b40b78fae02da018c839141a00c2075cab30fd102fe0f380ff063102de47a811b1259020e29a80ef034a0872034c30b06b213ec35385dd0d3e161c29a83bf0066020c40287ab00d218dc317818b01d603cc07c85ab0112107411c82011001020e24b869d073901a61df85350b0e283c0e387f710021ffc542849709321e043b98287153203cc0418089069e0d24034817902be048410782a1016e04d2041c08308e21122034c2a302f20d3a02bc259017e01d41fc869f10de14d427986bb106e210c41c884110561dcc5068add0b921fcc0d283b907860f1c30b896108fa03943bf83530e06039429a80570b3a04a44fb83b280530fe44aa886f04b200a403488a680531a9c2c385ed0dd218cc34f84ff03922c9c0918837108620e4420883f041e085450f8717141a2b743f987bf0b3627e40c2812502ca0f2401480e70f3204f43cb875b067a040a092c0d916a901a62c385ed0dd218cc34f895510de01d409b8193020e144c53784bd0772166c56e8839164e13a44b0812500d104de2f686e90c661a7c29a84f3164e048c41b88390412083c50f8a0d0b92036456984ac825306fc0e6817d029e0a941518111056207ba052c0750a1a05640ab8d350252224204ec075014a041c136851318b62f0404e41238d3e17743538718821f08e4393409d833607a2032c429013a108a02ec4f30bda1ba434f83bf08ee01940a4840300ba0fbc44587a10b6608ca081c46b02260faa02bc19d0ab2015a00bc0170efd03de1e185c8819b1efc09640c5809e17b4062400f801e040c09c40c39072283456e802a817f1aa435580bc8163061c07f8168809f02c447d810512ca013c1b081771266051419e88b8816302c409f406183e2018408040b184b2013c01b89dd020a259437a8361149e29f408c8039016207ec1018343117229443928101011e27043a089cb07e60dac30d84e308ea186205ac1a90136030a058c23708c20552027c04f020a2594527810512ca03fc32488b90b72043a00cc6f30031013e02780b11172031c08740b1820a25941b08ab3033209a4404404f820a25941b0804f141a20e405a89dd0dd202c40a288b909fe02fc19e8932817f04144b28a4f14fa048c07e80df0e822c9c30a40b1816a2774374804f0fa21efc3e58a47020a25944bf888d11f62cdc16e81190d4a0cec4998a4f14fa00e40fd8b9f06d6208c4a6877b01622dec5cc86d5121e))) (q (q (ReplayFast.packedGroup 6 0x13c31985b9005200cc01d8a7d149e082400e89f50246185406f8096803b29f4111820906c216e4014805309fe048c30a860b003900ee2dc8361125a294c2d18141102900ce00181190dba198c06286a5009e1a7c27986bb106e287c019804710ce21e443682ee8067013c001863306c216e401481190dba13cc029803b00662c3c53e8a4f041203ec0918096807713cc1b085b90052000c08c86dd009e18cc0298033161e29f45278209044603ec091860b0fc500ce27980030cc6031402786330d3e046435286dd0d7620e456e83e5005a20fc3df818510821fcc07b8a0d106e291c5aa80ef0a6a1a5c24c8c6f033e16741e38c45041e16ac01d87548053046c5598c61102900960108119000a000c36e8663018a1a94027869f0c662554437895911d22484012803f09fe1aec41b8841107e1e0452387f30f7e06140148193046a2eb41e581c9004e01945cc8c6b038100a6001804f0c66198c06281190dba1a9434f84ff0d7620fc3df8185106e291c50f882b107200144378955005a03dc01489610aae045469b4029823200144ac895500061b743528663009e13042c9836b1452110c3d083eb10da139c30a8249025e17543ed82d3047d009631986110efe064c5d6802900ad00860128021067a014a015cc8710d500960108119000a000c36e8663018a1a94027869f027600ac4758861017e012427980590d76082410a8837107208843c08a4701ee0092015c02106c22acc09d8119017200142dc8c610fc6204402d80330412012c1104021823202e418f800500061b7433180c5009e25644748961025618cc3bf8bad0052035c02b819280131bd41fc800302321b7433180c50d4a013c34f863309ee1e3c1df8837107217245238a0d15ba14ac637802b01ca079c04d8131001201342c0854f036e1b5c0108b1280c7000c08c8663018a11dc02786330dba1a94011883f0f7e19c4325812d030a21043d7883915ba283427d869f001600b407b83bf19c6083c10a84430b56102438f80e900c501ae47484e70492128c00181190dba198c06286a5009e1a7c05e885b0a2a01d4271865704ea1aec1f38151189620da030c04f0d3e000c08c86dd0bc2084433180c50d4a18cc2ab84e9159220dc41c883f038a20ac5238add0f7e19443a38061015901a600182dd009e084408c86dd0cc60314352869f0c6613cc016841b106e210c41c8841107e291c3b98add01ee1fcc3df81fd03a22f7c2cf8435010e061409683c70ed619446228b39050603440424065800604640278589037501860c28697098e0624387404b8232000c32686dd0cc60314352804f0c660dec0b38b7504620b54025403380060464027869f0c6600cc6474059809e000c319869f0cc6031408c86a50dba13cc35d883915ba0f94016883f0f7e061407b8837148e2e042448b97012a169201dc27b04fe00ea009c04f0d46000c08c837b02ce011400940558006198c0cb40378dea0d84030401b8dea0d84047801a80671fdc50f8a47167a0c8c66b401f8d621ddc3c0882b190e060c43b84cb04f208f2009c04f0006176c2c3830b02321ac43198b4502ce1384427885304721ee43de80d880170efc570878e8007000c08c80050192002c114801f0b760d8437a811f0a220d0c029400b806e000e001822900160d0c45e400b80060464002896914a2007a001c00b0066000c00983650686330439e4013800607e401940038066002c001811900ca004c27f81190dbe0724352804f0d3e177435d88410fe631ac2c38837143e257441c8add10861d3c523883f05fe04ec1b086f30b72015418c831701c2288c51c80fd182e08241b587e307562dec05d80990022016202ac61305fe0d8437980550ec20e8424781af02e10196019813b001604640028003032601944908a39046a0f2c35f80690ae209243068caf11e61c4c1a3838b019620a40508adf081601e2034c86f12aa072427f81190dbe1a94027869f0b0e177435d88371086210441f8a470e9e1fcc5bd8c6b00d2036c4ac406982321a94027869f0dbe13fc2ee86bb10821fcc41c8add106e291c2c3886f032607241fc861300d225842ab8bf30ae602ac323846f0cfa18a40b280e706220584089849d01b901a62828069063612f410483b90ff101a611a8a3901fa0c4c4098a7502f5019619e8032804b0d6401240338066014c00586f314a20382024ca5111e900ce019800b0232001400186df0d4a013c34f819310de00fc12a88e9020e17d4024833b12420c6405983cb12c2155c27480990d760dac1bf837d106e20e4198832f10562b74088812704a22f7c26680af045e0eea024c04f0bea041c437895502321b7c352869f0676248405989610aae13a40f181c50d76048c4ac86530c6e03b429582608067002c08c81ad006600f612c83610b7229ec6308a53051e02dc1da8315017212f4283876e806704640028259001606b400186df0d4a013c4aa803f0efe0d4c1e586bf013a25640118837107e1e045238011006600f449082270c1a051c30a403d912e0c2c0c189af0aa60aec4844033809e046435286df004620fc008883915ba20dc523878110de255434f858700fa009449081e301790096185837b030603fc4d7400b8066002c001803d004a04ec251801a804b0464005801300660464027869f000600f40e486df0a6a) (ReplayFast.packedGroup 6 0x283400485350f6220fc3df8add106e291c00080f5033209a4559881500160232004c1190946054c0008009040a00fa004c001017e29f4527826903022d0a001c00903c20d0c00180010022150c14c401181ea076c06381b2801300240018001033203d40f886f504d208dc559833b102900260018001033203d40f88269001203aa005c04f0bea027c08c86a50d3e13dc1df801b034a0e743188329041a0042001c00302a60004102800a802703cc5e540118232013c2d586fd14522df417384ea8017000c0a98001034e001606388e88007002c08c80050192198c001804f04b20044281850f12c2256430d818f0a1e140c1f9800304b211645a781e48023002c08c8005000216ec25d810d01fa09a4409400b8016000407a87d6801f0a2c13b828e8017033c001c1190006002c00288e88017000c00080f50dea16ec0d986ca80131bd40ae40078452054c0008003003223a2001c0c70003000c08c86dd0d4a013c34f8001000e09641a185e10012002c00981e08017008c23b80cd107d0026000804f0006046436e86a5000e0844154866307f2096430d869f0bc20d0c002803f03260cec083892106360c6400780b3023a0fcc30c40078012004400083f90006046436e8663018a1a94027869f0c660d8400e81e10dea140435d88390042283456e801f0c36002c47a85bb17161b2c08f800702fe11641f981730cbd002e005896f19c5007e37a83610002013c00186330cc616e402f80e10b761b2c0bf8218803b0024008800107f2000c08c86dd0cc60314352804f0c66008c23b883f00421efc3388647003a186c05388e514fa293c2eb806c803b013c00186330002046435286dd004620e41b0805f0b72198c0628477107e1efc33886470042007401e833d0076293c12486b90265007602780030c66000408c86a50dba008c41c836100be00840d6833d007629f452781430c290026008801d03e2000c08c86dd0cc60314027863306c21bd408083a906d60b540048b77002500261b08ab3000216e4630843907561e2c03d8009158d007602780030c66046435286dd0002008c41c801106c2017c0248361027600f4563401180020fe408c800500061b7433180c50d4a013c34f863311d2004400e81e10a021aec41b8a47003e064c2dd8021004a15c430a8249046a0dac0dc86bf175a1b541c5864701420fdc0b5819509a20e7a012c1190d4a013c0018663018a1b74000800511d20044319801d0255008641f87bf10722b7441b8a1f0006046436e8663018a013c34f863309bd007e08c86a5009e1a7c0018663018a1b74000800511d20044319801d03c2140435d883915ba283443789550016006c671820900ce282200ec86f12aa0fe43bf8bad0036064c28885ee8037030c3c740118232001443789550002018c0c98235001f000c08c8663018a000423b804f0c661b743528023107e1efc338864b0466061442087f3106e291c3c084fb000a21bc4aa8bad0796004462f80271672220a000c01d0002033c007804f0d3e000c08c86dd0002178412c801d0027000c33183610dea040401b83170632023c02a8039034207ea007c00104b22b3408c8005003a25640fb8119000a0074027869f00061b7400085e110de255419d8921001e25841088663018a1a9431984e3083620dc4218839107e1e044158a470ee62b743df80ad17be167c03986990786191c328801306320c5c69a8203051a0fda009c353175a0f2c16d8aef0e1e2c8c614400f85961c941278d348003007400181190dba0004009800f11de00d4472899b0dea006c04780b4801f0004009801d0006198c06281190d4a013c34f863306c21bd400781770cc207844338923161e00ec1b581b509f203bc48f8837107220fc1ac8781141a2b7403288770a5231bc1e383c30d5a16ac0378bd88027000400e831f0006198c0098037014d004e000801d001e0cf40f0400f86c21bd40a685b903e22acc63087cf0ada1f8a000c01d023200144ac80011242003c0f081f70232001447486a50006013c0da84f9106e20ac00985710c2a139c12481b9003e25841468c3d07e9007e27389d28027287c08c800511d2000c33180c50d4a013c326855103fd003e08c8005124223a400186dd0cc60314352804f0d3e145405e80750c22334c3078193102601ac27182410d7607fc41b4001863e04ac18f8119000a23a44ac801d0a2a01d400081930b76041c028400182320014474877f07960dec185835312b201d400e851501620c7c437895500061b7433180c50d4a013c34f84a30026139c0108961001e12542718ad50d760f9c41b884310721e044158a47003e211c5068bdb18e20aec0ea8c29022e070c0b186ad1646030410a80f3000200ba010ccd300b5007600e8021004a00a41a1800c80530cec030804f0d3e000c08c86dd0bc2249c4338923125e01a4210892c804b0d840308259004a29f45278a51007207ec1018725110a26f44bc8068804b0cec433892300d21f5c4964021803a0184027869f0006046436e85e1000a2554437895912c201a42108192803b008400181190dba198c06286a5009e1a7c3198025003a23bc4728a7d149e082413780390fd2080c014889f09fe1aec09188370d02291c5cf83f106d62c1c1fb402991ca293c1b08071016e23dc01885b6803b0d8400181190dba)) (q (ReplayFast.packedGroup 4 0x640eb40038946054c000800b0012000c0024009818e23aa001c00d0016002408c86a5009e1a8c00184f30dbe17b435d883f0f7e21043d78839141a20dc50f882b0022010c023809310c2348469b886d0c16017443c4011801a0c7c00481190d4a013c351800309e61b7c2f686bb107e1efc42087f31072283441b8a470946054c01680130a6a07240778b55157e28ec4fc869b078e067c0088c450daa0e1415e82b505722df433980830b321caa009c00b000229f452780fb0801004608c86a5009e1a8c00184f30dbe17b435d8837148e2dec5cc802d001620fc3df84a302a600041748b7d095d003600080c700160974004400b8686002600080090016264444f400b80120004122400980160034251815300020814005800902321a9402786a3000613cc36f85ed0d7621043d788371056005c0088047008234844bd807110f1004608c86a5009e1a8c00184f30dbe17b435d8837148e2dec5cc8839002621043f98535147628343d881a515ba00b40088450802f000407a819904d230b2008c4470911002e08c800b00a600fa005c00b0946054c0008011002e23a2008c001001603d41eb400b8f4e014c08c86a5009e1a8c00184f30dbe17b435d88370eee002c02180450056219a005c1190d4a013c351800309e61b7c2f686bb1072) (ReplayFast.packedGroup 2 0x2a041400280070006064c00080f5033209a468a4005800e00140008204800f000c00080071166031c0b74007800a00040638acc800b0004002834303d9001607a800e8007000425181530006001c12c8005040a2b32002c0030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305139 : (runProg 6 (evenMask 217) (s2305139,get4 s2305139 0) p2305139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h28 h60 h90 h125 h126
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2305139 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3783,(R u1 Z3 1),(R u1 Z3 1)⟩,Z833,Z1830,Z2674⟩,⟨⟨Z264,Z3921,Z264,Z264⟩,Z1032,Z2048,Z2908⟩,⟨⟨Z479,(R Z3998 u127 127),Z479,Z479⟩,Z1227,(R u60 Z2243 60),Z3321⟩,⟨⟨Z668,Z4092,Z668,Z668⟩,Z1571,Z2485,Z3589⟩⟩,⟨⟨⟨Z35,Z3826,Z35,Z35⟩,Z903,Z1866,(R u37 Z2712 37)⟩,⟨⟨(R u71 Z321 71),Z3941,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1100,Z2086,(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨Z520,Z4035,Z520,Z520⟩,(R u28 Z1344 28),(R u37 Z2281 37),Z3357⟩,⟨⟨(R u7 Z714 7),Z4114,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1654 u92 92),Z2565,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3863,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z945,(R u37 Z1907 37),(R u126 Z2797 126)⟩,⟨⟨Z360,Z3960,Z360,Z360⟩,(R u7 Z1149 7),Z2170,(R u126 (R u125 Z3192 125) 126)⟩,⟨⟨Z574,(R Z4053 u93 93),Z574,Z574⟩,(R u60 (R u28 Z1413 28) 60),(R u126 Z2367 126),Z3428⟩,⟨⟨Z761,Z4134,Z761,Z761⟩,Z1728,Z2616,Z3689⟩⟩,⟨⟨⟨Z161,Z3899,Z161,Z161⟩,Z999,(R u37 (R u7 Z1971 7) 37),(R (R Z2858 u117 117) u127 127)⟩,⟨⟨(R u65 Z424 65),(R Z3979 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1197,Z2225,(R u60 Z3271 60)⟩,⟨⟨Z605,Z4071,Z605,Z605⟩,(R u126 (R u90 Z1539 90) 126),Z2408,Z3503⟩,⟨⟨Z794,Z4158,Z794,Z794⟩,Z1761,Z2651,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3789,(R u1 Z15 1),(R u1 Z15 1)⟩,Z864,Z1844,Z2680⟩,⟨⟨(R Z294 u69 69),Z3925,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1076,Z2052,(R u57 Z2914 57)⟩,⟨⟨(R u90 Z483 90),Z4004,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1232,Z2254,Z3327⟩,⟨⟨Z676,Z4096,Z676,Z676⟩,Z1585,(R u57 Z2493 57),Z3610⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u90 Z907 90),Z1870,Z2753⟩,⟨⟨(R u71 Z330 71),Z3946,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1117,Z2138,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z526,Z4039,Z526,Z526⟩,Z1367,(R Z2299 u61 61),Z3384⟩,⟨⟨(R u7 Z725 7),Z4118,(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1658 u92 92),Z2586,Z3652⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3875,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z952,Z1931,Z2807⟩,⟨⟨(R u71 Z366 71),Z3965,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1165 71),Z2193,(R u126 Z3204 126)⟩,⟨⟨Z583,(R Z4057 u93 93),Z583,Z583⟩,(R Z1469 u61 61),(R u126 Z2374 126),Z3452⟩,⟨⟨Z771,Z4140,Z771,Z771⟩,Z1734,Z2630,Z3703⟩⟩,⟨⟨⟨Z181,Z3906,Z181,Z181⟩,Z1006,(R u101 (R u71 Z1997 71) 101),Z2865⟩,⟨⟨Z444,Z3984,Z444,Z444⟩,Z1203,(R u60 Z2229 60),(R u60 Z3281 60)⟩,⟨⟨(R Z621 u5 5),Z4075,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u126 (R u90 Z1545 90) 126),Z2435,Z3519⟩,⟨Z798,Z1773,(R u60 Z2655 60),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3805,(R u65 Z22 65),(R u65 Z22 65)⟩,Z877,Z1849,Z2689⟩,⟨⟨(R u7 Z306 7),Z3929,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1088,Z2060,(R u57 Z2920 57)⟩,⟨⟨Z493,Z4008,Z493,Z493⟩,(R u57 Z1254 57),Z2262,Z3335⟩,⟨⟨Z691,Z4104,Z691,Z691⟩,(R u28 Z1611 28),Z2541,Z3616⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3835,(R u65 Z63 65),(R u65 Z63 65)⟩,Z917,(R u37 Z1880 37),Z2765⟩,⟨⟨Z334,Z3950,Z334,Z334⟩,(R u7 Z1132 7),Z2142,(R u57 Z3012 57)⟩,⟨⟨Z538,Z4043,Z538,Z538⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2336,Z3390⟩,⟨⟨(R u71 Z740 71),Z4122,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2592 u113 113) u122 122),Z3661⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,Z961,(R u101 Z1935 101),Z2815⟩,⟨⟨Z386,Z3969,Z386,Z386⟩,(R u71 Z1174 71),Z2205,Z3231⟩,⟨⟨Z594,(R Z4061 u93 93),Z594,Z594⟩,(R Z1473 u61 61),Z2383,Z3469⟩,⟨⟨Z776,(R Z4146 u127 127),Z776,Z776⟩,Z1751,(R Z2643 u113 113),Z3712⟩⟩,⟨⟨⟨Z185,Z3910,Z185,Z185⟩,(R Z1018 u92 92),Z2022,Z2880⟩,⟨⟨Z455,Z3988,Z455,Z455⟩,Z1215,Z2234,(R u126 Z3304 126)⟩,⟨⟨Z652,Z4083,Z652,Z652⟩,Z1557,Z2459,Z3531⟩,⟨Z803,Z1799,Z2660,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3821,(R u65 Z31 65),(R u65 Z31 65)⟩,Z894,Z1854,(R Z2698 u124 124)⟩,⟨⟨(R u7 Z316 7),(R Z3937 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1095,(R u57 Z2074 57),(R u57 Z2927 57)⟩,⟨⟨Z512,Z4012,Z512,Z512⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R Z2272 u124 124),Z3341⟩,⟨⟨Z704,Z4108,Z704,Z704⟩,Z1634,Z2560,Z3632⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,(R u65 Z69 65),(R u65 Z69 65)⟩,Z932,(R u101 Z1890 101),(R u126 Z2790 126)⟩,⟨⟨(R u7 Z341 7),Z3954,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1143 7),(R Z2165 u105 105),(R u60 (R u28 Z3068 28) 60)⟩,⟨⟨Z545,(R Z4049 u127 127),Z545,Z545⟩,(R u60 (R u28 Z1401 28) 60),Z2347,Z3420⟩,⟨⟨(R u71 Z748 71),(R Z4130 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1712,Z2600,Z3668⟩⟩,⟨⟨⟨Z156,Z3895,Z156,Z156⟩,Z970,(R u101 Z1940 101),Z2829⟩,⟨⟨(R u1 Z395 1),Z3973,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1193,(R (R Z2220 u105 105) u123 123),(R Z3235 u61 61)⟩,⟨⟨(R Z598 u92 92),Z4067,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1508,Z2389,Z3486⟩,⟨⟨Z785,(R Z4152 u127 127),Z785,Z785⟩,Z1755,Z2647,Z3718⟩⟩,⟨⟨⟨Z189,Z3915,Z189,Z189⟩,Z1025,Z2029,Z2896⟩,⟨⟨Z470,Z3992,Z470,Z470⟩,Z1222,(R u60 Z2239 60),Z3317⟩,⟨⟨Z657,Z4087,Z657,Z657⟩,Z1563,Z2468,Z3574⟩,⟨Z808,Z1818,(R u60 Z2664 60),Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3784,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z840 65),Z1839,Z2676⟩,⟨⟨Z267,Z3922,Z267,Z267⟩,(R Z1049 u5 5),Z2049,Z2909⟩,⟨⟨(R u90 Z480 90),Z4000,(R u90 Z480 90),(R u90 Z480 90)⟩,Z1228,Z2250,Z3322⟩,⟨⟨Z673,Z4093,Z673,Z673⟩,Z1572,Z2486,Z3591⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3827,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u90 Z904 90),Z1867,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z322 71),Z3943,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1101,Z2117,(R u57 Z2954 57)⟩,⟨⟨Z522,Z4036,Z522,Z522⟩,(R u28 Z1346 28),(R u37 Z2285 37),Z3359⟩,⟨⟨(R u7 Z720 7),Z4115,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1655 u92 92),Z2567,Z3647⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3864,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z947,(R u37 Z1910 37),(R u126 Z2799 126)⟩,⟨⟨(R u71 Z363 71),Z3961,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1158 71),Z2175,(R u126 (R u125 Z3193 125) 126)⟩,⟨⟨Z576,(R Z4054 u93 93),Z576,Z576⟩,(R u60 (R u28 Z1414 28) 60),(R u126 Z2369 126),Z3430⟩,⟨⟨Z762,Z4135,Z762,Z762⟩,Z1729,Z2618,Z3690⟩⟩,⟨⟨⟨Z162,Z3900,Z162,Z162⟩,Z1000,(R u37 (R u7 Z1973 7) 37),Z2859⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3980,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1198,(R u60 Z2226 60),Z3272⟩,⟨⟨Z609,Z4072,Z609,Z609⟩,(R u126 Z1541 126),Z2415,Z3505⟩,⟨⟨Z795,(R Z4161 u127 127),Z795,Z795⟩,Z1762,(R u60 Z2652 60),Z3741⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3791,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z865,Z1846,Z2683⟩,⟨⟨(R Z298 u69 69),Z3926,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1077,Z2054,(R u57 Z2916 57)⟩,⟨⟨(R u90 Z485 90),Z4005,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u57 Z1248 57),Z2256,Z3328⟩,⟨⟨Z677,(R Z4101 u127 127),Z677,Z677⟩,(R (R Z1603 u93 93) u127 127),(R u57 Z2497 57),Z3613⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3831,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u90 Z908 90),(R u37 Z1873 37),Z2754⟩,⟨⟨(R u71 Z331 71),Z3947,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1126,Z2139,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z529,Z4040,Z529,Z529⟩,Z1384,Z2329,Z3385⟩,⟨⟨(R u71 Z733 71),Z4119,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1659,(R (R Z2588 u113 113) u122 122),Z3653⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3880,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z954,(R u101 Z1932 101),Z2808⟩,⟨⟨(R u71 Z368 71),Z3966,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1169 71),Z2194,(R u126 (R Z3210 u122 122) 126)⟩,⟨⟨Z585,(R Z4058 u93 93),Z585,Z585⟩,(R Z1470 u61 61),(R u126 Z2375 126),Z3454⟩,⟨⟨Z772,Z4141,Z772,Z772⟩,Z1735,Z2639,Z3707⟩⟩,⟨⟨⟨Z182,(R Z3907 u93 93),Z182,Z182⟩,Z1009,(R u101 (R u71 Z1999 71) 101),Z2869⟩,⟨⟨Z447,Z3985,Z447,Z447⟩,Z1209,Z2230,(R u60 Z3282 60)⟩,⟨⟨(R Z625 u5 5),(R Z4078 u127 127),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1553,Z2450,Z3524⟩,⟨Z800,Z1787,(R u60 Z2656 60),Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3806,(R u65 Z23 65),(R u65 Z23 65)⟩,Z880,Z1851,Z2692⟩,⟨⟨(R u7 Z311 7),Z3930,(R u7 Z311 7),(R u7 Z311 7)⟩,Z1089,Z2061,(R u57 Z2921 57)⟩,⟨⟨Z497,Z4009,Z497,Z497⟩,(R u90 Z1331 90),Z2264,Z3337⟩,⟨⟨Z694,Z4105,Z694,Z694⟩,(R u28 Z1619 28),Z2544,Z3618⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3840,(R u65 Z64 65),(R u65 Z64 65)⟩,Z921,(R u37 Z1885 37),Z2766⟩,⟨⟨(R u7 Z338 7),Z3951,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u7 Z1135 7),Z2143,(R u57 Z3013 57)⟩,⟨⟨Z540,Z4044,Z540,Z540⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2340,Z3397⟩,⟨⟨(R u71 Z742 71),Z4123,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u37 (R u1 Z1678 1) 37),(R Z2593 u122 122),Z3663⟩⟩,⟨⟨⟨Z152,Z3884,Z152,Z152⟩,Z964,(R u101 Z1936 101),Z2817⟩,⟨⟨Z387,Z3970,Z387,Z387⟩,(R u71 Z1175 71),(R (R Z2217 u105 105) u123 123),(R Z3232 u61 61)⟩,⟨⟨(R Z595 u92 92),(R (R Z4064 u93 93) u127 127),(R Z595 u92 92),(R Z595 u92 92)⟩,Z1500,Z2385,Z3472⟩,⟨⟨Z777,Z4147,Z777,Z777⟩,Z1752,(R (R Z2644 u113 113) u123 123),Z3713⟩⟩,⟨⟨⟨Z186,Z3912,Z186,Z186⟩,(R Z1020 u92 92),Z2025,Z2881⟩,⟨⟨Z458,Z3989,Z458,Z458⟩,Z1217,(R u60 Z2235 60),(R u126 Z3305 126)⟩,⟨⟨Z653,Z4084,Z653,Z653⟩,Z1559,Z2460,Z3534⟩,⟨Z804,Z1813,(R u60 Z2661 60),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u90 Z895 90),Z1859,(R Z2699 u124 124)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z3938 u127 127),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1097,(R u57 Z2076 57),(R u57 Z2928 57)⟩,⟨⟨Z514,Z4013,Z514,Z514⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),(R Z2273 u124 124),Z3351⟩,⟨⟨Z705,Z4109,Z705,Z705⟩,Z1636,Z2562,Z3633⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R u65 Z70 65),(R u65 Z70 65)⟩,Z938,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),(R u126 Z2793 126)⟩,⟨⟨(R u7 Z342 7),Z3955,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1145 7),(R (R Z2166 u105 105) u122 122),(R u60 Z3073 60)⟩,⟨⟨Z546,(R Z4050 u93 93),Z546,Z546⟩,(R u60 (R u28 Z1403 28) 60),(R Z2353 u62 62),Z3424⟩,⟨⟨(R u71 Z749 71),(R Z4131 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1723,Z2601,Z3670⟩⟩,⟨⟨⟨Z157,Z3896,Z157,Z157⟩,(R u28 Z978 28),(R u101 Z1941 101),Z2830⟩,⟨⟨(R u1 Z396 1),Z3974,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1194,(R (R Z2222 u105 105) u123 123),Z3264⟩,⟨⟨Z599,Z4068,Z599,Z599⟩,Z1514,Z2392,Z3498⟩,⟨⟨Z787,Z4153,Z787,Z787⟩,Z1756,Z2648,Z3719⟩⟩,⟨⟨⟨Z190,Z3916,Z190,Z190⟩,Z1027,Z2031,Z2898⟩,⟨⟨(R u90 Z472 90),Z3993,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1223,(R u60 Z2240 60),Z3318⟩,⟨⟨Z659,Z4088,Z659,Z659⟩,Z1566,Z2470,Z3575⟩,⟨Z811,Z1819,(R u60 Z2665 60),Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3786,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z843 65),Z1842,Z2677⟩,⟨⟨(R Z269 u5 5),Z3923,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R (R Z1073 u69 69) u93 93) u117 117),Z2050,Z2910⟩,⟨⟨Z481,(R Z4001 u93 93),Z481,Z481⟩,Z1229,Z2251,Z3324⟩,⟨⟨Z674,Z4094,Z674,Z674⟩,Z1574,Z2487,Z3593⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3828,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u90 Z905 90),Z1868,(R u37 Z2719 37)⟩,⟨⟨(R u71 Z327 71),(R Z3944 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1102,Z2122,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z523,Z4037,Z523,Z523⟩,(R u28 Z1347 28),(R u37 Z2291 37),Z3372⟩,⟨⟨(R u7 Z722 7),Z4116,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1656,Z2580,Z3649⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z948,(R u37 Z1911 37),(R Z2802 u117 117)⟩,⟨⟨(R u71 Z364 71),Z3963,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1161 71),Z2179,(R u126 (R u125 Z3194 125) 126)⟩,⟨⟨Z579,(R Z4055 u93 93),Z579,Z579⟩,(R u28 (R Z1415 u26 26) 28),(R u126 Z2371 126),Z3439⟩,⟨⟨Z768,Z4136,Z768,Z768⟩,Z1730,Z2619,Z3696⟩⟩,⟨⟨⟨Z164,Z3902,Z164,Z164⟩,Z1002,(R u37 (R u7 Z1974 7) 37),Z2862⟩,⟨⟨Z440,Z3982,Z440,Z440⟩,Z1200,Z2227,Z3273⟩,⟨⟨Z618,Z4073,Z618,Z618⟩,(R u126 Z1542 126),(R (R Z2432 u109 109) u127 127),Z3506⟩,⟨⟨Z796,(R Z4164 u127 127),Z796,Z796⟩,Z1763,Z2653,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3801,(R u65 Z19 65),(R u65 Z19 65)⟩,Z868,Z1847,Z2685⟩,⟨⟨(R u7 Z304 7),Z3927,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1080,Z2055,(R u57 Z2917 57)⟩,⟨⟨(R u90 Z486 90),Z4006,(R u90 Z486 90),(R u90 Z486 90)⟩,(R u57 Z1251 57),Z2258,Z3331⟩,⟨⟨Z678,(R Z4102 u127 127),Z678,Z678⟩,(R (R Z1605 u93 93) u127 127),(R u57 Z2499 57),Z3614⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3832,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u90 Z910 90),(R u37 Z1875 37),Z2757⟩,⟨⟨(R u71 Z332 71),Z3948,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1128,Z2140,(R u57 Z3010 57)⟩,⟨⟨Z531,Z4041,Z531,Z531⟩,(R (R Z1388 u89 89) u92 92),Z2330,Z3386⟩,⟨⟨(R u71 Z736 71),Z4120,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2589 u113 113) u122 122),Z3656⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z956,(R u101 Z1933 101),Z2811⟩,⟨⟨(R u71 Z369 71),Z3967,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1171 71),Z2195,Z3220⟩,⟨⟨Z587,(R Z4059 u93 93),Z587,Z587⟩,(R Z1471 u61 61),(R Z2377 u109 109),Z3455⟩,⟨⟨Z773,Z4142,Z773,Z773⟩,Z1749,(R (R Z2641 u113 113) u123 123),Z3708⟩⟩,⟨⟨⟨Z183,(R Z3908 u93 93),Z183,Z183⟩,Z1012,(R u101 (R u71 Z2000 71) 101),Z2871⟩,⟨⟨Z451,Z3986,Z451,Z451⟩,Z1210,(R u60 Z2231 60),(R u60 Z3283 60)⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),Z4079,(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,Z1555,Z2456,Z3527⟩,⟨Z801,Z1788,(R u60 Z2658 60),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3818,(R u65 Z25 65),(R u65 Z25 65)⟩,Z883,Z1852,(R Z2694 u124 124)⟩,⟨⟨(R u7 Z314 7),Z3931,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1092,(R u57 Z2067 57),(R u57 Z2922 57)⟩,⟨⟨Z500,Z4010,Z500,Z500⟩,(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2267,Z3338⟩,⟨⟨Z701,Z4106,Z701,Z701⟩,(R u28 Z1624 28),Z2547,Z3619⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,Z924,(R u37 (R Z1888 u5 5) 37),Z2769⟩,⟨⟨(R u7 Z339 7),Z3952,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1137 7),Z2158,(R u60 (R u28 Z3065 28) 60)⟩,⟨⟨Z541,Z4045,Z541,Z541⟩,(R (R Z1392 u92 92) u123 123),Z2342,Z3403⟩,⟨⟨(R u71 Z745 71),Z4124,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u101 (R u65 Z1692 65) 101),Z2594,Z3665⟩⟩,⟨⟨⟨Z153,Z3885,Z153,Z153⟩,Z966,(R u101 Z1937 101),Z2821⟩,⟨⟨(R u1 Z389 1),Z3971,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1182,(R Z2218 u105 105),(R Z3233 u61 61)⟩,⟨⟨(R Z596 u92 92),Z4065,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1502,Z2386,Z3477⟩,⟨⟨Z778,Z4148,Z778,Z778⟩,Z1753,(R Z2645 u123 123),Z3715⟩⟩,⟨⟨⟨Z187,Z3913,Z187,Z187⟩,(R Z1021 u92 92),Z2026,Z2884⟩,⟨⟨(R Z464 u26 26),Z3990,(R Z464 u26 26),(R Z464 u26 26)⟩,Z1219,Z2236,(R u126 Z3306 126)⟩,⟨⟨Z654,Z4085,Z654,Z654⟩,Z1560,Z2461,Z3545⟩,⟨Z805,Z1814,(R u60 Z2662 60),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3824,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u90 Z899 90),Z1864,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z319 71),Z3939,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1098,(R u57 Z2080 57),(R (R u57 Z2929 57) u61 61)⟩,⟨⟨Z515,(R Z4016 u127 127),Z515,Z515⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),(R Z2275 u124 124),Z3352⟩,⟨⟨(R u7 Z710 7),Z4110,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1642,Z2563,Z3642⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,Z940,Z1905,(R u126 Z2794 126)⟩,⟨⟨(R u7 Z343 7),Z3956,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u7 Z1146 7),(R (R Z2167 u105 105) u122 122),(R u126 (R u125 Z3186 125) 126)⟩,⟨⟨Z568,(R Z4051 u93 93),Z568,Z568⟩,(R u60 (R u28 Z1404 28) 60),(R Z2354 u62 62),Z3425⟩,⟨⟨(R u71 Z751 71),Z4132,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1724,Z2606,Z3674⟩⟩,⟨⟨⟨Z159,Z3897,Z159,Z159⟩,Z993,Z1957,Z2839⟩,⟨⟨Z410,Z3975,Z410,Z410⟩,Z1195,Z2223,(R u60 Z3269 60)⟩,⟨⟨Z600,Z4069,Z600,Z600⟩,(R u90 Z1537 90),Z2394,Z3500⟩,⟨⟨Z790,Z4154,Z790,Z790⟩,Z1758,(R u60 Z2649 60),Z3721⟩⟩,⟨⟨⟨Z247,Z3919,Z247,Z247⟩,Z1028,Z2034,Z2906⟩,⟨⟨(R u90 Z476 90),Z3994,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1225,Z2241,Z3319⟩,⟨⟨Z663,Z4090,Z663,Z663⟩,Z1568,Z2482,Z3577⟩,⟨(R u1 Z823 1),Z1822,Z2666,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3787,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R Z859 u89 89) u113 113),Z1843,Z2679⟩,⟨⟨Z289,Z3924,Z289,Z289⟩,(R (R (R Z1075 u69 69) u93 93) u117 117),Z2051,Z2911⟩,⟨⟨(R u90 Z482 90),Z4002,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1231,Z2253,Z3326⟩,⟨⟨Z675,Z4095,Z675,Z675⟩,Z1584,(R u57 Z2490 57),Z3596⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3829,(R u1 Z38 1),(R u1 Z38 1)⟩,Z906,Z1869,(R Z2722 u61 61)⟩,⟨⟨(R u71 Z328 71),Z3945,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1116,Z2126,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z525,Z4038,Z525,Z525⟩,(R u28 Z1349 28),(R u37 Z2294 37),Z3382⟩,⟨⟨(R u7 Z723 7),Z4117,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1657 u92 92),Z2583,Z3651⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3868,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z950,(R u37 Z1913 37),Z2806⟩,⟨⟨(R u71 Z365 71),(R Z3964 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1163 71),Z2191,(R u126 Z3200 126)⟩,⟨⟨Z581,(R Z4056 u93 93),Z581,Z581⟩,Z1461,(R u126 Z2372 126),Z3443⟩,⟨⟨Z770,(R Z4139 u127 127),Z770,Z770⟩,Z1732,Z2627,Z3701⟩⟩,⟨⟨⟨Z178,Z3905,Z178,Z178⟩,Z1003,(R u101 (R u71 Z1988 71) 101),Z2863⟩,⟨⟨Z441,(R Z3983 u93 93),Z441,Z441⟩,Z1201,Z2228,Z3274⟩,⟨⟨(R Z620 u5 5),Z4074,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u126 (R u90 Z1544 90) 126),(R (R Z2434 u109 109) u127 127),Z3515⟩,⟨Z797,Z1765,Z2654,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3803,(R u65 Z21 65),(R u65 Z21 65)⟩,Z871,Z1848,Z2686⟩,⟨⟨(R u7 Z305 7),Z3928,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1083,Z2056,(R u57 Z2918 57)⟩,⟨⟨Z488,Z4007,Z488,Z488⟩,(R u57 Z1253 57),Z2260,Z3333⟩,⟨⟨Z690,Z4103,Z690,Z690⟩,Z1606,(R u57 Z2503 57),Z3615⟩⟩,⟨⟨⟨Z61,Z3833,Z61,Z61⟩,Z913,(R u37 Z1879 37),Z2760⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3949,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1129,Z2141,(R u57 Z3011 57)⟩,⟨⟨Z535,Z4042,Z535,Z535⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2333,Z3388⟩,⟨⟨(R u71 Z739 71),Z4121,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2591 u113 113) u122 122),Z3658⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3882,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z958,(R u101 Z1934 101),Z2813⟩,⟨⟨(R u71 Z370 71),Z3968,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1172 71),Z2203,Z3229⟩,⟨⟨(R Z593 u92 92),(R Z4060 u93 93),(R Z593 u92 92),(R Z593 u92 92)⟩,(R Z1472 u61 61),Z2382,Z3458⟩,⟨⟨Z774,Z4143,Z774,Z774⟩,Z1750,(R (R Z2642 u113 113) u123 123),Z3710⟩⟩,⟨⟨⟨Z184,Z3909,Z184,Z184⟩,(R Z1017 u92 92),Z2011,Z2878⟩,⟨⟨Z453,Z3987,Z453,Z453⟩,Z1213,(R u60 Z2233 60),Z3284⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z4080,(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,Z1556,Z2458,Z3530⟩,⟨Z802,Z1791,Z2659,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3820,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u90 Z892 90),Z1853,(R Z2697 u124 124)⟩,⟨⟨(R u7 Z315 7),Z3932,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1094,(R u57 Z2070 57),(R u57 Z2926 57)⟩,⟨⟨Z509,Z4011,Z509,Z509⟩,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),(R Z2270 u124 124),Z3339⟩,⟨⟨Z702,Z4107,Z702,Z702⟩,Z1630,Z2557,Z3620⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,(R u65 Z66 65),(R u65 Z66 65)⟩,Z930,(R u101 Z1889 101),Z2772⟩,⟨⟨(R u7 Z340 7),Z3953,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1139 7),(R (R Z2164 u105 105) u122 122),(R u60 (R u28 Z3067 28) 60)⟩,⟨⟨Z544,Z4046,Z544,Z544⟩,(R (R Z1393 u89 89) u123 123),Z2344,Z3415⟩,⟨⟨(R u71 Z746 71),Z4125,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u101 (R u65 Z1698 65) 101),Z2597,Z3666⟩⟩,⟨⟨⟨Z154,Z3886,Z154,Z154⟩,Z969,(R u101 Z1939 101),Z2824⟩,⟨⟨(R u1 Z392 1),Z3972,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1184,(R (R Z2219 u105 105) u123 123),(R Z3234 u61 61)⟩,⟨⟨(R Z597 u92 92),Z4066,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1503,Z2388,Z3483⟩,⟨⟨Z779,Z4149,Z779,Z779⟩,Z1754,(R (R Z2646 u113 113) u123 123),Z3716⟩⟩,⟨⟨⟨Z188,Z3914,Z188,Z188⟩,(R Z1022 u92 92),Z2028,Z2885⟩,⟨⟨(R u90 Z469 90),Z3991,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1221,(R u60 Z2237 60),Z3310⟩,⟨⟨Z656,Z4086,Z656,Z656⟩,Z1562,Z2467,Z3572⟩,⟨Z806,Z1817,Z2663,Z3775⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3825,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u90 Z901 90),Z1865,(R u37 Z2710 37)⟩,⟨⟨(R u71 Z320 71),Z3940,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1099,(R u57 Z2083 57),(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨Z519,(R Z4034 u93 93),Z519,Z519⟩,Z1341,(R u37 Z2278 37),Z3353⟩,⟨⟨(R u7 Z713 7),(R Z4113 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1653 u92 92),Z2564,Z3644⟩⟩,⟨⟨⟨Z88,Z3862,Z88,Z88⟩,Z944,(R u37 Z1906 37),(R u126 Z2796 126)⟩,⟨⟨(R u7 Z344 7),(R Z3959 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1148 7),(R (R Z2168 u105 105) u122 122),(R u126 (R u125 Z3188 125) 126)⟩,⟨⟨Z573,(R Z4052 u93 93),Z573,Z573⟩,(R u60 (R u28 Z1412 28) 60),Z2366,Z3427⟩,⟨⟨Z758,Z4133,Z758,Z758⟩,Z1726,Z2615,Z3675⟩⟩,⟨⟨⟨Z160,Z3898,Z160,Z160⟩,Z997,(R u37 (R u7 Z1962 7) 37),(R (R Z2856 u117 117) u127 127)⟩,⟨⟨(R u65 Z415 65),Z3976,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1196,Z2224,(R u60 Z3270 60)⟩,⟨⟨Z602,Z4070,Z602,Z602⟩,(R u90 Z1538 90),Z2401,Z3501⟩,⟨⟨Z791,(R Z4157 u127 127),Z791,Z791⟩,Z1760,Z2650,Z3722⟩⟩,⟨⟨⟨Z261,Z3920,Z261,Z261⟩,Z1030,Z2035,Z2907⟩,⟨⟨(R u90 Z478 90),Z3995,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1226,(R u60 Z2242 60),Z3320⟩,⟨⟨Z664,Z4091,Z664,Z664⟩,Z1569,Z2483,Z3586⟩,⟨(R u1 Z825 1),Z1824,(R u60 Z2667 60),Z3782⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305139 ok2305139)
