import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2462740 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3408183) (lf 548899) (lf 548899)) (node (lf 95668720124038) (lf 123158724870216) (lf 95668720124038) (lf 95668720124038)) (lf 1925325) (lf 8781695141208057757862)) (node (node (lf 918828891648401540) (lf 3506533) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228243499) (lf 51133264076883) (lf 69826438324327)) (node (node (lf 2080579607) (lf 1753223) (lf 2080579607) (lf 2080579607)) (lf 7010609527555859234970) (lf 14967087323) (lf 16577781975)) (node (node (lf 14966595743) (lf 102266124582956) (lf 14966595743) (lf 14966595743)) (lf 811075) (lf 53332690051153) (lf 3326211))) (node (node (node (lf 1409392645) (lf 3506497) (lf 1409392645) (lf 1409392645)) (node (lf 10920940892388331913224) (lf 1966159) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 100344827939109294114897932) (lf 15638241481)) (node (node (lf 1187857) (lf 3309935) (lf 1187857) (lf 1187857)) (lf 35737416622121) (lf 121510599237843) (lf 132507192107241)) (node (node (lf 32437673631771) (lf 12482723864) (lf 32437673631771) (lf 32437673631771)) (lf 68723570745373) (lf 68725987057749) (lf 16980599019)) (node (node (lf 53328528777233) (lf 12482797626) (lf 53328528777233) (lf 53328528777233)) (lf 117111747322053) (lf 1013431976714764448) (lf 3293455))) (node (node (node (lf 1105927) (lf 3244363) (lf 1105927) (lf 1105927)) (node (lf 1053937981860438178) (lf 1966294) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1695943) (lf 9224444023324234498218)) (node (node (lf 14027071633) (lf 3473789) (lf 14027071633) (lf 14027071633)) (lf 3959840803) (lf 122610110881943) (lf 974931)) (node (node (lf 51129237069845) (lf 94568469331996) (lf 51129237069845) (lf 51129237069845)) (lf 69823350956091) (lf 139103322218701) (lf 139105067180221)) (node (node (lf 6644080675) (lf 647232) (lf 6644080675) (lf 6644080675)) (lf 8486466157489704943750) (lf 15772442787) (lf 3195163))) (node (node (node (lf 79791760605864921497911300) (lf 3490139) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130304007577771) (lf 17047617662) (lf 130304007577771) (lf 130304007577771)) (lf 132505178546321) (lf 139104396091621)) (node (node (lf 46731190509587) (lf 11543085063) (lf 46731190509587) (lf 46731190509587)) (lf 4228177943) (lf 123709622509781) (lf 1859795)) (node (node (lf 8117414155484147122316) (lf 11543085096) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 35738356260913) (lf 12913153249393756454942) (lf 1148555360443678910)) (node (node (lf 55528088969221) (lf 15033172035) (lf 55528088969221) (lf 55528088969221)) (lf 8560226109437932765320) (lf 1062977070778040516) (lf 3375401)))) (node (node (node (node (lf 1335429) (lf 3522871) (lf 1335429) (lf 1335429)) (node (lf 57727112241189) (lf 138551887888456) (lf 57727112241189) (lf 57727112241189)) (lf 1925339) (lf 1908841)) (node (node (lf 647185) (lf 3424615) (lf 647185) (lf 647185)) (lf 11879702695) (lf 51132995624981) (lf 13503516619794991923246)) (node (node (lf 117658348609670) (lf 15301927012) (lf 117658348609670) (lf 117658348609670)) (lf 9224218816401005428890) (lf 14967070931) (lf 16510681304)) (node (node (lf 12819095703) (lf 109962706092076) (lf 12819095703) (lf 12819095703)) (lf 1859779) (lf 106390194929471084095537184) (lf 3514795))) (node (node (node (lf 4630814725) (lf 3227973) (lf 4630814725) (lf 4630814725)) (node (lf 58827026571307) (lf 17046683727) (lf 58827026571307) (lf 58827026571307)) (lf 14832738501) (lf 7315742819)) (node (node (lf 2214731785) (lf 3391859) (lf 2214731785) (lf 2214731785)) (lf 35737416572945) (lf 121510599237829) (lf 1085498367919587504)) (node (node (lf 10404368998033204142098) (lf 13422362648) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 16980091067) (lf 68725718556749) (lf 17114816731)) (node (node (lf 53330676293657) (lf 13893058618) (lf 53330676293657) (lf 53330676293657)) (lf 125908377247941) (lf 1859683) (lf 3358995))) (node (node (node (lf 581639) (lf 3490125) (lf 581639) (lf 581639)) (node (lf 59926403964965) (lf 126458870415456) (lf 59926403964965) (lf 59926403964965)) (lf 53331750395977) (lf 68726792478765)) (node (node (lf 1543675923) (lf 3383707) (lf 1543675923) (lf 1543675923)) (lf 1466515) (lf 9076798002144061571270) (lf 1007667)) (node (node (lf 85837127663781805736230924) (lf 13087506460) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 69823350956079) (lf 121510330736797) (lf 139104999932092)) (node (node (lf 11208532131) (lf 15033172032) (lf 11208532131) (lf 11208532131)) (lf 99135164195684672269221896) (lf 107598678076773038304280644) (lf 3375389))) (node (node (node (lf 1155085) (lf 3318163) (lf 1155085) (lf 1155085)) (lf 130304007577741) (lf 8855378520966094717072) (lf 139104396091565)) (node (node (lf 46731190509573) (lf 524295) (lf 46731190509573) (lf 46731190509573)) (lf 1396180759832051734) (lf 15101272279) (lf 8389566565)) (node (node (lf 2214846487) (lf 1597480) (lf 2214846487) (lf 2214846487)) (lf 70922862583857) (lf 140202833862875) (lf 9408965512754617893054)) (node (node (lf 15369281699) (lf 15435874371) (lf 15369281699) (lf 15369281699)) (lf 647245) (lf 1062977070777794724) (lf 3506473)))) (node (node (node (node (lf 1335443) (lf 3522875) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 1753167) (lf 26940786647049) (lf 26940786647049)) (lf 6241787981) (lf 57731139051561)) (node (node (lf 1187975) (lf 3457387) (lf 1187975) (lf 1187975)) (lf 12819226795) (lf 51132995510293) (lf 140203907735787)) (node (node (lf 48930482233367) (lf 1966215) (lf 48930482233367) (lf 48930482233367)) (lf 35738222026781) (lf 9224371956933029675162) (lf 8389615707)) (node (node (lf 18144022470681) (lf 14362705964) (lf 18144022470681) (lf 18144022470681)) (lf 55531042054213) (lf 123710025212121) (lf 3178761))) (node (node (node (lf 13221568645) (lf 3342663) (lf 13221568645) (lf 13221568645)) (node (lf 10994736881380318609451) (lf 125358553464916) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 14832738445) (lf 109412288176133265261609002)) (node (node (lf 5436219409) (lf 3252619) (lf 5436219409) (lf 5436219409)) (lf 97318457409680) (lf 990910679573217476) (lf 1085497268139327664)) (node (node (lf 102814874558611) (lf 1753112) (lf 102814874558611) (lf 102814874558611)) (lf 12684992669) (lf 139103322218715) (lf 9372081034554964132026)) (node (node (lf 123705863938193) (lf 125356808634426) (lf 123705863938193) (lf 123705863938193)) (lf 8412670170696942895236) (lf 7181492323) (lf 3277079))) (node (node (node (lf 1630343) (lf 3375445) (lf 1630343) (lf 1630343)) (node (lf 59926672416781) (lf 126459138850916) (lf 59926672416781) (lf 59926672416781)) (lf 12396576851988690042896) (lf 13429720636300764741676)) (node (node (lf 10134659219) (lf 3506559) (lf 10134659219) (lf 10134659219)) (lf 1466533) (lf 9076798002144061472918) (lf 111830139851395718072385586)) (node (node (lf 121506572230805) (lf 116558702215196) (lf 121506572230805) (lf 121506572230805)) (lf 8523341883) (lf 8265136760400524181660) (lf 69826975096895)) (node (node (lf 12013854883) (lf 16912449600) (lf 12013854883) (lf 12013854883)) (lf 119310502125765) (lf 107598678076771388835266596) (lf 3440927))) (node (node (node (lf 42334217674757) (lf 3440993) (lf 42334217674757) (lf 42334217674757)) (lf 8707655931444491223180) (lf 14430150867) (lf 130307497500845)) (node (node (lf 14295408787) (lf 1597575) (lf 14295408787) (lf 14295408787)) (lf 94902964506261946789871642) (lf 15101272265) (lf 8523800679)) (node (node (lf 6375596059) (lf 14227767336) (lf 6375596059) (lf 6375596059)) (lf 11806492703664705601584) (lf 140202833862815) (lf 70926889394241)) (node (node (lf 1026915284114751620) (lf 16912449603) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 745551) (lf 108203214782563847118569510) (lf 3326251)))) (node (node (node (node (lf 1089541) (lf 3375425) (lf 1089541) (lf 1089541)) (node (lf 10920688686960707141640) (lf 15301640271) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 7315497029) (lf 16175145191)) (node (node (lf 1433759) (lf 3211631) (lf 1433759) (lf 1433759)) (lf 16040583343) (lf 102762974726248130400632852) (lf 140203773485231)) (node (node (lf 10330573011789929414664) (lf 17046757502) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 68723570860061) (lf 68725718605909) (lf 8523833403)) (node (node (lf 18143888220177) (lf 16107536428) (lf 18143888220177) (lf 18143888220177)) (lf 46734412128261) (lf 123710025179297) (lf 3162383))) (node (node (node (lf 11074183301) (lf 3457353) (lf 11074183301) (lf 11074183301)) (node (lf 129205167038635) (lf 139652204838996) (lf 129205167038635) (lf 129205167038635)) (lf 647239) (lf 15906726059)) (node (node (lf 10805715081) (lf 3375485) (lf 10805715081) (lf 10805715081)) (lf 1466419) (lf 990910679573102740) (lf 958547)) (node (node (lf 981871590655615122) (lf 1966104) (lf 981871590655615122) (lf 981871590655615122)) (lf 1135011022429847708) (lf 139103053766813) (lf 114852675792889672658288700)) (node (node (lf 123156108116112) (lf 139650460008506) (lf 123156108116112) (lf 123156108116112)) (lf 12027736546106338197510) (lf 15772459235) (lf 3424537))) (node (node (node (lf 40134925950981) (lf 3490133) (lf 40134925950981) (lf 40134925950981)) (node (lf 90673421238057828838834188) (lf 16108011622) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 132506252353741) (lf 132507057873069)) (node (node (lf 14161240211) (lf 10469212167) (lf 14161240211) (lf 14161240211)) (lf 1351829) (lf 53332287332377) (lf 2023603)) (node (node (lf 121506572181645) (lf 126454307012636) (lf 121506572181645) (lf 121506572181645)) (lf 140200551866543) (lf 9298167940976408625308) (lf 115457138711704186097745982)) (node (node (lf 24741763391523) (lf 14227767363) (lf 24741763391523) (lf 24741763391523)) (lf 119311039013061) (lf 130307766132933) (lf 3424547))) (node (node (node (lf 95118293082253) (lf 3375461) (lf 95118293082253) (lf 95118293082253)) (lf 1433647) (lf 14430134419) (lf 9298240007368015970476)) (node (node (lf 14295408773) (lf 1695879) (lf 14295408773) (lf 14295408773)) (lf 105016045559963) (lf 6376087579) (lf 2023655)) (node (node (lf 86441664369572614550798358) (lf 15435874344) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 1597507) (lf 9371954918371161129118) (lf 3227907)) (node (node (lf 6912548903) (lf 13422420040) (lf 6912548903) (lf 6912548903)) (lf 12175328519692063703106) (lf 131407277777095) (lf 3457325))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3424567) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 126455515504774) (lf 125357748158536) (lf 126455515504774) (lf 126455515504774)) (lf 1794255) (lf 9076843046387410583718)) (node (node (lf 918828892453732493) (lf 3539301) (lf 918828892453732493) (lf 918828892453732493)) (lf 7449468971) (lf 48933972369477) (lf 61030076833839)) (node (node (lf 10256524826167014998022) (lf 15033171975) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 9224227824150620029098) (lf 14832853203) (lf 2023657)) (node (node (lf 10671579287) (lf 11543248940) (lf 10671579287) (lf 10671579287)) (lf 1614019) (lf 53332689952801) (lf 3350935))) (node (node (node (lf 2483134469) (lf 3522881) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 1966287) (lf 1400875) (lf 1400875)) (lf 14027432133) (lf 16175145161)) (node (node (lf 1140957193) (lf 3342703) (lf 1140957193) (lf 1140957193)) (lf 35737416605737) (lf 119311307530437) (lf 132507192074417)) (node (node (lf 32437539397651) (lf 524312) (lf 32437539397651) (lf 32437539397651)) (lf 11658900734477227884572) (lf 53332555767837) (lf 16980599003)) (node (node (lf 53330676293661) (lf 13087752250) (lf 53330676293661) (lf 53330676293661)) (lf 125908377215173) (lf 1013431976714698912) (lf 3326223))) (node (node (node (lf 73735) (lf 3260747) (lf 73735) (lf 73735)) (node (lf 1053944579064422562) (lf 16913186940) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1827023) (lf 1941613)) (node (node (lf 14027202705) (lf 3506557) (lf 14027202705) (lf 14027202705)) (lf 3959840787) (lf 119311441649815) (lf 974899)) (node (node (lf 33537319477269) (lf 102265050841116) (lf 33537319477269) (lf 33537319477269)) (lf 4362592303) (lf 123709890863261) (lf 139104127525053)) (node (node (lf 2886000675) (lf 1695808) (lf 2886000675) (lf 2886000675)) (lf 1646665) (lf 8634112179769926238370) (lf 3244315))) (node (node (node (lf 79174032212100) (lf 3211615) (lf 79174032212100) (lf 79174032212100)) (node (lf 95119232770189) (lf 139654889193596) (lf 95119232770189) (lf 95119232770189)) (lf 132506252353681) (lf 132507057823949)) (node (node (lf 15944596496389) (lf 11543830572) (lf 15944596496389) (lf 15944596496389)) (lf 7986470935) (lf 119311441764553) (lf 1859763)) (node (node (lf 8117414157133615890572) (lf 12482723880) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35738356260897) (lf 12913288357932668928030) (lf 1148555360443547838)) (node (node (lf 55528357404677) (lf 15033983072) (lf 55528357404677) (lf 55528357404677)) (lf 8560262138234951729288) (lf 1062977070778040484) (lf 3408169)))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 1597573) (lf 1597573)) (node (lf 26940786663433) (lf 139651399532616) (lf 26940786663433) (lf 26940786663433)) (lf 1053962173398220994) (lf 57731273498697)) (node (node (lf 647199) (lf 3457383) (lf 647199) (lf 647199)) (lf 12819243183) (lf 46734814781461) (lf 13503584176538449985582)) (node (node (lf 18143619768341) (lf 15435874311) (lf 18143619768341) (lf 18143619768341)) (lf 9224227823600260169882) (lf 14967070875) (lf 2056315)) (node (node (lf 14966579351) (lf 11543371820) (lf 14966579351) (lf 14966579351)) (lf 1613893) (lf 106390194929471084095471648) (lf 3522821))) (node (node (node (lf 78582687194285503361908741) (lf 3342661) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 32438613270563) (lf 17047347326) (lf 32438613270563) (lf 32438613270563)) (lf 15906480325) (lf 7315742763)) (node (node (lf 3288473609) (lf 3424627) (lf 3288473609) (lf 3288473609)) (lf 11215841098488869093392) (lf 121510599237781) (lf 8892402629997261095088)) (node (node (lf 10404369013426501148690) (lf 647192) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103916399599773) (lf 51132995575837) (lf 17114816699)) (node (node (lf 53330676293649) (lf 116560715481146) (lf 53330676293649) (lf 53330676293649)) (lf 125908377182341) (lf 6913040483) (lf 3195157))) (node (node (node (lf 1122439) (lf 3178833) (lf 1122439) (lf 1122439)) (node (lf 33538393350181) (lf 16107962464) (lf 33538393350181) (lf 33538393350181)) (lf 53331750395921) (lf 68726792429645)) (node (node (lf 1812111379) (lf 3408255) (lf 1812111379) (lf 1812111379)) (lf 12550824099) (lf 8191327264458147414166) (lf 811091)) (node (node (lf 88521223397525) (lf 109961632350236) (lf 88521223397525) (lf 88521223397525)) (lf 69823350956063) (lf 139103053717661) (lf 1139548160517701820)) (node (node (lf 11476967587) (lf 15301640256) (lf 11476967587) (lf 11476967587)) (lf 99135754527523827993837576) (lf 107598678076773038304280612) (lf 3391773))) (node (node (node (lf 24740152582149) (lf 3342687) (lf 24740152582149) (lf 24740152582149)) (lf 130303739076749) (lf 1728595) (lf 132507057627309)) (node (node (lf 10182728842672787832836) (lf 1105984) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1396180759026647062) (lf 14564384969) (lf 8389566549)) (node (node (lf 6375612447) (lf 13422362664) (lf 6375612447) (lf 6375612447)) (lf 70922862583841) (lf 123710025195679) (lf 70927023841377)) (node (node (lf 11611185285) (lf 15436636262) (lf 11611185285) (lf 11611185285)) (lf 630851) (lf 1892455) (lf 3522857)))) (node (node (node (node (lf 1597587) (lf 3195197) (lf 1597587) (lf 1597587)) (node (lf 57727649128485) (lf 1753295) (lf 57727649128485) (lf 57727649128485)) (lf 7315529805) (lf 1621353597059760200)) (node (node (lf 1302673) (lf 3244397) (lf 1302673) (lf 1302673)) (lf 16040452267) (lf 64327672045589) (lf 140203907735783)) (node (node (lf 48929945346057) (lf 16912449543) (lf 48929945346057) (lf 48929945346057)) (lf 68723839311931) (lf 1810525) (lf 8389615675)) (node (node (lf 35736342749209) (lf 123156845821996) (lf 35736342749209) (lf 35736342749209)) (lf 46734143692805) (lf 123710025212113) (lf 3326217))) (node (node (node (lf 10000375941) (lf 3375433) (lf 10000375941) (lf 10000375941)) (node (lf 102816082665643) (lf 126458065109076) (lf 102816082665643) (lf 102816082665643)) (lf 15906480269) (lf 16040960235)) (node (node (lf 82209907429036952849055752) (lf 3449251) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 131953275027628) (lf 990910679573217428) (lf 974965)) (node (node (lf 120407060603027) (lf 15033171992) (lf 120407060603027) (lf 120407060603027)) (lf 16980091053) (lf 123709890977949) (lf 2072701)) (node (node (lf 88521290514576) (lf 126456320278586) (lf 88521290514576) (lf 88521290514576)) (lf 8412670172895966150788) (lf 6913024035) (lf 3326231))) (node (node (node (lf 1122313) (lf 3391829) (lf 1122313) (lf 1122313)) (node (lf 90671650296583557193433100) (lf 16107995236) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 12396644407632502292496) (lf 13429788191944845393964)) (node (node (lf 10403094675) (lf 3539327) (lf 10403094675) (lf 10403094675)) (lf 1466517) (lf 9076798001593970114710) (lf 2056439)) (node (node (lf 121508719730843) (lf 14362574876) (lf 121508719730843) (lf 121508719730843)) (lf 69823216705567) (lf 9298167940976811344028) (lf 115457138711704186634747998)) (node (node (lf 15235113123) (lf 17046683712) (lf 15235113123) (lf 15235113123)) (lf 128106595147973) (lf 107598678076773038304034852) (lf 3178785))) (node (node (node (lf 42334217805837) (lf 3490145) (lf 42334217805837) (lf 42334217805837)) (lf 8707709976289488486540) (lf 14698586323) (lf 139104127393965)) (node (node (lf 10537312389) (lf 13422362631) (lf 10537312389) (lf 10537312389)) (lf 94905178124558541550665770) (lf 1008925627905638600) (lf 1040503)) (node (node (lf 4228112407) (lf 1753128) (lf 4228112407) (lf 4228112407)) (lf 11806492703664705601568) (lf 140202699612375) (lf 3162371)) (node (node (lf 1368103) (lf 16913031292) (lf 1368103) (lf 1368103)) (lf 876623) (lf 108203214782563297027211302) (lf 3375405)))) (node (node (node (node (lf 872488965) (lf 3408193) (lf 872488965) (lf 872488965)) (node (lf 10920940892388331929636) (lf 15302516836) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 5167947789) (lf 132506789404873)) (node (node (lf 1695903) (lf 3244399) (lf 1695903) (lf 1695903)) (lf 1450033) (lf 102762974708232082422267924) (lf 140203773452463)) (node (node (lf 10330573015638421454856) (lf 10469212184) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 35738221912093) (lf 51133398294557) (lf 8255266875)) (node (node (lf 35736342732825) (lf 138550008840236) (lf 35736342732825) (lf 35736342732825)) (lf 55531042021381) (lf 123709890961617) (lf 3211535))) (node (node (node (lf 13221666949) (lf 3539273) (lf 13221666949) (lf 13221666949)) (node (lf 102816082649251) (lf 15034138720) (lf 102816082649251) (lf 102816082649251)) (lf 778319) (lf 16040943843)) (node (node (lf 11879456905) (lf 3391869) (lf 11879456905) (lf 11879456905)) (lf 483379) (lf 122610110882003) (lf 958515)) (node (node (lf 981886983952629915) (lf 16912449560) (lf 981886983952629915) (lf 981886983952629915)) (lf 1564735) (lf 123709890928845) (lf 114852675792889672121417788)) (node (node (lf 1335331) (lf 548928) (lf 1335331) (lf 1335331)) (lf 127008023060679) (lf 15369789603) (lf 3473689))) (node (node (node (lf 22541666230281) (lf 3539285) (lf 22541666230281) (lf 22541666230281)) (node (lf 90673421238059478307602444) (lf 138553901154406) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 132505178579089) (lf 139104127639781)) (node (node (lf 7748434236364146507923) (lf 10470088732) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103366039732372) (lf 48933972287513) (lf 2056419)) (node (node (lf 6936696433977169445004) (lf 16107405340) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 140200551866527) (lf 1826911) (lf 115457138711701987074490430)) (node (node (lf 55528088969251) (lf 14228676692) (lf 55528088969251) (lf 55528088969251)) (lf 128107668906121) (lf 130307766132901) (lf 3457315))) (node (node (node (lf 112711552868493) (lf 3391845) (lf 112711552868493) (lf 112711552868493)) (lf 3288719399) (lf 14698569875) (lf 9298226494919463764140)) (node (node (lf 954848892909928580) (lf 14227767303) (lf 954848892909928580) (lf 954848892909928580)) (lf 138001394393243) (lf 6107586587) (lf 2023639)) (node (node (lf 10805829787) (lf 1966120) (lf 10805829787) (lf 10805829787)) (lf 565315) (lf 9371950412022486253726) (lf 3252619)) (node (node (lf 3154436131) (lf 13893173320) (lf 3154436131) (lf 3154436131)) (lf 1695949) (lf 127008828350631) (lf 3522861))))) (node (node (node (node (node (lf 1106053) (lf 3473719) (lf 1106053) (lf 1106053)) (node (lf 26940786663461) (lf 126457259802696) (lf 26940786663461) (lf 26940786663461)) (lf 1794243) (lf 9076870068535266164902)) (node (node (lf 139271) (lf 3359079) (lf 139271) (lf 139271)) (lf 7449468967) (lf 48933972369429) (lf 69826438324271)) (node (node (lf 118208171532435) (lf 15033491552) (lf 118208171532435) (lf 118208171532435)) (lf 9224227824150620029082) (lf 16846135515) (lf 2023641)) (node (node (lf 12819095707) (lf 11543273516) (lf 12819095707) (lf 12819095707)) (lf 1630403) (lf 70925010214945) (lf 3449251))) (node (node (node (lf 4630618117) (lf 3547567) (lf 4630618117) (lf 4630618117)) (node (lf 25841543503907) (lf 16912449615) (lf 25841543503907) (lf 25841543503907)) (lf 14832771277) (lf 1080992019110461640)) (node (node (lf 3288473613) (lf 3482023) (lf 3288473613) (lf 3288473613)) (lf 26941055115281) (lf 121510330785941) (lf 132507057856721)) (node (node (lf 50031738724379) (lf 548888) (lf 50031738724379) (lf 50031738724379)) (lf 12685107373) (lf 68725987057741) (lf 16980598971)) (node (node (lf 35736342700049) (lf 109963645616186) (lf 35736342700049) (lf 35736342700049)) (lf 117111478853765) (lf 1013431976446263456) (lf 3457297))) (node (node (node (lf 188423) (lf 3293515) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 17047404670) (lf 1417261) (lf 1417261)) (lf 1958095) (lf 68726792478821)) (node (node (lf 7674638256168252833928) (lf 3539325) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1532083) (lf 122609976631495) (lf 1007715)) (node (node (lf 51131384569877) (lf 10469507100) (lf 51131384569877) (lf 51131384569877)) (lf 4362592287) (lf 139103322218653) (lf 139105000063196)) (node (node (lf 6644129827) (lf 14227767360) (lf 6644129827) (lf 6644129827)) (lf 57729796874309) (lf 1876069) (lf 3277083))) (node (node (node (lf 109960357789828) (lf 3244383) (lf 109960357789828) (lf 109960357789828)) (lf 130303739125925) (lf 8855446076609906966728) (lf 132507057823917)) (node (node (lf 46731190542357) (lf 12482723847) (lf 46731190542357) (lf 46731190542357)) (lf 1396149972701069334) (lf 14564384981) (lf 1728691)) (node (node (lf 1302559) (lf 524328) (lf 1302559) (lf 1302559)) (lf 70922862583869) (lf 12913288357382577569822) (lf 1148555359906676926)) (node (node (lf 11611185315) (lf 15301640259) (lf 11611185315) (lf 11611185315)) (lf 8560262142083443769480) (lf 1044961022799544484) (lf 3424553)))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 1204359) (lf 1204359)) (node (lf 57727649128487) (lf 14227767375) (lf 57727649128487) (lf 57727649128487)) (lf 1679437) (lf 57731273498665)) (node (node (lf 647215) (lf 3539303) (lf 647215) (lf 647215)) (lf 16040468655) (lf 51133264076821) (lf 13503584176538181550126)) (node (node (lf 13745439023113) (lf 15436144742) (lf 13745439023113) (lf 13745439023113)) (lf 1548349) (lf 14698569883) (lf 8523849851)) (node (node (lf 14966841503) (lf 13892943916) (lf 14966841503) (lf 14966841503)) (lf 46734412161093) (lf 106390194929471083827036192) (lf 3547567))) (node (node (node (lf 10000343173) (lf 3211591) (lf 10000343173) (lf 10000343173)) (node (lf 58827831877675) (lf 14363033684) (lf 58827831877675) (lf 58827831877675)) (lf 13758931085) (lf 7449960547)) (node (node (lf 5435957257) (lf 3506547) (lf 5435957257) (lf 5435957257)) (lf 132503030849709) (lf 119311307415701) (lf 1085498367919390896)) (node (node (lf 87421711769747) (lf 1695768) (lf 87421711769747) (lf 87421711769747)) (lf 139100906021037) (lf 68725718556701) (lf 16846250171)) (node (node (lf 87046200935750735069642768) (lf 14362820666) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 7822338331541218279556) (lf 7181475939) (lf 3277077))) (node (node (node (lf 1237127) (lf 3211601) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 138553498501216) (lf 26941055082509) (lf 26941055082509)) (lf 53331750363153) (lf 68726792429613)) (node (node (lf 1812127763) (lf 3441023) (lf 1812127763) (lf 1812127763)) (lf 12550824083) (lf 9076798002144061571222) (lf 811059)) (node (node (lf 88521223397517) (lf 10469629980) (lf 88521223397517) (lf 88521223397517)) (lf 4228341807) (lf 139103053652125) (lf 139104060407996)) (node (node (lf 15235063971) (lf 15435874368) (lf 15235063971) (lf 15235063971)) (lf 99135754527527676485877768) (lf 107598382910851810972958756) (lf 3440925))) (node (node (node (lf 24740957921293) (lf 3375457) (lf 24740957921293) (lf 24740957921293)) (lf 6936768500368374268044) (lf 6107603027) (lf 139104127590605)) (node (node (lf 10182981046450943836164) (lf 1597447) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1396180759831953430) (lf 15101272277) (lf 7852564565)) (node (node (lf 2080595991) (lf 647208) (lf 2080595991) (lf 2080595991)) (lf 70922862469153) (lf 140202833862871) (lf 70927023841345)) (node (node (lf 15369347237) (lf 1966147) (lf 15369347237) (lf 15369347237)) (lf 745549) (lf 108203214782563847118798886) (lf 3195179)))) (node (node (node (node (lf 1597603) (lf 3277117) (lf 1597603) (lf 1597603)) (node (lf 57727112224777) (lf 15033172047) (lf 57727112224777) (lf 57727112224777)) (lf 5436448781) (lf 132506789404901)) (node (node (lf 1433745) (lf 3309933) (lf 1433745) (lf 1433745)) (lf 12819226791) (lf 102762974726248130400632900) (lf 140203907735727)) (node (node (lf 10330320810210796666888) (lf 16912539772) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 33539064438813) (lf 53332555817045) (lf 8523833451)) (node (node (lf 53328528793625) (lf 125355869110316) (lf 53328528793625) (lf 53328528793625)) (lf 55530236715013) (lf 123710025212065) (lf 3178765))) (node (node (node (lf 11074117765) (lf 3408201) (lf 11074117765) (lf 11074117765)) (node (lf 102815948431523) (lf 16107864148) (lf 102815948431523) (lf 102815948431523)) (lf 8707854109071898083468) (lf 15906726115)) (node (node (lf 10805715085) (lf 3187075) (lf 10805715085) (lf 10805715085)) (lf 131953275027600) (lf 972894631594852500) (lf 1007733)) (node (node (lf 120409073885339) (lf 15301640216) (lf 120409073885339) (lf 120409073885339)) (lf 16980091037) (lf 139103053766869) (lf 114852675792889672658419804)) (node (node (lf 123156108132508) (lf 16107651130) (lf 123156108132508) (lf 123156108132508)) (lf 1630279) (lf 7181459491) (lf 3375385))) (node (node (node (lf 22541666164741) (lf 3424597) (lf 22541666164741) (lf 22541666164741)) (node (lf 90673421238059478307651620) (lf 138553766936676) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 12396644407632502259728) (lf 132507057873125)) (node (node (lf 14161191059) (lf 196615) (lf 14161191059) (lf 14161191059)) (lf 1548453) (lf 1777753) (lf 2023651)) (node (node (lf 88521223348365) (lf 123155772080156) (lf 88521223348365) (lf 88521223348365)) (lf 8523341871) (lf 9298167940976811278492) (lf 115457138711704186634747966)) (node (node (lf 8338730055520019054755) (lf 13422362691) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 119311039013063) (lf 130307766132963) (lf 3359011))) (node (node (node (lf 9887797112474236461060) (lf 3514795) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8707709974640019669132) (lf 14295916691) (lf 9298240007368016167084)) (node (node (lf 117108525670533) (lf 13422878792) (lf 117108525670533) (lf 117108525670533)) (lf 94905178124558541550665754) (lf 6376104027) (lf 974951)) (node (node (lf 6375596055) (lf 15033172008) (lf 6375596055) (lf 6375596055)) (lf 11806492703664705503264) (lf 140202699579551) (lf 3187075)) (node (node (lf 2751782947) (lf 17046683715) (lf 2751782947) (lf 2751782947)) (lf 745539) (lf 131407277777123) (lf 3391789)))) (node (node (node (node (lf 2483101701) (lf 3440961) (lf 2483101701) (lf 2483101701)) (node (lf 10920940888539839889416) (lf 15435874383) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 7315628109) (lf 15638257865)) (node (node (lf 1695919) (lf 3260783) (lf 1695919) (lf 1695919)) (lf 26941189365801) (lf 102762974726246480931749908) (lf 8855513644349823500462)) (node (node (lf 10330573015638421438472) (lf 327704) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 68723839311917) (lf 68725718605853) (lf 8255135803)) (node (node (lf 53328528777241) (lf 139649520484396) (lf 53328528777241) (lf 53328528777241)) (lf 97926090784102505085681668) (lf 123709622460577) (lf 3244303))) (node (node (node (lf 13221798021) (lf 3162443) (lf 13221798021) (lf 13221798021)) (node (lf 129205167022243) (lf 15302574180) (lf 129205167022243) (lf 129205167022243)) (lf 909391) (lf 16846282987)) (node (node (lf 14026940553) (lf 3416479) (lf 14026940553) (lf 14026940553)) (lf 417827) (lf 119311441748167) (lf 1007735)) (node (node (lf 981886983952621714) (lf 17046683672) (lf 981886983952621714) (lf 981886983952621714)) (lf 4362592315) (lf 139103322218709) (lf 114852565098911132447113276)) (node (node (lf 2617548835) (lf 1597504) (lf 2617548835) (lf 2617548835)) (lf 7896134315035445444742) (lf 15772475619) (lf 3490073))) (node (node (node (lf 40133852274697) (lf 3211609) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318390292645) (lf 139653412798566) (lf 97318390292645) (lf 97318390292645)) (lf 132506252353737) (lf 130307900350637)) (node (node (lf 1220629) (lf 327687) (lf 1220629) (lf 1220629)) (lf 4228276247) (lf 53332287234073) (lf 2056403)) (node (node (lf 8117414157133615939732) (lf 138548935098396) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015844126878) (lf 69825498701915) (lf 140203773386943)) (node (node (lf 24741763391493) (lf 1753155) (lf 24741763391493) (lf 24741763391493)) (lf 8560262142083443769540) (lf 128108474179749) (lf 3506467))) (node (node (node (lf 95118293049477) (lf 3424613) (lf 95118293049477) (lf 95118293049477)) (lf 4228259887) (lf 8043744303020015894674) (lf 9298240007367613317292)) (node (node (lf 1237015) (lf 14228185172) (lf 1237015) (lf 1237015)) (lf 105015911211163) (lf 8255135771) (lf 17114783975)) (node (node (lf 10805829783) (lf 16912449576) (lf 10805829783) (lf 10805829783)) (lf 581699) (lf 1843297) (lf 3260675)) (node (node (lf 6912532515) (lf 116561655005256) (lf 6912532515) (lf 6912532515)) (lf 1679555) (lf 9076870068535266394310) (lf 3178801))))) (node (node (node (node (node (lf 1204357) (lf 3506487) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 16107765832) (lf 22542605918217) (lf 22542605918217)) (lf 1925315) (lf 9076870067985174806694)) (node (node (lf 253969) (lf 3408231) (lf 253969) (lf 253969)) (lf 11879702699) (lf 51132995625029) (lf 69826438291503)) (node (node (lf 86871553228934) (lf 15301640199) (lf 86871553228934) (lf 86871553228934)) (lf 9224227824150619963546) (lf 14832853147) (lf 1908953)) (node (node (lf 14966579355) (lf 13087637548) (lf 14966579355) (lf 14966579355)) (lf 1728707) (lf 106390194929471084095537232) (lf 3482023))) (node (node (node (lf 4630683653) (lf 3178821) (lf 4630683653) (lf 4630683653)) (node (lf 32438747504683) (lf 16913129596) (lf 32438747504683) (lf 32438747504683)) (lf 15906513101) (lf 7449976939)) (node (node (lf 5435957261) (lf 3359091) (lf 5435957261) (lf 5435957261)) (lf 35737416605713) (lf 117112149942421) (lf 1085498367919587536)) (node (node (lf 10404224882845128286226) (lf 1597464) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12685107357) (lf 68725987057693) (lf 17114816747)) (node (node (lf 53328528744465) (lf 12482895930) (lf 53328528744465) (lf 53328528744465)) (lf 125907571875973) (lf 1013430876934635680) (lf 3490065))) (node (node (node (lf 319495) (lf 3342667) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 125359358771296) (lf 26941055131661) (lf 26941055131661)) (lf 1712209) (lf 59930565189677)) (node (node (lf 1204243) (lf 3359103) (lf 1204243) (lf 1204243)) (lf 1466531) (lf 122609976533143) (lf 1007699)) (node (node (lf 85837127663781805736280084) (lf 10469531676) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8523358271) (lf 139103053717709) (lf 139105000063164)) (node (node (lf 87650737709102135901454371) (lf 1753152) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 44535120437257) (lf 59930162274341) (lf 3326235))) (node (node (node (lf 109960827576454) (lf 3277151) (lf 109960827576454) (lf 109960827576454)) (lf 130303739125901) (lf 8265082710607389065360) (lf 139104396091597)) (node (node (lf 46730922074117) (lf 12483354682) (lf 46730922074117) (lf 46730922074117)) (lf 1396180759832051750) (lf 123709622509769) (lf 1126035161941164210)) (node (node (lf 2214846491) (lf 548904) (lf 2214846491) (lf 2214846491)) (lf 35738356162593) (lf 123710025195735) (lf 1148553160883421374)) (node (node (lf 125905692565667) (lf 15302418532) (lf 125905692565667) (lf 125905692565667)) (lf 8560262142083443753096) (lf 1062975421309026468) (lf 3457321)))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 1335431) (lf 1335431)) (node (lf 57727112241161) (lf 14228774996) (lf 57727112241161) (lf 57727112241161)) (lf 5436448837) (lf 57731273269289)) (node (node (lf 9961593105864873607174) (lf 3211625) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11745452199) (lf 48933972254741) (lf 132507192090855)) (node (node (lf 48929945346069) (lf 1966087) (lf 48929945346069) (lf 48929945346069)) (lf 35738222026797) (lf 16846119067) (lf 8389615723)) (node (node (lf 1318945) (lf 116559775957036) (lf 1318945) (lf 1318945)) (lf 55530505183301) (lf 106390194929469984315408416) (lf 3383707))) (node (node (node (lf 11074084997) (lf 3227975) (lf 11074084997) (lf 11074084997)) (node (lf 10994736874783114616866) (lf 123159530176596) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 15906611405) (lf 7449960491)) (node (node (lf 3288604689) (lf 3539315) (lf 3288604689) (lf 3288604689)) (lf 132503030833297) (lf 121510330671253) (lf 1085498367650955440)) (node (node (lf 102815008792731) (lf 14227767320) (lf 102815008792731) (lf 102815008792731)) (lf 139100906021021) (lf 123709890978005) (lf 16846119099)) (node (node (lf 123705863954589) (lf 123157785346106) (lf 123705863954589) (lf 123705863954589)) (lf 8412634141899923931268) (lf 6778806307) (lf 3211543))) (node (node (node (lf 1368199) (lf 3342673) (lf 1368199) (lf 1368199)) (node (lf 59926672416805) (lf 139653010145376) (lf 59926672416805) (lf 59926672416805)) (lf 12396644407632502292552) (lf 68726792233005)) (node (node (lf 82814444134824463330082835) (lf 3473791) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1548467) (lf 9076770979996205891734) (lf 679987)) (node (node (lf 86322065875085) (lf 13892812828) (lf 86322065875085) (lf 86322065875085)) (lf 4228341791) (lf 9298167940976811344076) (lf 2089087)) (node (node (lf 11476983971) (lf 1966144) (lf 11476983971) (lf 11476983971)) (lf 99135754527527676485861384) (lf 107598678058756990325784612) (lf 3522845))) (node (node (node (lf 24740957888517) (lf 3408225) (lf 24740957888517) (lf 24740957888517)) (lf 8707709976289488486564) (lf 5704933395) (lf 139104127590573)) (node (node (lf 10537312403) (lf 1105987) (lf 10537312403) (lf 10537312403)) (lf 1531963) (lf 14564368585) (lf 2023543)) (node (node (lf 4228112411) (lf 1695784) (lf 4228112411) (lf 4228112411)) (lf 11806208975238779502624) (lf 123710025162911) (lf 70927023611969)) (node (node (lf 15369281669) (lf 1966275) (lf 15369281669) (lf 15369281669)) (lf 876621) (lf 108203214755541699262988326) (lf 3309867)))) (node (node (node (node (lf 873787397950718084) (lf 3350935) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 57727649128457) (lf 15034081376) (lf 57727649128457) (lf 57727649128457)) (lf 6241755205) (lf 15638257893)) (node (node (lf 1695889) (lf 3342701) (lf 1695889) (lf 1695889)) (lf 16040452263) (lf 102762089264516544363790356) (lf 140203773485287)) (node (node (lf 10330573015638421454868) (lf 17046683655) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 68723570860077) (lf 68725987057755) (lf 8523833435)) (node (node (lf 53330676293663) (lf 126455380754476) (lf 53330676293663) (lf 53330676293663)) (lf 55531042086981) (lf 123710025179345) (lf 3195149))) (node (node (node (lf 13221601413) (lf 3424585) (lf 13221601413) (lf 13221601413)) (node (lf 129204227498147) (lf 138552693194836) (lf 129204227498147) (lf 129204227498147)) (lf 663631) (lf 16846266603)) (node (node (lf 14026940557) (lf 3219847) (lf 14026940557) (lf 14026940557)) (lf 131953275011216) (lf 990909030104334484) (lf 958563)) (node (node (lf 120409073868947) (lf 15435874328) (lf 120409073868947) (lf 120409073868947)) (lf 139100905906333) (lf 121510733455517) (lf 114852675792889672658419772)) (node (node (lf 123156108132496) (lf 138550948364346) (lf 123156108132496) (lf 123156108132496)) (lf 12027628456416746422278) (lf 15504023779) (lf 3408153))) (node (node (node (lf 40133852209157) (lf 3473749) (lf 40133852209157) (lf 40133852209157)) (node (lf 90673421238059478307651596) (lf 139653278580836) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 132505178579145) (lf 139104396091627)) (node (node (lf 10403111059) (lf 1105944) (lf 10403111059) (lf 10403111059)) (lf 1548437) (lf 53332287332425) (lf 2023635)) (node (node (lf 121506840682637) (lf 125354795368476) (lf 121506840682637) (lf 121506840682637)) (lf 8523341855) (lf 9298154428528259072156) (lf 115457138711704186634616894)) (node (node (lf 1351717) (lf 13423370312) (lf 1351717) (lf 1351717)) (lf 128107132035271) (lf 128108474425541) (lf 3391779))) (node (node (node (lf 9887797121270329483268) (lf 3539297) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 8707709976289488437388) (lf 14698602707) (lf 8855504637150434525356)) (node (node (lf 14295474325) (lf 1105999) (lf 14295474325) (lf 14295474325)) (lf 94905178124557991190806554) (lf 6376087635) (lf 2089207)) (node (node (lf 6375858207) (lf 15301640232) (lf 6375858207) (lf 6375858207)) (lf 11806492703664571285536) (lf 8265145767599913156766) (lf 3195139)) (node (node (lf 3154452519) (lf 17047249022) (lf 3154452519) (lf 3154452519)) (lf 876611) (lf 128108608643271) (lf 3440941)))) (node (node (node (node (lf 4630585349) (lf 3473729) (lf 4630585349) (lf 4630585349)) (node (lf 10920940892388331929608) (lf 15436734566) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 7315496973) (lf 16175145189)) (node (node (lf 927837191354318982) (lf 3285391) (lf 927837191354318982) (lf 927837191354318982)) (lf 35737416622125) (lf 102762974726248130400518164) (lf 9372022478413690945710)) (node (node (lf 1269787) (lf 11543085080) (lf 1269787) (lf 1269787)) (lf 68723839311901) (lf 53332555767885) (lf 17114833147)) (node (node (lf 35736342732817) (lf 12482773050) (lf 35736342732817) (lf 35736342732817)) (lf 97926681079912863791333380) (lf 1013431976714764496) (lf 3260687))) (node (node (node (lf 7231862348606289805445) (lf 3195211) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 837765199746654370) (lf 15436791910) (lf 837765199746654370) (lf 837765199746654370)) (lf 1712335) (lf 16040943787)) (node (node (lf 11879587985) (lf 3441021) (lf 11879587985) (lf 11879587985)) (lf 417811) (lf 122610110881991) (lf 974947)) (node (node (lf 1286173) (lf 10469310492) (lf 1286173) (lf 1286173)) (lf 35738356244511) (lf 123709890928797) (lf 114852675792886373586534460)) (node (node (lf 2885984291) (lf 13422362688) (lf 2885984291) (lf 2885984291)) (lf 8486430125394151096454) (lf 15504007331) (lf 3522841))) (node (node (node (lf 40134926082057) (lf 3359067) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318390292621) (lf 16913399932) (lf 97318390292621) (lf 97318390292621)) (lf 123709085524113) (lf 139104127639725)) (node (node (lf 46730922074131) (lf 1105960) (lf 46730922074131) (lf 46730922074131)) (lf 3422871575) (lf 1549291054346960968) (lf 2056371)) (node (node (lf 8117414157133615939724) (lf 139648446742556) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 139650795946142) (lf 69825498701855) (lf 1148555360443678942)) (node (node (lf 55528357437477) (lf 1753283) (lf 55528357437477) (lf 55528357437477)) (lf 7969930299079227113608) (lf 130307497435301) (lf 3522851))) (node (node (node (lf 112711552966797) (lf 3457381) (lf 112711552966797) (lf 112711552966797)) (lf 7449485359) (lf 1744981) (lf 1957999)) (node (node (lf 1677910035) (lf 1753095) (lf 1677910035) (lf 1677910035)) (lf 138001528610987) (lf 104576584825608357357961242) (lf 17114783959)) (node (node (lf 12819112095) (lf 17046683688) (lf 12819112095) (lf 12819112095)) (lf 680003) (lf 53332690051161) (lf 3285391)) (node (node (lf 127005338427555) (lf 14362935368) (lf 127005338427555) (lf 127005338427555)) (lf 1794253) (lf 9076870068535266394278) (lf 3359031))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x102a532c3a30961 0x127a533c5390a9a 0xb9a24bc4970d72 0x127e0fc85ed0d9a) (w 0x26c44d583910929 0x6bc04f4a69934a 0x1ca420541af8362 0x22d43fe4a6b8e4e)) (q (w 0x1ffc17447fd8f32 0x29be389873694db 0x1d122abc4090aad 0x22c44204a718a7a) (w 0x29ce00183f90ef2 0xd7253ac0dd05b5 0x102a53bc093012a 0x214a53cc5310a82))) (q (q (w 0x29f640d8a7b917a 0x102a53fc0fd05d1 0x208a540c5350a8e 0x11dc26948238f1a) (w 0x2a16452887e9507 0xc3bcc77b0ef1 0x1ddc45b879a8ef7 0x484543c003011e)) (q (w 0x5240a3806f0246 0x2a2e459881c9513 0x312546c1cd0b85 0x23243ff4a8f8d46) (w 0xb9c549c8191523 0xa8c0fc836f152b 0x23244424a978dea 0x172c2f688791533)))) (q (q (q (w 0x1bd42d581df03f2 0x2a7619e89a49537 0x22ea54fc4630b45 0x2a8e40d8aa1917a) (w 0xdca552c3730e72 0x6a45524aa79546 0x14bc29d840a954b 0x9cc0e582429553)) (q (w 0x1e2442c4aab84ee 0x2ab60d483728f13 0x2ab2557c6650bc5 0xa6c3584ab18ee2) (w 0x19940f685e29567 0x2abe30f8aae956b 0x1e8a55bc5270b11 0x20c43c1c08f0f06))) (q (q (w 0x2ae603c82768f47 0xb6a55dc32705b5 0x22d43c84abd81ee 0x2afe04780610f32) (w 0x1ce2560c8a70da1 0x232445c4ac38a5a 0x1b4439c88a7158b 0x2b1e45e87b6914f)) (q (w 0x1ac2564c4710991 0x19941578277016e 0x2b3646488189597 0x17b2567c1a906e9) (w 0x2b4635b86b303f2 0x1782569c4730dcd 0x29f424b4ad58752 0x22cc4014a7d86de))))) (q (q (q (q (w 0x133256bc8cd1007 0x16dc2ff4ad988e2 0x2b762ad875295b7 0x2b7e0f481ef002d) (w 0x60e0c180d7020d 0x1b9a570c8850bd9 0x13944ff4ae38e4a 0x2b9e46488c695cb)) (q (w 0x2a72404c78d1011 0x22cc4444a9d858a 0x231e56688c69113 0x102a566c6fb13fd) (w 0x12c431b842f0a0a 0x18cc2fe4ae98dce 0x11c423983bd0816 0x178c2f286e70856))) (q (q (w 0x23d44fd89d70b6e 0x2bb623884ce95d7 0x162445d88bd10dd 0x2bbe2ee84b49177) (w 0xdda439c87510e5 0x14f42594af19546 0x2bd60cd892895e7 0x7b450486e91405)) (q (w 0x3f406d4af78666 0x152c3a44af9823e 0x252c57ec72515f7 0xc3c18d8a09134a) (w 0x13b45794aff863a 0x2b9457787089603 0x2bbe23a80f1159a 0x1d1c3a4865f1501)))) (q (q (q (w 0x2c16215874c9607 0x1c8c540840b096e 0x1ba45048b030e42 0xb545778a0303e2) (w 0x4400389fb13ae 0xbd2577c47501e2 0x202c57cc2e915f2 0xdbc40c878f0ffe)) (q (w 0x26941518af5067a 0xcd419489891296 0x1aec35a86b30666 0xc344b589bf08ea) (w 0x3c41648aef05b6 0x1acc19e8af8960f 0x202c3ff86bb0d6a 0x2bac17d80da95f3))) (q (q (w 0x281407e86f90c2e 0x1aec3598a9705d2 0xc3457c89a50ffe 0x2b9438442fb88ea) (w 0x16dc5028ad10c12 0x1cac3b086e70cfe 0xcec1a38a0b0dee 0x221457c89a505f6)) (q (w 0x1c2217dc30d08ea 0x1bdc27688858c3e 0x2b465058a01140e 0xdbc1bb83470ee2) (w 0xc3417d878f1032 0xbee15186e91406 0x13b4575c53f0965 0x66c0d4894b1402)))))) (q (q (q (q (q (w 0x2c2e37b87089613 0xdcc3b8876d15a1 0xcf457c878f1032 0xbec4c48325134a) (w 0x28243748a031612 0x2bbc16d830d160e 0x11d44df892912d6 0x281a17dc2c901e2)) (q (w 0x16e42f1878f8c3e 0x275c2598aa90cba 0x2aa63748a0313f6 0x2b4636b878f0e11) (w 0x14142dd8acd0dcd 0x10a41d58555002e 0x2b4425984b51552 0x1ba450188f513ae))) (q (q (w 0xcc457b8ae51412 0x1792554c2fb0666 0x12d2251c6e10946 0x18645034aef8716) (w 0x281457bc6f90e12 0x2c1e35d8a9715f3 0x1e3e374878f1405 0x1bdc586ca090e12)) (q (w 0xd1c4d28a0b0652 0x25ac5728b07067a 0x2aa65548989061a 0x1b5c19a84ed1619) (w 0x6a4584894b1402 0xb3c55489290336 0x22dc41f4aa9937e 0x23c1fc879b161b)))) (q (q (q (w 0x1ffc46487b4961f 0x2aa616b8aa88fff 0x2b7c214803d075d 0x275c16d84b3096a) (w 0x10ac2054b1191ea 0x1d243a687210e46 0x275c258878f1412 0x4e23c7c70913f6)) (q (w 0x2b445014b13830e 0x1b743a48a090dd2 0x1e3e5668aa90f1e 0x2b462dd8ae90bcd) (w 0x2a0439085c10dcd 0x2b4450186e91412 0x27ec3c784a5095e 0x5c16982d9159a))) (q (q (w 0x275c17d88f501f2 0x1e3e2dd85e4894b 0x1f82252cae50949 0xc0c4d24ad19522) (w 0x66c583833b067a 0x262431c894b15fe 0x2c0c3a38a810a96 0x280c3748a090e92)) (q (w 0xb6c5888adf0dba 0xbec47a89fb13ae 0x25ac49489bf1552 0x2c1a56fcae5094a) (w 0x2824581898915fe 0x5c1d58a030dd2 0xb1c54e8b09096a 0x2b9456f86df0dca))))) (q (q (q (q (w 0x26fc494896b094a 0x27ec4eb82fb1552 0x6a454b42fb91ea 0x29e44c48a01061e) (w 0x196c337833d140a 0x26fc494896b0c2e 0x1c243a48747134a 0xb6c36c86df058a)) (q (w 0x282435d89fb13ae 0x27f43768a030dd6 0x2b3438444a585f6 0x1bac50487470bb6) (w 0x280254ec6ed1406 0x1d3454b8a790352 0x176c1a3830f140a 0x1c2450589a50c2e))) (q (q (w 0x1b4c38f87210e4a 0x25ac4df8929153a 0x275c25281ed1312 0x1bac50486bb13f6) (w 0xbec4fe86ed1406 0x176e214874c894b 0x102c16c866d0bce 0x2a7636d87210e46)) (q (w 0x1c2416985d50dcd 0x10bc2058503159a 0x2a743a387490cb6 0x275c4fd86eb1412) (w 0x27f43768a03094a 0x2b9c43644a585f6 0x1d1c3308a06953b 0x1d3421485e09553)))) (q (q (q (w 0x1c84391840b0cda 0x12943838aa90db6 0x1bac50489fb13ae 0xbec4fe86ed1406) (w 0x1b9c23b89fe894b 0x10ac32d87410816 0x28142db85e50bc6 0x25ac0cd833d152e)) (q (w 0xb3c16a87071252 0x280c35d89fb13ae 0xccc4c4830d0dda 0x269419a894b137e) (w 0x1bac50484a50652 0x2a5a3a0c2fb13fa 0x1c143a04aa9867a 0x1be430b87088e83))) (q (q (w 0x1aec57a8aa8959b 0x269419a894b061a 0x26244df896b0652 0x1bac50484a50666) (w 0x280c3a08acd140a 0xbee17d89fd0dda 0x12964d188e7002d 0x1fdc3a0c8b310f9)) (q (w 0x21f623a80da8fef 0x1fb24edc9db002d 0x19bc3a347ed916e 0x2b96078887c95bf) (w 0x1f023fac8bd0fe9 0x1bfc26647c1916e 0x1d343908a8095d3 0x108c1d94af58e8e))))))) (q (q (q (q (q (q (w 0x12ca57fc3e507c6 0x19a43a34b0388e6 0x96c3fb85d2960f 0x22f443d47f78c9a) (w 0x1fe645287f890f7 0x5243e7c78d0f9d 0x11041f24b0990b6 0x5fc04f4b11887e)) (q (w 0x21d44614b158516 0x21fc4528856962f 0xe0c1c283e29633 0x2c761d185e49637) (w 0xf0258fc8a51181 0x1ce2590c6f90df6 0x1c4c39c4b238d8e 0x1c343268736964b))) (q (q (w 0xeec38084ce964f 0x2cae19e836e9653 0x1d12596c6930ec1 0x10a43a24b2f8e3e) (w 0x16dc2f24b318856 0x1f2e45e87ca9667 0x2cd60f6866f0bc5 0xccc59bc1e505b5)) (q (w 0x2cee2db85e09673 0x9ba59ec291013d 0x2b9c45c4b3f846a 0x2d0e391840a9683) (w 0x1b842594b458e42 0x2d263118708968f 0x2cf25a5c32f0e91 0x2cf6182830902fe)))) (q (q (q (w 0x2d36392872b14c5 0x2d3e2a584710965 0x274a5a8c2350611 0x1bfc3b14b5386a2) (w 0x19844e74b558ada 0xd6c04f4b579396 0xc744c94b5986b2 0xc3c4db4b5b949a)) (q (w 0x2d7e192830496bb 0x178a5b0c83f07f1 0x18ac2e84b638b76 0x2d9e364873896cb) (w 0x2da6379835105d1 0x22fc42ac8b310a9 0x1b0c364875696d7 0x2dbe38c82f296db))) (q (q (w 0x1d663ad86bd0eb1 0x1d6e0c3850b0af1 0x2a605580a906e9 0x6d60da80930371) (w 0xeec59486e10c05 0x195c3338b428373 0x1cda5a1c74d0e92 0x20f41fc4b718e1a)) (q (w 0x22d441347758eea 0x2cb241ec39f107a 0x1b6c3b04b2d8e3e 0x19542dc85e096e7) (w 0x2dde54888b896eb 0x202a5bcc4730961 0xd1c1b84ac5958a 0x159c23b84c896f7))))) (q (q (q (q (w 0x2dfe05f809e96fb 0x2e0606985070271 0x2e0e29e84ed0971 0x1dc40d48af10e6d) (w 0x1d1c2148b44970b 0x183c10e4b439686 0x7e410d4b8783f2 0x1ba45934b898c1a)) (q (w 0x2e2e3628736964f 0x2e36022804705d5 0xcf439b8aa306e1 0x7e41734b8f8e26) (w 0x18740dc4b918dea 0x1c8453c41b98df2 0x172a5c9c74d0e8e 0x1ee25cac73d0d8a))) (q (q (w 0x2e661b78b979516 0x1b6c2dc8a790e89 0x2e6e43a87bc94f3 0x2e7614781cf0485) (w 0x1b741d084e30961 0x7dc1a682e6973f 0x2e8e03f82769743 0x1dfe1fc877f1085)) (q (w 0x882421c30f06e1 0xea42f34ba583ba 0x2ea602f811c974f 0x18843844bab89b6) (w 0x125a5d7c4f1175b 0x6745d44bb18716 0x2ece1c884969753 0x2eca5dac62314c1)))) (q (q (q (w 0x1b2c24d4bb389ae 0x148c5d94bb78b9e 0x13640d481169773 0x2ef63338a609777) (w 0x1f8a5dfc5ab0b91 0x2f0e2e98bc190f6 0x474429cac710a5 0x293c28981a91766)) (q (w 0x28ac4fb8b930e9a 0x2e6408e4ac789b6 0x257c4ce819b0546 0x2b1c18683350666) (w 0x1d32563c05f09b6 0x3944af8a67066a 0x25fc19e8bbd158e 0x1c944dc8721127a))) (q (q (w 0x274c4fb8a2b168a 0x22943dd4a678e3e 0x66c1b94ac78fce 0x210642083f89727) (w 0x1f925e2c3111725 0x2f1e1ba8a8b9516 0xb542ed4bc98442 0x19b436d85e30bc2)) (q (w 0x2f2e568821e8bb7 0x2e425e6c61f14c1 0xaec19e81f91796 0x2d145e685da9797) (w 0x299c52b89f71456 0x3945d445db8e3e 0x2f3630a85e294cf 0x1f925e7c1ed05b5)))))) (q (q (q (q (q (w 0x2a2c1104bd19166 0x109c212874c97a7 0x1e1e3c387e697ab 0x1c223f3c07f04e9) (w 0x200c5c84bd78c3a 0x2ed43844bd9903a 0x282c3698a4509d6 0x4f22edc71f0bb6)) (q (w 0x66c4e94bb5830e 0x2f6c07b895e97b7 0x1b7457a842b096e 0x176c51c8a81168a) (w 0x1c7c515872113ee 0xcd45ed895e97bb 0x1c7c49e871f17ba 0x295c3368ad497b7))) (q (q (w 0x13bc505897f0c22 0x1b6c36986090e12 0x28e44fb8a2b168a 0x12da56ac71f0bb6) (w 0x1c8454086dd05ae 0x28ac2ed8a3915ea 0x2caa540c71f13ee 0x8843f28785103a)) (q (w 0x274c4ce82a303be 0x282c52b805f0666 0xc3454083a10752 0x2d1439289b915ea) (w 0x176c51c89f71456 0x2b5438f893d17b6 0x28ac4fb8b45177a 0x1e6c04747858e3e)))) (q (q (q (w 0x1c7c3c2897e8f37 0x1e363c687be8f0b 0x1ef23dcc8b30f71 0x13745d447bd962e) (w 0x1f9658f887e8f7f 0x1ff4047487f8e6a 0x2a065b584988ffb 0x2efa56ac6cf0931)) (q (w 0xc4c5c74af58722 0x40407f8a86963f 0x2d1636384989657 0x2dae37585210931) (w 0x16c62d885b314e5 0xb6a5c7c8710b1d 0x2ef625a8ba98dca 0x172a5dfc6f914b9))) (q (q (w 0x16ac3068b891782 0x46c5cb837697b7 0xb1419282da97bb 0x2d9e35d8b6697bf) (w 0x1ce2423c84707f1 0x2f8e3898be18a4e 0x29725f2ca990fc1 0x16fc3734be78dea)) (q (w 0x1a4c2fe4be98dfa 0x22c44144beb8dfa 0x22d43b980029053 0x1c343b587568ee7) (w 0x2fbe45f873497db 0x13325f8c63f0481 0x29aa5f9c0fd0ab6 0x2faa4d1c72b1346))))) (q (q (q (q (w 0x1a4c3af4a6b8b6e 0x2fde07e84cc97eb 0x154e2ac83ff0aa5 0x294a2acc4090a9d) (w 0x1b0424c4bf98c9a 0x2ff6363849497f7 0x2c5c39f4bff8e72 0x10fc357485990b2)) (q (w 0x10042ab4b17888a 0x1d9c36987648aaf 0xe0c1c283dc8ecb 0x2b7633f8adc8ecf) (w 0x300628185010991 0x1ac421786330815 0x122c2e74c038d5e 0xa6c3564c058d96))) (q (q (w 0x1a4432c86ac980f 0x2b864648ae09813 0x302e30d86930d5d 0x300a1d9c3830765) (w 0x1c343ab47678ece 0x303633586ac9807 0xc12607c07902b5 0x153a608c5050a0e)) (q (w 0x1b7c1804c13885e 0x2dcc5f54301860e 0x227c3cf43078d26 0x20f641e83f88f3f) (w 0x2dce38083bb09a1 0x134260ac70d0e71 0x1692265c4cb0dae 0x29b2268c443087e)))) (q (q (q (w 0x1a5c3b04a6d9192 0x306633f86a8982f 0x23c3cc88b50fa5 0x306e60284948fa7) (w 0x190c3564c1d8722 0x307e3aa87350cfe 0x1ab2610c6650bd1 0xc0a611c425085e)) (q (w 0x1ce2612c72d0472 0x10c41394a819502 0x14043b14c27885e 0x156c2644c298a0a) (w 0x20fc45b88989857 0x1f0a41fc3f90d12 0x1de609480030ef2 0xc0a616c72d0605))) (q (q (w 0xab404f4c2f846a 0x23245604c31855e 0x2c5605f8b149583 0x2042405c8c91015) (w 0x19fc2f64811904a 0x30d611b826e9867 0xf2a61bc1f90439 0x1ddc0014c398722)) (q (w 0xfe458688628eef 0x1e7c0474b0d8ac2 0x17f261dc7b10f3f 0x168261ec7010776) (w 0x2d1439c4c3f8ada 0x310e2d585ec9883 0x1d6a0c1c04d0305 0x5445c0475b8886)))))))) (q (q (q (q (q (q (q (w 0x2fc61498bf09703 0xefa032c04b00c9 0x111434f43bf870a 0xef61c283bc8d3f) (w 0x15da1e0c3850781 0x110c2bd45778886 0x170e1c485c28af7 0xec2546c3891519)) (q (w 0xe0c1d743b18706 0x11f61c3847c875f 0x8022bcc4430af1 0x111434e4201809e) (w 0x80e02782028d3b 0x41a084c04d0211 0x10fc2324107809a 0x119e21f846688cb))) (q (q (w 0x19a234c43f08d1 0x12c03140678096 0xeb61c183ac80c7 0x40a590c3851641) (w 0x10ec2b14103808a 0x115621b84548ac7 0x114a227c437089d 0x1241db4453886e)) (q (w 0xee602483b8876f 0xe72030c04300c1 0x10ec2b0439d86f6 0x159621d85648ac3) (w 0xe7a344c43d0d11 0x10dc228439f86f6 0x1a2e21e868a88a3 0x2da2346c43d0d19)))) (q (q (q (w 0xb1c59c4b698576 0x6e627581b89673 0x301253cc38914f1 0x10c55f46b98d72) (w 0x2a6e3068a9a957f 0x2aa257fcb1b15fd 0xe0c5a14aa9861e 0x299e26b8a669637)) (q (w 0x20fa2d8c3810b61 0x1ba43fb483f887a 0x2d0e3768bb68fef 0x1d9a595c0451655) (w 0xc545444767962e 0x1e063c080029513 0xaa001c77d0005 0x1e74047402b8f16))) (q (q (w 0x1e2e3cc808e8efb 0x2ca047c7a1011d 0x1e9405947998f4e 0x33e3d480ce8167) (w 0x71a0bcc7d102f1 0x1f6c0e3479d8fae 0x1e963ec81c68f43 0x71a3d3c7d5038d)) (q (w 0x1f7c0e347a98fba 0xfe642283f8838f 0x13fa210c8490841 0x217c27f47d190c2) (w 0x18c6448863089ff 0x1b423eac8a90da1 0x22bc36847d79156 0x1b4645686d08fb3))))) (q (q (q (q (w 0x1e9a067c8c9019d 0x232427f47a79192 0x1f6e452883889ff 0x2ca3eec8a51115) (w 0x22943d040b3914a 0x18c645286308f43 0x10823ccc8750f31 0x21d43e8442190ea)) (q (w 0x1f7e45e880c8fa3 0x1f523cec8bd0f39 0x22cc41b47d5917a 0x1e9645987a4901b) (w 0x1fea3ebc8b30fad 0x20943f547fb904a 0xae412802a8fd7 0x1e2a0e3c825038d))) (q (q (w 0x22dc3cb478b916a 0x1eae45b87aa8f2f 0x1dda409c8b71025 0x22dc5b04777916e) (w 0x20be458882e904b 0xa41bc89f1139 0x21a40474003913e 0xfe643483f8811f)) (q (w 0x1eca3c9c8170f25 0x205c3e347b3902e 0x1fc640b87f08f8f 0x5a3c0c8170f01) (w 0xe0c00b43898712 0xff61fe80168707 0x5a1c3c387002d 0xde400b4407880e)))) (q (q (q (w 0xe161c2801686f3 0x5a202c405002d 0x275c00b481791da 0x21164c380169073) (w 0x5a424c969002d 0x279c00b485f93ee 0x21a64a4801690c3 0x5a43ac9eb002d)) (q (w 0x26f400b488b93be 0x227649380169123 0x5a44fc9f3002d 0x27bc00b48a593c6) (w 0x4e009840a802f 0x102a005c00b0815 0x23c42054015802a 0xede1be83b68817))) (q (q (w 0xeda1dcc37d0771 0x10e41dc43b78872 0xefe22083be8773 0xf021dec4410779) (w 0x110459043c18882 0xde647783789153 0x205a1c2c0510709 0x23e420540418082)) (q (w 0x205e47a88388817 0x212241cc8e31089 0x246442f484591be 0x217e48488609093) (w 0x21d2430c8db10d1 0x24044454869921a 0x222e47e89da90eb 0x2272448c8eb1121)))))) (q (q (q (q (q (w 0x245444f489d91ae 0x229648288a4913f 0x2aa200bc911002d 0x4c44848ab8576) (w 0x196400a885e915b 0xe0c25b48af8cca 0x22ce009888a9163 0x181245ac1370809)) (q (w 0xc22300c6010daa 0x1cbc20288b5059a 0x22f637284b6916f 0xc22464c6dd0969) (w 0x1cbc45b88ed8596 0xb3443e48b78a0e 0x19c1ed84b491df 0x17a42f3803f0dc2))) (q (q (w 0x22d418240678756 0x10ac25b43db8e5e 0x10b425b48b5885e 0x23c645a8c2704e6) (w 0x23d616682cb0809 0xefa47cc5b90dcd 0x23f626584cd0e02 0xc12486c72f0a21)) (q (w 0x152409880130e5a 0x4a488c2cd1822 0x52493c2cd184a 0x2ae24a4c235185a) (w 0x240c54349698656 0x12ca4c3c9e1142a 0x259c54349bd8dba 0x1af417949d792da)))) (q (q (q (w 0x7dc11389db85ce 0x1bcc17349df8576 0x279e5eb89fc93c7 0x27ae0fa81d90431) (w 0x28c44f7c1df0441 0x17c3848acd0c12 0x28cc37c89e70df2 0xa8c40e8a9717a2)) (q (w 0xaec19e8bc50336 0x24bc4e289e7862a 0x27ce4c7895112e2 0x1e66036844d0f31) (w 0x38c3cc89eb1655 0x28bc02f87bf0236 0x277c27584e913fa 0x202c3dc8bd1145a))) (q (q (w 0x206440e88211522 0xcf45e2819b0546 0x135418a8a0d13b2 0x263c4f989c513ef) (w 0x26ac497897112a2 0x2aa630c893893e7 0x1c2255cc6f90e12 0x2d8637c8b218c32)) (q (w 0x2e4455ccab9126d 0xcf41b888191522 0x24841518bb78576 0x1afc3ce4c05923e) (w 0x76411582e7184b 0x277c15d8b2b03ea 0x27544fc8989134a 0x47402a805f00b6))))) (q (q (q (q (w 0x2a4440587b9022e 0xdcc40c881b103a 0xddc5cb811c988b 0x26044d282a300be) (w 0x66c622cc45067a 0x31266028c4781ca 0x1c6c24c852b108d 0xbcc27e86b50d8e)) (q (w 0x1e04595822705e2 0x89e07f80e50576 0x1b9c1df85f70e11 0xb2423c85db099e) (w 0x6ec115884516de 0x15c02e86fb044e 0x45c08e897301fa 0x20744058a7b0f72))) (q (q (w 0x3940cd88191036 0x25f415d833d178a 0x23744b3896b123a 0x31244b0896312da) (w 0xc4418d898080bb 0xeb202ec05d05e3 0x17942f184fd8856 0x312e30b85b71893)) (q (w 0x31364ac8b6112b5 0xdc440c8a911722 0xa8c15d830f067a 0x1744a08943127e) (w 0x10dc1bd8b2a80bb 0x394291858f092e 0x1be437d8a3e989f 0x28744f48b2a98a3)))) (q (q (q (w 0x314e62887090c3a 0x8ac17386bf0f49 0x277c62981f503b2 0x202c54882bb1156) (w 0x16c02a81171032 0xddc40e87b9023a 0x314e0cd80e50546 0x66c54b8bd71365)) (q (w 0x8a4323825498ab 0x146c1cf884103be 0x1b3c24c849b0a56 0x1dcc4138c550d76) (w 0x3941e18b2b0ef6 0x269c4d080ff0546 0x3152114c9ad0df6 0x26b437d8229057a))) (q (q (w 0x206c53d87f518a6 0x47402d80550086 0xddc40e87b9022e 0x8a6072819b0546) (w 0x76438486090435 0x269c4d68b2b0df6 0xcf41a182e11342 0x16c02a8bd10452)) (q (w 0x20743dc8117023a 0x3940cd82a306ee 0x146e6288bd68453 0x14ae5488b91132e) (w 0xaec19e8bc51032 0x1dce60282291302 0x25d42d3845d12f5 0x315603681490a46))))))) (q (q (q (q (q (q (w 0x2eb43048b4312ed 0x315e00e801f0e12 0x2afc11581fb13b5 0x1bec62a8c57044e) (w 0x45c08e89730202 0x1f2c53d887b0f72 0x206c40e8a911016 0x2f14072819b1032)) (q (w 0x259c48e82bb067a 0x25844b1896d11ba 0x25620fdc3c30ee6 0x20645488b910a36) (w 0xaec19e83710a37 0x25044a1893f0546 0x250a02ec05d03f6 0x7ee1788941061e))) (q (q (w 0x188411081df14a1 0x1c24178c6090c3a 0x172a3b9cc510226 0x1d1430e8a510c86) (w 0x83c1038709175a 0x4542ed86b30d7e 0x1dcc5b482e905ca 0x83e62882bb01ca)) (q (w 0x31441078bd714b5 0x136c19e88ab15f2 0x206c43d88191522 0xddc40e8bd10f72) (w 0x2e22107c2a30336 0x18744d889b303be 0x26b437d8709175a 0x20745e8820f134a)))) (q (q (q (w 0xa8c0cd84db06ee 0x1dcc5db89208ee7 0x14ac4c447738546 0xcf45e284db1032) (w 0x1dcc4c0891f0576 0x1c24311897a8ee7 0x136c4b589730df6 0x252a4edc773123a)) (q (w 0xcf426d83710a36 0x246c49f82a30576 0x1744ed89411286 0xee202ec9f303f6) (w 0x271a28dc4390f46 0x1b405947a38df6 0x1f6c1e6851b054a 0x2be615d89df1722))) (q (q (w 0x87415281d91655 0x2be41a682e1043e 0xdf43c380450202 0x1f6c02f83cd0872) (w 0x2be40908178976f 0x5e63ed83cd0092 0x146c37a81f905d5 0x2840bc834f069a)) (q (w 0x1d14352842708d2 0x2edc0248b690bb6 0x156c1e683cf0726 0xaec2d385a1088e) (w 0x202c54887b90c12 0x4743dd87db0f6a 0x8720bcc0e500be 0x89a234c1f503b2))))) (q (q (q (q (w 0x10dc0228c4f069a 0x148c24b837b0b1e 0x187c4874af981ca 0x1594432877b120e) (w 0x4942348af916d2 0x5c41bd83930246 0x2ecc24b8147089a 0x2724291858f0b12)) (q (w 0x29ec3c3887102f2 0x1ee4548880b0f96 0x4743da87b70f76 0x17c384860901ca) (w 0x89a0bcc7a3137e 0x89e02289bb1382 0x1bc1c981dd0055 0x1fac53d8469044e))) (q (q (w 0x146c1e6883b106a 0x2a4440589df1722 0x11402f82bb01ca 0x7dc14e821e844f) (w 0xdf421c83931656 0x20cc23483cd079e 0x273a5dbc05f0fc2 0x313e2ed87450d4a)) (q (w 0x18245db822706a2 0x2da46274227888e 0x89c08c87b51522 0x6440cc89c90b4e) (w 0x26fc02f8179033a 0x5e607287a30e12 0x2efa0c8c7b9171d 0x5e44e842278dee)))) (q (q (q (w 0x125a5c7c99f128a 0x7e41784bb78726 0x273a178c609043e 0x1e8c5dfc7090c46) (w 0x31560fa8b2a989f 0x2a4440582e713be 0x315e02d80550576 0x2512627cc4f171d)) (q (w 0x313c4cf8c59862a 0x1e8c5df89be989f 0x259462784db18b7 0x27cc02e89231306) (w 0x313e3e1812880bb 0x1d5c11584f90ef1 0x1bcc38c8b6f05ea 0x14542b24c5d8576))) (q (q (w 0x1134432858f0b1a 0x21960808b2b0ef6 0x40462e89eb93d6 0x311408d80df01ce) (w 0x254c27489550352 0x1ee45e8887313be 0x2084548880b15ce 0x17c1b88819103a)) (q (w 0x25344a3894b067a 0x1354623894311b2 0x309262fc2a303f6 0x315c0fa81d90456) (w 0x28ec15d833d15f2 0x16c4d689dd1422 0x21cc08e811700aa 0x20844058a7b0f72)))))) (q (q (q (q (q (w 0xddc40c881b103a 0x254c15180e50336 0x135462f84f109d6 0x1acc5fd4af983f6) (w 0x2a241a689de97f7 0x163c03683c508d2 0x1e1c4388149092e 0x2a4440587cb14f6)) (q (w 0x1ed43db87bb0f72 0x27044df805f0f7e 0x148c07288e91376 0x13a44e4834d833a) (w 0x271a544c4d5138e 0x25145448c2589d6 0x2a264cf8c59133e 0x315262cc7eb11a5))) (q (q (w 0x2be45444c5583ee 0x8b441f4c5f93e6 0x1c645b787550aba 0x2fd2630c2bb0de6) (w 0x24e4630893d0bb6 0x163c2c484490ab6 0xc5449285230346 0x24c25fac937067a)) (q (w 0x318e4998c6189d2 0x2b9c26a892917ea 0x202c4ef882110e6 0x2a445c889370df2) (w 0xc5415183711032 0x24c25fac33d0576 0x248c5facbf509d6 0x317c49d89211236)))) (q (q (q (w 0x264262fc05d13e6 0x13540fd8c4709d6 0x247c4c18c659282 0x317e02e89f318be) (w 0x148c2c783c7092d 0x13ac274896b12ea 0x1ee4439811d12e6 0x206c40e882114f6)) (q (w 0x135419e819b178a 0x2594633c91d01ca 0x17462f8963127e 0x54459405d93e6) (w 0x1c8439186731167 0x28d262fc7490e9a 0x2a445c88a3316c2 0xaec19e8bc51032))) (q (q (w 0x31a64d5892f12a2 0x3f443a8385099d 0x19cc5b480150026 0x1b7439087230f0a) (w 0x31ae19987490e9a 0x31ac52d861d1411 0x278a635cc510e12 0x278450a8a4f18aa)) (q (w 0x31545fd82e698db 0x163c24b843706f6 0x15402d8c6d0a46 0x2fee072811d022e) (w 0x1ee45c88bab18d5 0x2f1440c881d1522 0xcf415d80e50336 0x54009886098d7))))) (q (q (q (q (w 0x1c84391867310c3 0x31b619987490e9a 0x1292635cc6b12ba 0x19cc637c0150026) (w 0x1d243a687210e46 0x31ce1dd83de98e3 0x26dc63ac33318e1 0x4c44e4c6b98d6)) (q (w 0x1c8c3398c77802a 0xccc3a4874d0e42 0x31a46358c799276 0x28dc1998c5e98d3) (w 0x4c278881698bf 0x1c8c3398bfb002a 0x1d243a6871f0e42 0xccc0728bab09aa))) (q (q (w 0x2a4453d87b910e6 0x206440d881d1042 0xcf415d819b178a 0x21cc5fd4c6b98da) (w 0x20845488a7b0f72 0x2f1440c881b103a 0x2fee19e82bb0336 0x2822635cc6b18e9)) (q (w 0x1ee45d58a4309d6 0x66c19e8373103a 0x25744db80e50622 0x31a463c8c5f18d6) (w 0x2da462a82e698bf 0x31a61a886f30576 0x2be41078c53188d 0x236c46b8c6b867a)))) (q (q (q (w 0x1740fd88e311ce 0xa8c42148d793e6 0x236e0eb8a749087 0x206a471ca911721) (w 0xc3c1b882f50fbe 0x1a412d49f38546 0x47c40d815f0fea 0xa8c18789f306e2)) (q (w 0x31b6421899894eb 0x4a43e288370d11 0x27cc5b784f9045a 0x20de38c813f061e) (w 0x1d5a63ac6e10991 0x202c5738755106e 0x17fa41bc8431032 0x1d5433f89990c32))) (q (q (w 0xe1263cc81915ce 0x199c3018013002a 0x31e46364c7b8c32 0x7dc41b899718f6) (w 0xb9c07f810103e6 0xcf415d8b9116d2 0x5441c48378de6 0x199c6364c798026)) (q (w 0x2a4440c884318f2 0x1c843918785106e 0x1d3436d86d30e16 0x20de19a833d0e92) (w 0x3340b681dd18b9 0x190c4f98b6914ea 0x1d243a6870b0f0a 0x2a4418782bb027e))))))))) (q (q (q (q (q (q (q (q (w 0x210c40c8ae71016 0x249446a8335067a 0x26d241bc837123e 0x1c8c63789f38cce) (w 0xcd43a4874d0e42 0x3bc09e4837906e 0x20419a816302be 0xfec04b809b0806)) (q (w 0x311a09ec8d7106e 0x7ec5178955041e 0x20de4f38950841f 0x311a46bc94718b9) (w 0x7ec107883709b2 0xbc44f48c56841f 0x1684384820f0c3a 0x20745e882a303f6))) (q (q (w 0x20645488b9118a2 0xbc619e82bb1086 0x235c1788af913ed 0x3fc080843d0ab6) (w 0x2da45c687550eae 0xaec0fd86f30e32 0x2064573880b1522 0x2902178c33d1086)) (q (w 0x16843528a610ada 0x83c62648378b4e 0x206454882bb1722 0x314a107c33d1086) (w 0x28cc4ac8a4909b2 0x1c2441b820f0c3a 0x2a445c88c5103f6 0xcf415d88431032)))) (q (q (q (w 0x83e17887850e8a 0x83c57c89f712a1 0x20642958c44841f 0x2f1463280e50ee6) (w 0x83c4a0898f0336 0x83e19e82bb03f6 0x3012178c6f917ad 0x247c497891b17ea)) (q (w 0x7ec09e8019041e 0x1dcc1148c44841f 0x24840cd8af901ca 0x83c4a189811356) (w 0x1b7c3a4420f83f6 0x3cc0b1803505b6 0xd609e820f066a 0x136409ec76517f5))) (q (q (w 0x253c2688a1706ba 0x110c04d809d141e 0x19cc005420f888a 0x1d243a687210e46) (w 0x134662f83330453 0x4f2107c035041e 0x283c4a785a306ba 0x110c21f809b013a)) (q (w 0x83c26a84d1088a 0x24b4268413d806a 0x134209ec035027a 0x4f601a813d1352) (w 0x288c0098015002d 0x19a45118229041f 0x1d3439087230ce6 0x30e2295c74909a3))))) (q (q (q (q (w 0x1f6c1e547738c22 0x20de08e83930f76 0x4a406580ff022d 0x5740c184cc8197) (w 0x2da246bc0ef08f2 0x3cc0b149e781fa 0x14aa53ac07d13ef 0x8a4638452b866e)) (q (w 0x14ac09e4af99352 0x235c44f4035806a 0xbdc317822f0376 0x1e7c3f787c50196) (w 0xaa415086fb011e 0x157c2ae83751486 0x289448981a909b2 0x1f7c09f82bb1276))) (q (q (w 0x20644038b9b1002 0x1d5c2ad87551522 0x2334379833d0e32 0x39c41b413d9006) (w 0xaa41068c690a36 0x7dc5b481011722 0xaec19e86f305ce 0x1682106c4db00be)) (q (w 0x4f43ab8a4d0ab6 0x233419e86f30e32 0x76c432413d9006 0x46c10e80df01ce) (w 0x29540fc805f1756 0x188c30f8a5b1412 0xdd41508a5f0c32 0x27c448981a909b2)))) (q (q (q (w 0x290a295c609144a 0x14ac52685a10ada 0x4f453186f70e12 0x1e1c5cd88731032) (w 0x24ec40288071522 0x186452f413d867a 0x2e446288a5b0e12 0xcf415d813d0a57)) (q (w 0x2e1a09ec331048a 0x18bc5958689037e 0x2eac17b811b01ce 0x1f1450480cb00be) (w 0x23c3cf84eb1142 0x1d542af855d1486 0x244c37987190eae 0x135415d8a2513e2))) (q (q (w 0x20143c388010fbe 0x200c46688071736 0x302409980128197 0x1fc0dd8467113e) (w 0x5740b1886500f2 0x46c06e80df01ce 0x13ac504805f1756 0x28944f889131486)) (q (w 0x21cc5cd84d5144e 0x297c0658a630afa 0xdd414d82a90542 0xcf449d8a370352) (w 0x2a4440c8807027e 0x23c45086888197 0x1d5417b82830c5e 0x1b6c3af42838e32)))))) (q (q (q (q (q (w 0x29342748a42906f 0x32e19880cb10cb 0x1a446bc44d0165 0x37407381631656) (w 0x207440f87b9023a 0xb9c1ba81f703ea 0xaec3798b69041a 0x8360d4805f067a)) (q (w 0x295430b81ed1665 0x1a9a599c38b0722 0x1fc23386af04d2 0x18441e5426980f2) (w 0x2fac52a83b5171b 0x1eec2df87db156a 0x3740778bab113e 0x1864349826902c6))) (q (q (w 0x8345318b3314be 0x2824526805f0352 0x290c52d84eb09d2 0x4f426a80cb1722) (w 0x24ec51289f11226 0xcc451b833d0576 0x1c22065c33114ea 0x83630e813d89d6)) (q (w 0x290c52d8c511412 0x2a443dc8b911756 0x3945e28819103a 0x28dc065895d0336) (w 0x32e19e82bb1276 0x21e62e808718d1 0x210c40c8a910a55 0x27aa295c33d0576)))) (q (q (q (w 0x47407f80e7010e 0x293402f81a90236 0x135427584e91412 0x244c51b813f0a56) (w 0x2b9c1518a2513e2 0x21cc40e8bd10f72 0x202c18789df1042 0x210c40c8a911486)) (q (w 0x2572043c93b067a 0x266c187808718d6 0x28dc49d89b70196 0x13a45b04035806a) (w 0x8a400a88ac810f 0x1d34339865f1386 0x32e19987490e46 0x2242295c7eb1075))) (q (q (w 0x22b600a80130016 0x1c8439189cf0cce 0x251419a874d0e92 0x26fa4efc9c3033a) (w 0x27ae4e38c5b09d6 0xb6c00a800b03e1 0x195c33086df0e46 0x58c3a687490866)) (q (w 0x2eac4a280dd066a 0x201c5cd89eb14ce 0x31ea219c9c3138a 0x199c36d87230016) (w 0xcd43a687490cae 0x27340f98b611512 0x10cc5c882e70f46 0x270c15d86f3139e))))) (q (q (q (q (w 0x10ce4c189c513be 0x25145448bbf0699 0x1bdc3a4830d066a 0x136421989d30bb6) (w 0x174a1a6c983138a 0x77c37683910c22 0x1d3432186611396 0x2a242788335137e)) (q (w 0x23343ab855b0b42 0x260c400880310f6 0x21c4e644338de6 0x273c2198b91138e) (w 0x27244e282bb0e32 0x136c5c7434d869a 0xcd45448bbf137e 0x176c37b8749061a))) (q (q (w 0x27144c1834d13a6 0x136c0bc434d8196 0x25145448bbf137e 0x260c4e983350dee) (w 0x1e143a4830d138a 0x32e065834d06a2 0x217a0bcc46f0931 0x2c63c434d8026)) (q (w 0x26344cc86670867 0x29d65b08a4893bf 0x2a26152806d04b5 0x33e23780ff019d) (w 0x32e01a80cb1245 0x47408b805b1655 0x16c0d3811c9667 0x15742af8b0e971f)))) (q (q (q (w 0x2fd609482f6977f 0x1e7c3f787c5045e 0x19a43a64bfb811e 0x30260058c6e980b) (w 0x32e01a80cb133d 0x30e630883911685 0x2caa622c4eb1759 0x16ac2f74c4784fe)) (q (w 0x3132629c1f9189b 0x313637a81f90c1a 0xd601a80cb13a1 0x32e2268449177d) (w 0x315e28a851f108d 0x316e2db86170bc5 0x136407285230931 0x317e53d849698bb))) (q (q (w 0x319640d8a7b18b9 0x2552106c6fb0419 0xf3a635c1a90336 0x18cc34e4c6d8722) (w 0x31c60ef85ca98df 0x31e63db8a7b1765 0x299a63dc8830b9d 0x31f6072852318f2)) (q (w 0xd2e1a4834b0ef9 0x31fe2f48a7b1761 0x2182640c67f0bf9 0x136c61c48618016) (w 0x321627489c69907 0x1d22456c9c31159 0xd045e24c87866a 0x22ce00588b29913))))))) (q (q (q (q (q (q (w 0x322e390865b0e95 0x26604c80930569 0x12621a9c3530ead 0x1632646c46d0a2a) (w 0x4c4224c8f888e 0x2eea648c00b002a 0x17fa649cb690ffe 0x25bc6484c958cfe)) (q (w 0x3244333897a9923 0x1d343a487210e46 0x25da64bc93f066a 0x31744bd86ed0c3e) (w 0x1334384897508d6 0x25cc2ad86fb0b42 0x29ec5b4875701fa 0x206440d8a9115ce))) (q (q (w 0x1c6464b8c67178a 0x325e19e891d0de6 0x125c034838b007d 0x30fc4ba40698292) (w 0x25cc02980690a46 0x1f2c53d87b9023a 0x206c40e82d505ae 0x66c0728bc513b6)) (q (w 0xcd402e893f18ce 0x176c3a4830d0666 0x259419e8c9712fe 0x258c48e897112fa) (w 0x2b0201ac03511be 0x1760ed85af0d72 0x1a638c855f06a5 0xd4e1bf83811581)))) (q (q (q (w 0x1d4e21e843b0ea5 0x11b428a855d09fd 0xaa40d2837489ff 0x64c19f837293b7) (w 0xdfc1bd849a98cf 0x32665c88282992f 0x105e24c84170935 0x326e21b843b0b19)) (q (w 0x32761c383890dcd 0x250264fc66f14a5 0x125a650c333066a 0x2512651c411081e) (w 0x10c08d4ca5866a 0x14542c44ca7808a 0xd4e15d83529953 0x2272655c3411085))) (q (q (w 0x87a656c0ef01e6 0xdca657c21b003a 0x86a658c3110346 0x1c8c63b4cb383ae) (w 0x47263bc92d0e42 0x129265ac05b034a 0x172a65bc0ef01e6 0xd543cd4cb983b6)) (q (w 0xcec3b0435786ae 0x256c33089569977 0x26643308994997b 0x327e3348c9e997f) (w 0x199c00a800b0699 0x5a1a6ca531436 0x288c00a800b0026 0x330e330866d1983))))) (q (q (q (q (w 0x331633486731981 0x66602d81990239 0x273a663c4590b45 0xd32664c8ad0cce) (w 0x1c8c456434d9986 0x19843a24ccb8e42 0x24b40058c76999b 0x22ca496c7230e42)) (q (w 0x31de39188b3941e 0x227a667c55b0ead 0x289c00a800b0026 0x3346161877a944f) (w 0x10d21a7c34f05d1 0x6f410f443580fe 0x78411041bd8442 0x17c6364cd380aa))) (q (q (w 0x3356223845d1412 0x1df266bc5bb0711 0x31541744cd9834a 0x7d410d4cdb85ce) (w 0x1545d24cdd83b2 0x337e66e877b174b 0x199c32b87231921 0x11dc3734ce18e9a)) (q (w 0x27944838b0e99c7 0x26145874ce59432 0x32e2673c98b11c2 0xdec24a4cb98b5e) (w 0x71417b4ce986fe 0x3cc45241c59582 0xbd2675c95501de 0x40408d4ced82da)))) (q (q (q (w 0xcc44c94195832a 0xcc44cc4cef92aa 0x6941bb4cf192b6 0x27845874cf38552) (w 0x27b45874cf59206 0x27d45874cf7921e 0x1a143aa4cf9922e 0x33f6236849499f7)) (q (w 0x19441fcc3f91129 0x225615d8b908ca3 0x2d0a668ccd105e5 0x21ec53d839b03c2) (w 0xa841a483709687 0x3406170821e99ff 0x340e46c8947161d 0x341642085af0ef5))) (q (q (w 0x341e34887270ebd 0xd3e15d8101069d 0x2fd25d0c2bb1741 0x9fc41f4bf58c5e) (w 0x59e0b382f49a13 0xb0e161846f0fa9 0x222a685c1c10439 0x9da686c0f301de)) (q (w 0x59c1b94d0f85b2 0x5d42c44167867e 0x16b4638433f82d2 0x344e2db8ab49a23) (w 0x34564ac80ef10d1 0x33d25c2c2a31709 0x215424a4cf5942a 0x215424b4d17917e)))))) (q (q (q (q (q (w 0x49427f4d19917e 0x1bac2908aa489ff 0x346e26c8b6a954b 0x1cd268ec62d1581) (w 0x1bac26c85211a32 0xcc407782da9a33 0x2ebe37b8bae9a3f 0x34564ac80f31a29)) (q (w 0x72462d84fd0bc9 0x17f434d82010012 0x13f637c85b70c06 0x13f234dc4e9187d) (w 0x345c39c4c3f8c2e 0x345e375846d0a32 0x3486072819b1755 0x18ac09487c7108d))) (q (q (w 0xbd406682f305ea 0x117427885a69a47 0x349e2dd8ab49a4b 0x34a62e486cb0929) (w 0x1d92695c3910c22 0x1a4c61f8d2d897e 0x34be0f68c20987f 0x34c624d88530231)) (q (w 0x34ce37d84e90e11 0x17f414bc2970401 0x31c269ac6f90c06 0xa945954d378c9a) (w 0x11a4175821f03ba 0x183c37a81f9170e 0x7843c04d3980be 0x11bc35c884700ba)))) (q (q (q (w 0x192c32286cf0d82 0x2ecc6958d17092a 0x215445c83910c22 0x1bac39c88bf0e82) (w 0x86202ec4d70a42 0x1a4c6964d3b83ae 0x230439b4a6b94d6 0x34b669b864d150a)) (q (w 0xb9a69ec7b910e1 0x7e42f6867f1976 0x2bc439f4d3f8dea 0x350e37084b49a83) (w 0x30326a2c3a30bca 0x238a606c2af08b6 0x2e245ed87e10d76 0xafc3bb48e383be))) (q (q (w 0x191c6884d47857a 0x154071811c8c8f 0x232421489bc81c7 0x344622c85a69193) (w 0xec1d74d498a76 0x353625884b31a97 0xf9a6a7c7dd1009 0x5f40834d5188ba)) (q (w 0x355663e8a549aa7 0x31f4504862314bd 0x297a6abca4d12fa 0x355e6ab8a550c3e) (w 0x21cc08b8bf30b11 0x190c6034d599736 0x172410f8cd50cfe 0x21ec3c387db0bda))))) (q (q (q (q (w 0x1ed43db87bb1532 0x274266ac5ab0dda 0x1bd40fc8cd51a42 0x295426d805f0722) (w 0x187c52d897d1412 0x355c30486190c46 0xedc417884099ab 0x1dc3cb879a9aaf)) (q (w 0x1de0a3814902de 0x2ab23cbccd514bd 0x188c1df4aad8ede 0xc1266ac7090c32) (w 0x30ba6adc2cd0262 0x2c642e94c2f8596 0x1bb41c886111766 0x1ddc41683b69abb))) (q (q (w 0x357e360846f0bde 0x358637d84e51591 0x2a941b986c91529 0xdca6b1c1a90dea) (w 0x26b26b2c345032e 0x177c3a54d678df6 0x151c6044d69896e 0x1c8c1d48c089ad7)) (q (w 0x35a66458d69096e 0x2ab26b6c7851999 0x26a46b44d6f9046 0x1c8432d87469ad3) (w 0x35a429a85471812 0x7a425284751352 0xdda6b4c2d503de 0x17c3078bd397a6)))) (q (q (q (w 0x13bc49089a50352 0x2e1c56689b29ae3 0x2c2c4dc4d7380be 0x2f4440e836f068e) (w 0x250c4d2819b1ae6 0x12d457583a30bba 0x23f22eec1d709da 0x26b46b9c0fd0ab6)) (q (w 0x137402f811b0b12 0x12cc1d18513134a 0x35d64d788e7096a 0xef44d985b71a69) (w 0x13bc38384e51ae2 0x20843dc88731aea 0x1dc40d48377103a 0xc7415185dd135e))) (q (q (w 0x35a44db899f1242 0x258c4c084a508ea 0x75c0f781ed03d2 0x13944d645dd91ce) (w 0x12d41d584a49ad3 0x35c637282c9058e 0x12d46bac4711359 0x268c5f44d779ad2)) (q (w 0xd1c0fc89b91366 0x1ed454882e905d6 0x1aec35989a90236 0x133c56683be9af3) (w 0x35e407e89ad0df6 0x35c44cf81a91aea 0x269402f84dd0752 0x24844b18d770746)))))))) (q (q (q (q (q (q (q (w 0x35e647389af1ad2 0x141c47e81870275 0x3f443e89ad02a6 0x1b9a09dc47511ce) (w 0x26cc37b89a30b6e 0xbac1a381f91372 0x46c3da8a9105d2 0x129423a84b30276)) (q (w 0x269426e805f1af2 0x35dc1d183ab0752 0x24840d48d7105b6 0x26bc6b4899f12c6) (w 0x177435d86b31352 0x54e545821e8277 0x178c43ec61f1369 0xce4604865d0b72))) (q (q (w 0x12cc5808aeb0a5e 0x35d41d484ed1352 0x4ec2768d7105b6 0x19746044d778bba) (w 0x14bc29d85e70672 0x2e0c25c8d430a7e 0x13b46b882db1aee 0x4ee4d485dd0276)) (q (w 0x26a432d866d1811 0x177600381068673 0x12cc0c58429075e 0x1bec27284c9099e) (w 0x4ec47383bf135a 0x35c632b89b49707 0x2e0c6b48b611369 0x1b9c16787469707)))) (q (q (q (w 0x1bdc3b0863b0c66 0x1c8419d83471372 0xccc54b89809aef 0x195c4d98747061a) (w 0x26d439086bb16c2 0x267c4d781a31aee 0x152c604894312c6 0x13bc1d084b30a6a)) (q (w 0x26dc58089a91706 0x4ee09d89b10dd2 0x4ee09d8d690969 0x2b1e1108ac70235) (w 0x30225c1c61100be 0x188c4da4d719ae2 0x35d409d4d77934a 0x35e629e87488277))) (q (q (w 0x1d243a385310671 0x35f62a0874c9af7 0x1c8c39083391812 0xdba19cc9a91af6) (w 0x34cc4d64d7b903a 0x1bb44d8887d1aff 0x26c26c0c13b1356 0x26ac376887d90fa)) (q (w 0x2a4c1ba4d838276 0x10a42f44d859722 0x30a419a82d50aa2 0x176c37b8ccd0e8e) (w 0x26ac19d83471372 0x2a5c4d94d878cc2 0xccc16a898118b6 0x24840d486bb061a))))) (q (q (q (q (w 0x26d46c38661135e 0x26c46c0899f1b06 0x26ac37589b70dda 0x1b6c2f04d818276) (w 0x2c6e33087471636 0x26c44d489b51b02 0x26ac37589b70dda 0x4ee4b18d830276)) (q (w 0x360637b871f0dcd 0x35ae4d485351ad5 0x360e2dd81e91639 0x17926c4cd670e11) (w 0x26c425685bb03d2 0x4ec37586e91356 0x36366b48d889b17 0x1bb416b8b1b1361))) (q (q (w 0x4ec4d48d8d1356 0x36266c48d8b136e 0x26d26c5c4f10e11 0x1c846b54d899b12) (w 0x1d226c6c7470e9a 0x35ac00a8d8f8e46 0x26a46c686670cae 0x26c437689ab05ae)) (q (w 0x26d46c4813b0c3e 0x26dc374887c9b23 0x129243ecd891b22 0x21f409d80f101f2) (w 0x187c16b8b1a894b 0x1bac37689b71362 0x4ec4d484a51356 0x12963908c088277)))) (q (q (q (w 0xce209dc13b1369 0x26d430f85e305aa 0x302219cc9a914f2 0x1d3439187210a82) (w 0x35da43ec9a90e8e 0x4ec2d585cf0722 0x35de42b8a850c12 0x66c24c8853022d)) (q (w 0x6060c0857a9b13 0x26922bdc6191369 0x1f8c311887b1906 0x26cc6bb8b89136a) (w 0x77c15180e50af6 0x258c4c089431242 0x267c6bf8333066a 0xce643e83391362))) (q (q (w 0x14f43a282d71379 0x21f419c89ab09da 0x15042988d708673 0x302243ec3391352) (w 0x1d24391872113e6 0x21f643e83391352 0x2f6c2bdc57b1365 0x26044b181df0546)) (q (w 0xce4321899f0276 0x21f643e83331362 0xce443e86611369 0x21f658c84948673) (w 0x26044f9c2a311c5 0xce619c8d7e9633 0x35c617587ff0231 0x129209ec6fb0279)))))) (q (q (q (q (q (w 0x1d343a385390a9a 0x1b743a344a59352 0x35ac6c78c089aef 0x26a46c686570cce) (w 0x363626b858e9aff 0x26b257ccaf91301 0x13bc5eb4d8f827a 0x14d43a44bd78df2)) (q (w 0xf41d64d918e46 0x30ce61987609b27 0x26ac6c380e514f9 0x333426a85131ad6) (w 0x1b6c2dc838b0e12 0x178c2f482a30daa 0xcd416a89811286 0x198458d830d0666))) (q (q (w 0x6a44da89a90c3e 0x267c19c89af1242 0x1b3c3608cda94fb 0x39462e81991b0f) (w 0x26cc2de8d6b1356 0x1ee45e880e31712 0x206c40e8a9114f6 0x26844d3836f1032)) (q (w 0xce44d781a90276 0x2f942f64d95933e 0x1bd40fc860d1712 0x1d8433f86931366) (w 0x365419d83471372 0x26044a182a303be 0x1d143a38333066a 0x26d44cf85a90db6)))) (q (q (q (w 0x363c2794be59242 0xb3c6b58d810976 0x1d8c3a287470d22 0xd1c4dc87850ec2) (w 0x26d44cf83390676 0x31944d54d6b8e12 0xa8c23584a106de 0xb3c4c089430dce)) (q (w 0x1d143a38333066a 0x26bc49081a90276 0x31b2250c99f0672 0x26ac223805f0c22) (w 0x13ac27286a7134a 0x20343aa89ad0cfe 0x2ab440c881d15ce 0x1c2c3c2876f0de6))) (q (q (w 0x26bc5f28d6b0942 0x24844da899f0672 0x1c2426a8a7d1362 0x1b3408682e88943) (w 0x172c11081f71666 0x77c10d8cdd19a6 0x18446c789a49667 0x26844d386f31666)) (q (w 0x4ec15189af0352 0x2a4443d87b917a2 0x2ab440c881b103a 0x26b2599c9af068e) (w 0x26e4349875f0ae6 0x77c5ed89b31666 0x30244c087230546 0x190c32b86670cd2))))) (q (q (q (q (w 0x26d409d89a90942 0x26c44cf83391242 0x128638484d514fa 0x19a4604853903f5) (w 0x1d1c3a486570cce 0xc344da899f1352 0x1d544638ace9667 0x1a9c358867f0536)) (q (w 0x1bcc1a3866717aa 0x1c843c28c090ede 0xc34599870b0e46 0xce44d789a90942) (w 0x128649089b5133e 0x12944d58c7d1285 0x26d419c89af1afe 0x2f4410d44a59242))) (q (q (w 0x260440e82a303be 0x26bc1868333155a 0x2c62463c99f0672 0x231c25286430cd2) (w 0x1824490899f068e 0x26cc0fc8623134a 0x27ca463c9b50c32 0x19a43b089810676)) (q (w 0x26aa4f9c6430d42 0x250c6c08c7d1aea 0x12945f28335059e 0x26e43c28b3313e6) (w 0x26944d984dd118e 0x26d425086230c32 0x267c19c89af1242 0x258c6b38a7d1362)))) (q (q (q (w 0x1286311813c8673 0x1ac4353828d0d3d 0x187c2f08423094b 0x231e151836e8d3f) (w 0x1b9a4f9c6cb0ba1 0x3f42654a7d8b7a 0x1e6c40983229633 0x2cce38b8b0e9027)) (q (w 0x20ca5eac4710961 0x1c545994be59532 0x1e2c3ca80749667 0x1e566c985e080eb) (w 0x31961e084eb077d 0x13240c580d1020d 0x75c16d4c6d899e 0x359e18e837099bb))) (q (q (w 0x35ae5b88347154d 0x362a6bac61f0f1d 0x3746ac4d7f8c46 0x67455b4d598a26) (w 0xdcc5cb811a9b03 0x364e5738bec9b17 0x26ba45dc8bb0e71 0x125c4d6852109d2)) (q (w 0x365626a8339136e 0x2d220c8c1910239 0x6ac1bb4d9789de 0x145c4204d998552) (w 0x366e39c8737083a 0xbaa6cec7110e71 0xaa4595879b1a8e 0x87410f81e103b6))))))) (q (q (q (q (q (w 0xd141a188090fd6 0x6a464786ac9b3f 0x15d44d78c3109ba 0x156c4d488e70ada) (w 0x268c33589ad191f 0x260433f87610eca 0x220c4468d370bda 0x26e437b8d9f10ee)) (q (w 0x26844d3833b068e 0x26dc09d89a911ca 0x17c0fc86f50672 0x30224d1c5ab1242) (w 0x15cc64786590cd6 0x1c1c2644c8f9352 0x2484647875f0dba 0x323e37d8623134a))) (q (q (w 0x207417689db1655 0x36863f08bd11522 0x111c6d08c07043d 0xf3c32181e103b6) (w 0x136c1c88af50b9e 0x1a1c2ad8d611356 0x26b464789b91806 0x34dc2f689810cfe)) (q (w 0x21dc441888d11a6 0x4ec4d089a71076 0x7e437a8339136e 0x17c2f588e7077e) (w 0x26c44d185ab1242 0x26d431189a50c3e 0xa845434c078c12 0xaf415f810103c2)))) (q (q (q (w 0xb9c176821d043e 0x208c40487eb13b6 0x26c402f89a3180e 0x26d4311861f134a) (w 0x26844d386f503f2 0x276e304892111ca 0xcc407b8ba915d5 0x1fac680811a9753)) (q (w 0x276c2bd4c078f1a 0x37c07387768af7 0xb843cd811913b7 0x301c10f81bd034a) (w 0xd141a1878d0fd6 0x11ac26789ac991f 0x126c6ca80fd076a 0x39c1c981190796))) (q (q (w 0xbb2680c9210276 0x33726cac21f15a2 0x2baa6d0c0dd0572 0x3f447e4aeb81ee) (w 0x369627287089b47 0x31526d3c6fb0af6 0x46c10f858f089a 0x2f4440688731a02)) (q (w 0x20744108a7b0f72 0x6a42908acf1036 0x26ac26d8d33135e 0x26844d386fb1b4e) (w 0x17c2bd8339136e 0xc1a680c9ad1242 0xe444d983cb076a 0x135419d805f1346))))) (q (q (q (w 0x1bdc2bd89210e12 0xef26d4c3471372 0x1d8a27ec4fd187e 0x3f42ad84d30dba) (w 0x6a4290811b0b12 0x2e6c4d68d33135e 0xefc0fc821f0fd2 0x36a44d884fd1366)) (q (w 0x26ac647883b10ee 0x239c47289a1134e 0x17c1e18339136e 0x26d438484d50676) (w 0x26e437b857b1242 0x1c246b48d01068e 0x34041a389b90dee 0x2b5c17644fd8af6))) (q (q (w 0x369c4d64c8f8eaa 0x26e461f87089a03 0x30fe37c833b068e 0x315436786c105cd) (w 0x39c1e2844d092a 0x21cc08d811d0b1e 0x20845488a7b0f72 0x2b3c40c881b103a)) (q (w 0x34044d58521187e 0x34cc4d784dd0352 0x26d44d989b1135a 0x269c27e860f0c22) (w 0xce44db813b1342 0x248402f83c30af6 0x9fb 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372529668),(5,1053962173398220933),(9,1053962173398220947),(10,1053962173398220963),(11,131952268165252),(21,130868728892618215167950853),(26,8117522257818525106300),(32,89070240825351),(46,1427417854162196049566013710300546121934905350),(48,9740205152083120300036),(49,9664798852),(50,13422895236),(51,584376917404924074385321590917),(52,115457138711701986201788447),(58,1582216129874555527191914881269764),(59,212522434585259103273066868442397856799337966311882756),(67,132506655138007),(71,14942214005766452543494),(76,16107577503),(84,11806492703664705249289),(89,128451320029296518781566984),(101,21103644608692609157716357112402395142),(103,124824727046897269609758739),(113,84628054184646193965113349),(129,1252017190694215698),(131,10604437650),(132,14362591383),(157,12483207226),(158,15571017929),(169,11843278096073809510408),(179,6491148538203333280464840870477855),(188,102762974726248130400124947),(192,1144036915530088609),(193,1269911),(200,2596388617443576016437586547605512),(202,10330613578821796044808),(204,84628054184644544429195281),(215,8301962670360853979270),(218,15033704604),(220,1040449724912812182),(222,10920940892388331905032),(226,562198644826971060146155781478788217724954),(227,130869835760325128897200163),(253,837764099160416317),(256,11678310562),(257,15436464295),(262,15503909065),(263,1080992568060772484),(275,16576921702),(276,9335043406477370171525),(308,596759038582118529417809731725),(321,285875019632780511080256896179017170299460701548314630),(331,16040386722),(353,1032478869355459468289701797907),(376,15503917257),(381,13422731336),(384,855787295844155546),(387,77078097884011944035795134),(412,16980066362),(415,106390194929469984315006999),(421,119688341966159519812812806),(422,1139541013557887076),(423,1396180759630569497),(425,15237560108917600051259),(427,14462819353826145992710),(444,89070240825411),(449,887298196832829572),(450,109412279795844),(451,950348591616016516),(452,1022406185653944452),(462,11953868503918762827780),(463,11953940561512800755716),(470,954875284611965060),(471,1026932878649892996),(472,1026937276696404100),(473,1026937276964839556),(475,21878079559),(476,21878325319),(478,117661167575174),(479,126457260597382),(480,126458200121478),(493,542275168120246298004132249732),(508,13466600604851732316226),(510,923326993851793540),(514,986377388634980484),(515,1058434982672908420),(517,128657491853447),(523,102762974708232082422341652),(528,129661279064764051601522700),(537,8634058124478226202668),(538,71334740861516989100040349),(551,1513262256791060552),(552,1513254010118275088),(553,1513262256791060496),(554,1513262256791027728),(562,1080987069898653896),(563,1008921229187940496),(564,10920940890739064463368),(574,981902380739747986),(587,12544200349672429617172),(591,886458764233279465124794974249),(592,16174997705),(593,8560320693827207323812),(594,76775681939150651088748752),(613,999917878962077846),(616,1139548709199511725),(638,56219773307361637087707177),(639,1022576860345939324725442863133),(653,3763455571901072670726),(661,2695465),(681,1135030266232471708),(683,1135036313546424476),(684,9298217482222181187788),(688,1576312652513886238),(689,1576329145255452702),(690,1576329145188302878),(699,1008928926708973726),(700,1144037465621479582),(701,8597020478252448694313),(728,255045572327589054522597621764),(737,1053968771944571042),(749,139105066270805),(750,10604437637),(768,1071984270166769830),(792,128452869835063674763231274),(803,107598678072269438676475945),(808,269902968788186869195566759980),(836,1648378493627318318),(837,1648386740300103726),(838,1648386740300070958),(845,1148541614803312800),(846,1080995317913796782),(847,628946386445522132619451187405),(860,107598235323379625314517013),(872,129359564235807841105625138),(928,3449189),(937,14093889002893577470031),(940,14093889002892771967038),(941,139653010940059),(946,140203706269886),(947,596757224787533725053115506864),(953,812119194395164532798566768648),(954,14352044320389790793794),(955,14499438098204019703812),(956,1825580282690812405835944039596036),(957,14647012050793696116740),(958,14610172612439680614406),(959,14794766178158820032578),(960,15089733908562725355524),(961,15089787958356128956422),(962,16980598910),(963,3481897),(964,3514709),(965,14351918195407746891782),(966,3547417),(967,1044961020786016419),(969,3350793),(970,584377824689863854081204355237),(971,9298208420038216753177),(972,8701393902398855273724337151156232),(973,14462598659850004201478),(974,126034132481866612198375459),(975,14794640053176776130566),(976,128451984121095870547787811),(977,2023488),(978,127243058301481241373081635),(979,124825206662251983023669283),(980,129358678485806842428817443),(981,3219733),(985,3350807),(988,3449113),(990,3121433),(991,84628386370159656615223316),(992,3219739),(995,3350811),(997,3416349),(999,3547421),(1000,129661795582611912733114394),(1001,10662569380665836568582),(1002,126035018231867610875183154),(1003,127243944051482240049889330),(1004,130568490055422470280331314),(1005,3481929),(1006,3481959),(1007,3416379),(1010,3121509),(1011,71334187369105191335133341),(1013,3547433),(1014,3219755),(1016,3350827),(1018,3416365),(1019,2535558722512516134796365530431500),(1020,3481901),(1021,3547437),(1022,11252865191024542220294),(1023,2547993),(1025,3449143),(1028,3547447),(1029,3383611),(1030,3449161),(1032,3547451),(1033,20604616113661496774801512640108691462),(1035,900808995714924616),(1041,3547457),(1042,14499618272979467206722),(1044,3252549),(1047,3252551),(1051,1148553160883462366),(1052,774708206148550700),(1054,2150183033198643116711202311913476),(1055,33551602663466231138893870),(1056,14610298737421724516418),(1057,96718788228421268221042729),(1058,89070240825384),(1059,15053020595190753755202),(1060,1144003375592931454),(1065,2793753),(1066,3449173),(1068,103065649051643739133149244),(1071,1026909785281298532),(1072,8634058124478226071580),(1074,138553028739168),(1076,1035916984536039526),(1081,3514721),(1082,117658617004164),(1085,3416421),(1086,107900909459610304393134148),(1087,107901352330105554903859292),(1090,135256105328856),(1092,3449191),(1093,954852191243370580),(1096,89070240825408),(1098,1396172513494917161),(1102,89070240825368),(1103,1134996176338190460),(1106,1008895386771816544),(1107,21270183535852147602661353454072987698),(1108,16577519750),(1109,3800322045598559969312),(1110,128657491853376),(1111,4888647563952731988806689639923812),(1112,544758000333823975430472908932),(1113,1053962173800874068),(1114,1067470223769706644),(1115,66801232054392092378579076),(1117,21270183535851542438757256940415844384),(1118,990909029164671124),(1123,96716463925156081484242976),(1124,1130522268021661844),(1131,1052278352537139713558777528328),(1133,103366038691861),(1137,32644797613771822331174953),(1142,9224218816400468500634),(1143,7859155233203050152083),(1144,527425932905113608858195280020),(1146,986391134744920196),(1148,9224480051571094864050),(1150,67103352950441143751065734),(1158,8191345281055680061594),(1160,547233880264946906173145325715),(1171,539804124335263322627856769171),(1174,139105066909720),(1188,4422075386554477138967402988806307),(1204,71333523232275341860118673),(1219,554626153516774707917492453380),(1233,328063108859092630001889734618904988696617),(1246,1130524467246309524),(1259,113902574126964846480215556100),(1261,118780098020886115820675078),(1263,9335119983066211516460),(1265,1396185707634376742),(1267,170434436784187),(1269,589888),(1271,89464348029139844178714632),(1273,107598678076771387828633636),(1275,8117414157133615825029),(1299,1135035763589218428),(1330,8449599696438547857609),(1331,84628386424220445135052825),(1332,56496814735195586989961691611341144122),(1333,631422266376505429230129701054),(1334,1860051521451212822),(1335,114852675792886373586272315),(1336,1139548160517742805),(1337,2150158270771006118228631549427716),(1338,1085490669994950752),(1339,12819316881),(1340,9335115476718409490638),(1341,3416405),(1342,9224480051571229081778),(1343,1396198905532104754),(1344,21270183535851542254262790756862754836),(1345,9076798003793328914582),(1346,3481957),(1347,1582191371073917402547305542893572),(1348,742796666782169733297973993489),(1349,2629929),(1350,1053968771944571045),(1351,596759340850394841636372840584),(1352,3383607),(1353,2629943),(1354,1445720355733127206),(1355,255035295425023582961746124832),(1356,3383655),(1357,35062907538965853551042601),(1358,3137889),(1359,8892344075504718184593),(1360,3416445),(1361,3121473),(1362,2596457951153051708772169042853913),(1363,14056995480657270898720),(1364,15638257688),(1365,584378427639960483573290868876),(1366,96718751479049958346686489),(1367,1085493419445690532),(1368,96718677692073663508480025),(1369,1085497268139327537),(1370,1085495068914892973),(1371,871548477895258300936769241117),(1372,14496350232),(1373,842270997860294804),(1374,959370086669648029),(1375,193140408490553001469529890820),(1376,124826092412252981700476978),(1377,940873120095352198416231268381),(1378,3121467),(1379,2109588490735310581555671108599816),(1380,9076798002144061595846),(1381,72846340952459289380028561),(1382,15504023768),(1383,96718788372538105765691417),(1384,2548009),(1385,9224480046622621474994),(1386,102762974726248130400378900),(1387,3137847),(1388,9076798002144061595798),(1389,9076870068535266418854),(1390,115461234321237413521735798),(1391,1139548160047677613),(1392,124825944802264998271008806),(1393,9335160511064274591922),(1394,959364587500781715),(1395,3383679),(1396,9408839395470833500310),(1397,1013428677710069917),(1398,9076770979996407218326),(1399,972894631594459205),(1400,14056995480657136582688),(1401,9335065929974743187604),(1402,881448370804924730888380129353),(1403,127008090161224),(1404,9335043396581630361644),(1405,1139548158973935773),(1406,1139527816331092125),(1407,574473094970082794893887996036),(1408,1139534415078768788),(1409,990912329042010260),(1410,1139531665762721980),(1411,1139548160852983981),(1412,103064320593290271475793932),(1413,17114661080),(1414,262472306053458110236139733022),(1415,2150158270771006118235229424582662),(1416,1044953874698936456),(1417,1004422574141300882),(1418,927846538478362758),(1419,132506722099376),(1420,999917878962077719),(1421,9335137996365947846844),(1422,8560320698775009566884),(1423,38690238436163495743938608),(1424,135256105345240),(1425,114852675792886372512718908),(1426,114852675792886372512530491),(1427,114852675801898520173576237),(1428,8523368657784919367830),(1429,193138595101796555179694358532),(1430,9408979023553701404862),(1431,140204713017564),(1432,139104999809221),(1433,2576170576490284032236265043787782),(1434,1139538264443338925),(1435,846774598091694228),(1436,139099832082580),(1437,1062977070912282820),(1438,5071112489035516588560464538108038),(1439,71333560175304735051776163),(1440,3137917),(1441,1032473428561955796012945801221),(1442,102763233088753752615854100),(1443,1022438076189417620),(1444,135256105222345),(1445,1139548159443689629),(1446,138001259675772),(1447,9335025397028340605076),(1448,75564800543957036674867354),(1449,139642272211003),(1450,1148555359034204350),(1451,139104126533696),(1452,9408767324131020636294),(1453,9298167914030587977789),(1454,9297996750854388424749),(1455,9224227823600260194458),(1456,16175128792),(1457,1062977070777532579),(1458,881448370768017729191084908580),(1459,14020102025497213894707),(1460,170432825614358),(1461,102763306790159455309414420),(1462,14093889002891697963059),(1463,94905362591999278646181930),(1464,114852675801898521180602428),(1465,8523395679932774949014),(1466,1085496718383685828),(1467,3121463),(1468,990912329042010308),(1469,11806492737749767389232),(1470,9076811514592278274246),(1471,7600855791170697281670),(1472,121506639339669),(1473,2048741269480400219812491260272662),(1474,20771662175345689708212642909652328473),(1475,10920936402532599889928),(1476,10920936417926232481828),(1477,114852675792886373586591804),(1478,812119194395110487953636663304),(1479,84628386437713650757304337),(1480,1396172513494843433),(1481,96718788228421268288020505),(1482,63145550647122476612680803369643114532),(1483,2629913),(1484,10367362937489434476576),(1485,3514649),(1486,128655344099495),(1487,9261256435132012273865),(1488,1396180759630700585),(1489,71334187369106840803901597),(1490,89464347790447414392070149),(1491,8707894651364686012580),(1492,8302007727798409789597),(1493,84627943648301887787311124),(1494,135255299915977),(1495,140203102314697),(1496,12544673229832528240660),(1497,102762421346446116274118676),(1498,1004422576154566802),(1499,102762089264516543759417349),(1500,102762421346442267177754644),(1501,84628386424216046014742548),(1502,7969952814327913545876),(1503,21103644608692609047026881621257224198),(1504,2924841),(1505,89767022237457257977118756),(1506,96718788228421268220911641),(1507,10957942476274066128928),(1508,2596405940442917354560615774158856),(1509,31435871632025957303656456),(1510,8892393620049026105508),(1511,1031427680707649684),(1512,3449129),(1513,2596405940442843567584320935952392),(1514,990910679707459780),(1515,15503892681),(1516,1445712109395918889),(1517,35062833729470457507553316),(1518,2596366326361586435410575623372808),(1519,102815948374164),(1520,940873120095352198417036574749),(1521,940873120095325166371428851741),(1522,2941257),(1523,139653412798583),(1524,9408965504506401276067),(1525,9408924972660920434886),(1526,115457101809206639528230974),(1527,126941933989035964405481564),(1528,131403183644834),(1529,9076770979996205047831),(1530,3501600854952173199940238378237804597796372498),(1531,9076798002144061571095),(1532,1080989263283986477),(1533,15768827496442123310264593983873584913044992463107832351424518),(1534,102763233088753752615854148),(1535,63145226135999178799854289615189475388),(1536,9076793500193768792262),(1537,115457138711705835902058558),(1538,1139543211641372845),(1539,8782540876508037190136792321564680),(1540,8634058124478226317370),(1541,9408924972109620912304),(1542,1085498365838729361),(1543,56825896815999337094086801),(1544,8154447273364238590130),(1545,9298226489421435977940),(1546,114852675801898521180471356),(1547,9408965512754416640190),(1548,1085497268139065455),(1549,484618585038254266976980523600410250084373),(1550,484618585038254266976980523600410585628693),(1551,34897589060929793200205995039719741082790968131646),(1552,8892375604548789969060),(1553,1085498366912733360),(1554,14564270144),(1555,8154384221869138354346),(1556,1148553159742546110),(1557,9076770979996205891679),(1558,8670825501939333480618),(1559,9224227824150619988131),(1560,8892258482369632387206),(1561,59488125444868292079294139587606888486),(1562,71335294173751263376998563),(1563,10920940922624901677064),(1564,7221379648655332684584615657373716),(1565,10293634499191645536262),(1566,8781695141208057897161),(1568,63145226135999178799854289615189409812),(1569,108203214782563847118823462),(1570,135255299907785),(1571,2251540604600547894077766844416004),(1572,70126147164364328548991108),(1573,8523427202930136350852),(1574,1612345298226036777),(1575,14610226646838981910546),(1576,2023526),(1577,108203214755541699464314921),(1578,193138594917351632440735694852),(1579,123314344747336099095494722),(1580,3137833),(1581,129757876101284),(1582,102762974748764479068282905),(1583,15384998937023700566036),(1584,15101272088),(1585,14563409944),(1586,126458401448070),(1587,96718788228420168709300249),(1588,6287861437478485036451390524882948),(1589,1008892082800304153),(1590,9076770979996205891733),(1591,1080995318115123374),(1592,881448370804924729788666847273),(1593,69823436044572959950012552),(1594,9076820523440800456902),(1595,9335183033460592312404),(1596,84930765507130335947202580),(1597,130568268631434944645201956),(1598,30528955996465789566951449),(1599,8458349182547436151350929610416148),(1600,9076843046387410583663),(1601,7221379648655221950059385349939220),(1602,15101272128),(1603,139104999932061),(1604,96718788507646094385324057),(1605,1139539913710731452),(1606,102762974748767778006278164),(1607,316951037953367154068933623830),(1608,128657491853352),(1609,314466089565851503525537955860),(1610,9076843046387410321519),(1611,12544308436063486500884),(1612,2341888177456330234033908118522348915527380763310590918662),(1613,12987084341976047935520),(1614,75566940325728392431321220),(1615,139104127131748),(1616,139100904849436),(1617,12544182333624384331796),(1618,139100905013276),(1619,1261056276323049479),(1620,871548476862227120360885231648),(1621,96718788507646094385455145),(1622,89070979162136),(1623,10920940892388331929605),(1624,96718788372538105765781533),(1625,10921215642752396894246),(1626,84628054292737532555853841),(1627,837758601670074426),(1628,107598678076773038303813667),(1629,1148555360443678783),(1630,1139541008322428956),(1631,1139541009396170796),(1632,131957100593356),(1633,1139541013557977306),(1634,1139541013557887149),(1635,8892344075504718553248),(1636,1139541013557887040),(1637,139105066909760),(1638,1139548160853319900),(1639,115460643597584540124495934),(1640,540420573343902236399103891997682659540996),(1641,89464348029139843910148101),(1642,1108018013981433990),(1643,1031449119036588164),(1644,980472087565787576298069237766),(1645,51509978354137316664296981290180280324),(1646,103366039601189),(1647,65968943141580608305769767914208116742),(1648,9335183037309419749416),(1649,9224480046622621491378),(1650,564532698138107373520033136656),(1651,425883413369146834369548369936),(1652,12544308438262711230531),(1653,1008895386972848156),(1654,777463219196383572383053897751),(1655,1008910226822627356),(1656,131954079268892),(1657,96718788228420167501291537),(1658,554629177676250378731163729936),(1659,594243258711967575447892639760),(1660,5152044032257279188555372718964752),(1661,945824880326280696911654010927),(1662,102762974726249779869425732),(1663,96718788507646094452580393),(1665,3164318368661698062457567396986896),(1666,17614319712659435622169271163013873668),(1667,1148553161084854494),(1668,33551602663466231138893873),(1669,89464348020128796163465224),(1670,954852191981707348),(1671,8707709976289488314508),(1672,8892344074404938490016),(1673,1085495069049135277),(1674,1035916984737120284),(1675,316950433490335737471323111484),(1676,2596457951153457591195981700079636),(1677,102763306790157805840179220),(1678,1022575349041176433238810968114),(1679,801735852434890899),(1680,84627943648315082530856985),(1681,234973840395912376422046390803157348393671558875545623),(1682,1085491220020011168),(1683,1085495068914458787),(1684,59157542118928731860879056489618776132),(1685,59157542118928731750158057451490451497),(1686,21270183535851542697043202466396872745),(1687,1085495068914647213),(1688,2352977417163207235203741757112328),(1689,15571099863),(1690,1044962122311188642),(1691,881451091183166767883662762025),(1692,421999318507089066469463930456059356192793),(1693,10921215611965601529864),(1694,2892057),(1695,59489240989777104305813159375188410409),(1696,2596457949340068839245044148207648),(1697,1022435876964696212),(1698,70126147119328882098208916),(1699,1769950940862922756),(1700,8892344072205713907872),(1701,1026932878649893013),(1702,68916889258320926755881160),(1703,2941239),(1704,72846340934460285912645768),(1705,10805764242),(1706,5111731758258414539489968646234137),(1707,32039854985043498058178626),(1708,4783844719658173783717840275825563337740255257),(1709,9224227824150619857043),(1710,2190750330402161762012256058769428),(1711,3991974965117418985082538607878866427692761092),(1712,122060220833990),(1713,21270183488804078105417158352892641305),(1714,11806492721257092972575),(1715,96718788498638895332065325),(1717,316951038064038610212626071584),(1718,1139543212245614718),(1719,130870905883163232532135961),(1720,292180447484226824620203999240),(1721,65289927305007552445276183),(1722,1085493417432350883),(1723,139104060334268),(1724,1139548159779446972),(1725,15495557789980689825824),(1726,1139540463197987004),(1727,135256105296073),(1728,871548477895258300936769216537),(1729,1044961021927170211),(1730,316943782295268407325575421984),(1731,6287752498755027936497998284062724),(1732,19275672138467955724236722782133731348),(1733,2596366326361660276430065990025224),(1734,871548476862218109862558638112),(1735,127556839227450),(1736,139102919499964),(1737,124826276911220015632203838),(1738,292185283630272185699372548104),(1739,135256105197769),(1740,96718788372538105631416337),(1741,539070410129024260783701088647439603744828),(1742,114852675792886372512784444),(1743,39553203945808521255401133573806749152180040695814),(1744,103357515866133),(1745,67103352950441143750934551),(1746,135255501234389)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2462740,get4 s2462740 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2462740 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30fe32281db14e5 0x37c23686b90c96 0x2ecc5348d2b01ce 0x26844d38a7b10f6) (w 0x136c1e1813b11ca 0x14844d886111242 0x4ee19c89b71356 0x46c1e581010a35)) (q (w 0x6a409d87b7106a 0x18441c88d33135e 0x23942f58d131362 0x24844d584db00be) (w 0x4746d08b868d73 0x20043db87e31722 0x32dc16d48e580be 0x2ad469381ed0dc6))) (q (q (w 0xc7c4a188e50276 0x26bc0d48d63061a 0x1ae44d981f91a66 0xce44db89ab09b6) (w 0xaa4150857b1242 0x13f41518981136a 0x239628085788277 0x2bb4636818b0966)) (q (w 0x11c427286fb1ac2 0x1d5c54e85889343 0x15ec6d2813a934f 0x15cc604413b8df6) (w 0x1b6c2dc84230ec6 0x199455a8d2f0d62 0x26cc30789a31362 0x26e438484e50d72)))) (q (q (q (w 0x1bec09d833b068e 0xa8414d857b1352 0xa8c4c089b50552 0xa54100413b89fa) (w 0x2fac30285bf09fb 0x26b2183c693060e 0x14043b3413b8276 0x2e405d8d250b4a)) (q (w 0xf741f2803100c6 0x1e6a1f2c4f108ba 0x14842c446059a8e 0x1d9e0d486b989b2) (w 0x4ec4d2857b1b1d 0x15ee69d82da8277 0x268e08381890ec5 0x132426586dd08f2))) (q (q (w 0xefc4d689a58ada 0x239c38486230c32 0x1bdc4da8771135e 0x26dc09d876d1372) (w 0x186418348e78672 0x13a44d649a98dee 0x4ec3b889af11ce 0x41a09dc339136e)) (q (w 0x7d454343398316 0x4ec4cf48e783ee 0x1dc45918d1a8277 0x26c65508a7b0a42) (w 0x2dea4d9c8670ac9 0x1dc41bb4a698eda 0x192439b4a878352 0x13942594a9d8e1e))))) (q (q (q (q (w 0x100434f4b2388e2 0x4ec4b14b7b875a 0x29ec56a82e88277 0x6343b04beb9522) (w 0x1a4c37e8c098ebe 0x34962b6875e9a03 0x5740ad84310101 0x1a3c2de85fe9a77)) (q (w 0x9b432c82429ac7 0x199c3a54d6984ee 0x18546894d8f8a9a 0x368630a8b3a9a27) (w 0x17b2596c6fd1659 0x36726d2c27f04f6 0x16b46824d9d8a3a 0x126c36585c89a0b))) (q (q (w 0x1c3c32287369b4f 0x36ae1988abc9b53 0x30d26d6cb450e69 0x41c2694c358cb2) (w 0xe1443a856d0dfe 0x102c0098015070e 0x13437f8a829b5f 0x2a0e2028875070a)) (q (w 0x338e39486ff19c5 0x36c6148829503a9 0x36ce02f84dd0239 0x35325bfc17b16fd) (w 0x353623884e10a7a 0x2d7a430c94f10c1 0x1c345f0494f858a 0xc2406b813896bf)))) (q (q (q (w 0x297a06bc4090c7e 0xc41d94db58ee2 0x2e445bb87389b6f 0x2bca5bbc2bb0626) (w 0x6a46d94af389c2 0x4a438d82f49b73 0x1c6e3cf87c5161e 0x10fc2208db707b9)) (q (w 0x136451d43fb87f6 0x36ee4988a2d1b6f 0x36f622284430ebd 0x1d042e8848b114d) (w 0x1d5a6dfc735117e 0x1bcc1ab879b0abe 0x370634a876086af 0xe0a6e1c2910481))) (q (q (w 0x371625984b101e2 0x371e322864b108d 0x2a026e4c42b0765 0xc745934a818dd6) (w 0x373628987489b97 0x1c9416283290609 0x217c07789569b9f 0x14b442c84989ba3)) (q (w 0x154242cc6eb01ca 0x1c4c09d4dd38812 0x375e0d1891a9bab 0x1bc41a486870ea9) (w 0x30f456e84c88693 0x1ad439d4add8776 0x18ec373473b8e7e 0x12cc21483ae8e7f)))))) (q (q (q (q (q (w 0x1f9439d4dd9896a 0x37566ea87369bb7 0x37762a485370015 0x2ffe53d8aa117fd) (w 0x1ba42908ddb15e9 0x377e0c685769bb7 0x1d7a57ac6ed15e9 0x1d046944de1897e)) (q (w 0x34a639e88bf10aa 0x165e2cc85970189 0x15422ccc4011ba5 0x18cc3a28747066a) (w 0xa6434e84010812 0x374e38f87630ebe 0x375618683271ba9 0x378e4ab80f31ba1))) (q (q (w 0x1abc21380c108cd 0x1bb42e74de58d52 0xe545394de78722 0x1b1c4d34de9871e) (w 0xcac09881609bd7 0x11340d5858e9bdb 0x37c654686e69bdf 0xef26f9c54d0e99)) (q (w 0x1fc55543bd80a2 0x355e2ae8d569beb 0xc226fbc6d50bc5 0x1c20483db1b86) (w 0x4de09b82cd0022 0xf6e0c685090af1 0xf7e26384c107bd 0x130619b865f0e99)))) (q (q (q (w 0x131e2d5860b0b95 0x16942cf81b10aad 0x6c634e83bf08be 0x212222fc81d06e9) (w 0x155e51580150026 0x370e297853b0029 0x1d226fcc6430e75 0x7c416d4dfb8652)) (q (w 0x37fe5cb81169bfb 0x2dde389833d16ed 0xc22700c3a30969 0x3745774e038472) (w 0x1b543108b1c9c0b 0x381e43c85ce963b 0x2dee0f78b7b0bc1 0x312210dc7eb0435))) (q (q (w 0x14b46c44e098daa 0x1d1c3348a609b13 0x1f62705ca630666 0x1543024e0d9012) (w 0x1bec522460580b6 0x2c2ab4e0f8dee 0x4c442445579456 0xcac0b1815d00fa)) (q (w 0xefe02883be9c23 0x22a21e0c0510781 0x14463248a980a2 0x10ce4c6843298cb) (w 0x32fa622c6fb1889 0x196c6614c9f993e 0x330e32f8cc4997f 0x3682662c0f71a19))))) (q (q (q (q (w 0x330c4ef4d0d8cc2 0x146e024851a93bf 0x2c2a68fc2c91a3d 0x16dc5e64da18c32) (w 0x349637f8d24979b 0x2bd21fdc3fb1621 0x1ba46d44af58c16 0x4de39781369b53)) (q (w 0x13fa067c2bf019d 0x1c4468b44ff8e3a 0x345e3748d368e3b 0xf9266ac05119a9) (w 0x1dc43b343e58c46 0x2f8e18c8be28ecf 0x275a4a4c2cb1291 0x19ac45749d791ba))) (q (q (w 0x6860d08798915f 0x33da3ccc94d1a05 0x28a467c4cf79442 0x29ae30a8a6a99f3) (w 0xc1a4d8c6eb1361 0x1bac5ff43078dfa 0x35e39680d697ff 0x2efa681c43b1aad)) (q (w 0x1ba46964bbf8876 0x34ae3768d2a9a5b 0x127a552c7711549 0xdfc6c3449f8dea) (w 0x239e02388e69a6f 0x376a6abc76d1ad5 0x1bac6d64d6b8c16 0x369e3768da69b0f)))) (q (q (q (w 0x37a2065c43b0195 0x10c3024dad86f6 0x34a63758d288c0b 0x357a6c4c6eb1b11) (w 0x1c0456e4d5f8d96 0x6c602881b095bb 0xada6dfc6eb1b7d 0x19f2159c2b3012a)) (q (w 0x180215bc6750802 0x180233ac441088a 0x2bca027c04f00a2 0x3409b467d88e2) (w 0x33e06f80ce826f 0x340a579c8a919a9 0x198c34f4cd586fa 0x340e0728d888d3f))) (q (q (w 0x6c21bfc37f1abd 0x14d43a241b1812a 0x350c2f04d5f8f0a 0x376e70787089b13) (w 0x1902486c1351219 0x37a611c86590d1e 0x384e3358659144d 0xefa70ac1f31929)) (q (w 0x30ca590c6fb1642 0xd1c6cf8a63111a 0x289448989f10676 0x30ce0fc86f50b56) (w 0x220c24d88db0b9d 0x2caa46dc6ed10b6 0x385e0f082a90542 0xbb45c3821f057a))))))) (q (q (q (q (q (q (w 0x17c40487eb1722 0x266a70cc1f90dea 0x236c2e7833103be 0x27446198e191106) (w 0x1e5c02f84db12ba 0x16ac3048a2513e2 0x25f449d83910dda 0x187c30c8a5514b6)) (q (w 0x1b9423586dd0e12 0x2c8457684cf146e 0x1bec5a486fb1412 0x30ce37d87089643) (w 0x31b40c585dd1bb1 0x38622eec4711592 0x7e437a805f1b3e 0xafc06f8d709c37))) (q (q (w 0x189c32988930ef6 0x104c0ef81e103b6 0xf3c2e78af50bda 0x1bb441d8883111a) (w 0x28dc1c884db1c36 0x17c37a81f90bba 0x25f42d589d11276 0x28241df8a5514b6)) (q (w 0x1824311861f0c32 0x27c459080fd1866 0x224e37d8a251226 0xbb2590cbc7043d) (w 0x27ba5e3c11b0ffe 0x37746ec49ef8c22 0x2db45c84c338966 0x222440488cd1bbb)))) (q (q (q (w 0x7e430685ef111a 0x4ea444c5ab0de6 0xcec19e87630e56 0x7940f5889e9c3b) (w 0x35ee5e88d7a9c3f 0x16dc00484fd0bfd 0x1bdc3498c4b14d6 0x38863ff82e894d7)) (q (w 0x289a0d6c7d30359 0x2c3a3e9c6630caa 0x2dc439c864b0a2e 0x206228bc70d1b52) (w 0x295a6c9caad1b26 0x195c3a34e23868e 0x30b631c8c2c9c4b 0x389e39781350609))) (q (q (w 0x23b2714c6550bc5 0x2a846c348ed8e5a 0xe446944d8794f6 0x23c4504d298c9a) (w 0x69c02d811a9c57 0x38b632b874c834f 0x343a717c02d00c9 0x109c3544d0f829e)) (q (w 0xeac45e4e318d5e 0x15142ed87489c67 0x5e606f81789c6b 0x2d425a1c0e71685) (w 0xcac09a872f11ea 0x1566200855891eb 0x2d46002800f102d 0x2024f1c35113c5))))) (q (q (q (q (w 0x10bc3a44081816a 0x38e638f8e378e8e 0x38ee1d280f50969 0x38f61d085490961) (w 0x38fe5298611140d 0x39061658db106bd 0x25ec529860d14b1 0x3916145835e9c87)) (q (w 0x36aa723c6710029 0x197c00a4e4983ca 0x9ac3204e4b8ce6 0x6141af8db10532) (w 0x2d642e088ed0e5a 0xb2c03f8079002a 0x3c00488f50656 0x19747234e4d846a))) (q (q (w 0x79c3388ba69c8f 0x79c7238274974f 0x1fc726894883cf 0x3c00488f50656) (w 0x39361658e489c8f 0x384a727c1e504e9 0x13ac6394e519c96 0x8d47238e4e98e7)) (q (w 0x1afc1734e538656 0x392c52f46cd8d9a 0x2400788f51ca6 0x395e0f2826c9cab) (w 0xcac72a8e511c9d 0x8d4007800911ea 0x309c2a74e519c8e 0x9d44578a529cab)))) (q (q (q (w 0x391c0f3801103ca 0x3c00488f5046a 0x21ec6d348af8656 0xe4410f87e314f6) (w 0xad26d3c05f09b6 0x396613681d50512 0xb9617686c305c9 0x2b3c26c8d871035)) (q (w 0x396e2c8875e85db 0x36d40d4805f1641 0x1a6c6398a4b140e 0x1bf439986e708fa) (w 0x2c846398e3e9643 0x2e045f4893908fa 0x2ec0618b1503e6 0x2f7c72082030536))) (q (q (w 0x9b40ea8e591b62 0xecc165801103ca 0xcec39685c11c9a 0x25ec72881e71292) (w 0x23d400a88ed025e 0x391c11a800f0012 0x23d400a86590656 0x273a1d9c00f0012)) (q (w 0x2447a80150cb2 0x2e221d9c3b3001e 0xecc72748ed95a2 0xece19582351c8e) (w 0xbb2101c2890405 0xbb63998db50a42 0xbb4525869b1481 0x26449c80dd1c8a)))))) (q (q (q (q (q (w 0x19ac0b18a35139e 0xcec1958643085e 0x391c7278b150536 0x3944726832b046a) (w 0x395a04cc00f0766 0xbb619582351c8e 0x30bc36d81e503a9 0xb2c17682030132)) (q (w 0x393a04cc2350656 0x9ca176c97b0cd6 0x273a4a4cc310cd6 0x28c2568ca610eda) (w 0x2902590c6eb0dd2 0x369c5034b8198e6 0x28d449c8b811c7e 0x79c7268dc90c86))) (q (q (w 0x109c004800f11ea 0x2ec0ea81f30536 0x22bc729866b1cb2 0x9b404c85bf0766) (w 0xb2c19582351c8e 0xbb40f28bdf01ba 0xcac11a8e470766 0x79e30e8c3c8177)) (q (w 0xc746b38aa3164d 0x1bac2908d4085db 0x13a41de43b3863a 0x15143a4442789e2) (w 0x153429c8014915f 0x29a45518b7091eb 0x25c1588b16964f 0x1d945154b17813a)))) (q (q (q (w 0x2fa61538b0e9703 0x1d9404e809b06b9 0x36f43958443088a 0x2bd2515ca2b1c1e) (w 0x21fe374852110fe 0x144c2cf84e91425 0x1d0450b88bf0e6a 0x10fc2218af510fe)) (q (w 0x3584509487f8dd2 0x1104221887f141e 0x28ac4e1876d0e1a 0x2c441d2806290ff) (w 0x25c21f84ef07ba 0x13ac50940978882 0x27ec311809707f6 0x25e32185c510fe))) (q (q (w 0x17f433a85bf0401 0x25c50f86190df2 0x2742228cc31c26 0x25e51184410806) (w 0x238c19d83471701 0x263422184451386 0x27415189c2813b 0x2c5c30c8a1f131a)) (q (w 0x25bc3218a23012e 0x29a435d8a94812f 0xc741a3876d164e 0x187c58b409d8546) (w 0x288c04b8a1b0cca 0xfee37f89a4812f 0x278a201c0fd09a5 0xcc13b46758576))))) (q (q (q (q (w 0x21fe0fc82e48067 0x2a1a4b7c26302b5 0x31d4303498d8546 0x270e0f68bde934b) (w 0x41a4f1c33d1961 0x110c26484cb08f2 0x1c1c38184410136 0x10fc22286a71426)) (q (w 0x80204bc0971446 0x16bc3d3409b839e 0x110613282da887f 0x7a40f78475070d) (w 0x5140a185888887 0x5162088b0e8287 0x3b2222c29b04ed 0x582076c0030f5a))) (q (q (w 0x35124fdc0f300fa 0xf41d74a0f89de 0x1ddc11881c69427 0x1afc36183eb07de) (w 0x14d42a388608d87 0x14dc5134a178a96 0x286e51b895d0a92 0x10462c484110b19)) (q (w 0x1d1a2c6c20b0235 0x199452f4a1f9986 0x297a511cc9f1336 0x2f042e74a2b9126) (w 0x2a5630f8d32950f 0x316a588c4771219 0x138c5324b178c86 0x2e061da8aec94cb)))) (q (q (q (w 0x30f62de872d1bd1 0x31ce26c84db1401 0x352a63ac7211921 0x352e25884b31662) (w 0x369e258803b0965 0x327257ec32f15f9 0x3044009800b0816 0x197c2ab4db1812e)) (q (w 0x1bd44e64dbd8a72 0x6be04b81ae9b93 0x2cf204fc097013d 0x25c53c4b3d812e) (w 0x30c604b8c3094f3 0x2c525acc09716b1 0x25c00a4b15812e 0x249e04b8926802b))) (q (q (w 0x8a2488c0971221 0x25c0094229812e 0x2e04b800a8027 0x36ba58dc0971635) (w 0x25c5bf4daf812e 0x370e04b8dc296ff 0x30ca6f4c0971c95 0x25c4a44c33812e)) (q (w 0x26604b80989293 0x23d205dc0970175 0x11c45324097812e 0x1acc3b88be091eb) (w 0xce42644a658d7a 0x12e42ec87448673 0x11c42ee84ce8bb3 0x2f862398c908bbb)))))))) (q (q (q (q (q (q (q (w 0x4c205800b1939 0x17840e686e30b72 0x2812720c4a90bd2 0x25e2722c6110c1a) (w 0x3916722896b0c16 0x391e37387270025 0x296a725c6f514a1 0x1a4c2ff4e4d8dea)) (q (w 0x394614d836e9c9f 0x2922729c1c90401 0x2c1c4c44e578dea 0xcec3b14e599412) (w 0x397e3c28afa9cbb 0x133a0d8c1b1013d 0x3322730c04d00a2 0xf2a664c9cf0cae))) (q (q (w 0x5440b4e638a36 0x399e1d284b89ccb 0x39a6349861b0d4d 0x1b9a692c6931a49) (w 0x19b45974e6b8b76 0x541c14e6d8a8e 0x39c62058e6f8026 0x872739c3ab0752)) (q (w 0x544524e7583ae 0x21d273bc0130016 0x39e60058013002a 0x1442273c4e70b49) (w 0x4c00b4e7b88ee 0x39fe23c86e69cfb 0x38f2740c5350aad 0x6da71ec47109c6)))) (q (q (q (w 0x5740b0817d016a 0x1ca473985e49d07 0x12cc1e884b69d0b 0x39cc39388f887a3) (w 0x3a2632d85e69d0f 0x3a2e006800510d1 0x3a3634b85bd0c0d 0x1b9a747c71f0ebd)) (q (w 0x1bc451f4e91897a 0x36f44ce4e93948a 0x1d2471b874712be 0x3a567398b3a9b7b) (w 0x24f274bc80b16dd 0x1bcc5224e998de6 0x3a7629c85569d37 0x2f9a74fc6f313a5))) (q (q (w 0x30c3544be78de6 0x1c7c3b04ea18d4e 0x36be0058dae9d47 0x217a196c32d0e8d) (w 0x3a960058013002a 0x2bc60d18af114c9 0x2272753c61f1bb5 0x9403b4ea98026)) (q (w 0x30c2334eab8836 0x1ca42b9875e8187 0x1d7c25f85fc9d5b 0x3ac63798a629d5f) (w 0x305a759c72b1ab5 0x11846054c178e4e 0x3ade28985889d6b 0x3ae639387290029))))) (q (q (q (q (w 0x3aa600580151d51 0x36a75dc03b0bc9 0x3e464e4ebd8262 0x3dc5a74ebf81e2) (w 0x2a943a888ba969f 0x1af435984d90a42 0x348a359c1a90ee2 0x1f942e9475199da)) (q (w 0xeb401e8bcc8fcb 0x162245dcd0d0cc2 0x306c5d94197832e 0x2f361c8887b14f6) (w 0xdd245dc4291175 0xd2e3be834b0542 0x38407481db0ef5 0x148c53d8bb9179a))) (q (q (w 0x306e002887481c3 0x33b63aa870d1485 0x21d418e81eb1321 0x7bc4484d239486) (w 0xa8c1b84ec183d2 0x4c4607809e9d87 0x15342ab4ec5801a 0xdcc15481ac9d8f)) (q (w 0x1c8473c4ec986e2 0xcb6392832c9d97 0x9da74ec6571d39 0x14e473b4ecd9862) (w 0x1d342a68e769d9f 0x2c1c33487210e46 0x21f42e74ed1866e 0x2efa43ec5ab0722)))) (q (q (q (w 0x1dbc3aa83490d02 0x1b1c66784d29da7 0xe1c4584ccf88d6 0x2f965f283ca9163) (w 0x2542654c55d1951 0x183468b4a17942e 0xf6c1824ed58b56 0x3b5e33f875887b7)) (q (w 0x34b2286c50d08f9 0x28fc51e89910b56 0x290c3868a4312e6 0x3b6600583ac9a5b) (w 0x12d22ecc9bd0bb1 0xb6a76dcdd9007a 0x207415c8bd11966 0x3b760fc83751b0a))) (q (q (w 0x32ba75ec4791d79 0xb6a657c79f0552 0xccc5e74ec19d82 0x2a445738ddc9dbf) (w 0x356c36e80da9bbb 0x7dc41f4ee18262 0x26541c889889dc7 0x3b9e1cd85ce9dcb)) (q (w 0x1641058d4705cd 0x240e48c4a80b3 0x262db8d350c06 0x1d1c29c86571921) (w 0x1dda774c7491c6e 0x40c3d787b1195e 0xaf415f81750d0e 0x2e446ee887f093e)))))) (q (q (q (q (q (w 0x2a64548834703f2 0x32be1628ae282eb 0x3b0e1868ec319dd 0xa5a775c1d70b9d) (w 0xa5e30185fd0392 0x3aa776c2a31acd 0x78423780030f5a 0x2f345d9849503b6)) (q (w 0xd7a3d6c39114f6 0xb3475e4eef82fe 0x1be430b80089de3 0x3bd61c889ca9de7) (w 0xb9277bc037075d 0x1d5277cc045008e 0x2a9c60a4bfd97fa 0x3bf63758efb863e))) (q (q (w 0x1c5c17384491dc5 0x2db43ac85870e2a 0x2b9c54887571bba 0x161e428885510e2) (w 0x1c5e1c585a90bc1 0x67e154819f06e9 0x292c771c61f1635 0x2a4e54986749dff)) (q (w 0x194a780c1d71711 0x2b42c743f987f2 0x1d6c37283da9e07 0x26921edcb731652) (w 0x2db43aa855b0cfe 0xb9417481f30d92 0x7ac16d475b8e02 0x2dcc07e875a934b)))) (q (q (q (w 0x2fdc174475b8776 0x1d6a5b6c2b90dca 0x3b9a3adcae71522 0x1b645b64b7383c2) (w 0x20d402c83ca97ef 0x184407083911002 0x3860f28b3e80b3 0x310a59fc1f90ce9)) (q (w 0xa447774c4383f2 0x4c470180129dcf 0xef47794f05859a 0x294c58389949e0f) (w 0x265c5838a589e13 0x14e432b88b29e17 0x3c363a48e370e8e 0x1c6433a8ad70ead))) (q (q (w 0x135c30887ac9e1f 0xb9415f81029e23 0x211c0fb87b305ce 0x10ec322864b177e) (w 0x34aa3d9c55f0aba 0x1cd445f88550e82 0x20044378def0f66 0xd1c3b784d71e22)) (q (w 0x1ece37585210e1a 0x1252695c1850271 0xe4426b85871bd6 0x2a4c65845878dda) (w 0x146c02c4a938276 0x67c150877d0f36 0x1bb426b81a306ea 0x67e237810280b3))))) (q (q (q (q (w 0x1eb443981431765 0x300c46588d114f6 0x135c37585210ed6 0xfe620983f88287) (w 0x3b743d6c3290275 0x2602468c2a31156 0x26da4c0c99b0626 0x1aa26f5ceed1956)) (q (w 0x3bea061c6a70186 0x3b760d1876f0a4e 0x300a4f3c9e70999 0x2a4457382e91ae6) (w 0x228c22587829df7 0xdca788c689107e 0x2b8a789c1a3063e 0x21fa571c5bf0596))) (q (q (w 0x2fce5488ddd17e6 0x34ae1818d2b0611 0x1ce228bc6e90a2d 0x35cc3ab4f159172) (w 0x173435b85d29e2f 0x133c0c588e48b9b 0x12d41d183bf1ac2 0x2e4235bc6fb1646)) (q (w 0x1fac0ba4f1996ce 0x98c45b854e9e37 0x3c760ad815d00fe 0xdca78fccff107d) (w 0x1d62790c1a30636 0x2ff23acc43d0876 0x1e7c0758285004e 0x40c3d787b10f56)))) (q (q (q (w 0x1e7a075c7590192 0x67c3aa87b1050a 0x1d6407584990d8e 0xdd4058858e81d7) (w 0x30ec081419f8356 0x65e2af81968207 0x3ae17380eb05d1 0x1d0442a89f30929)) (q (w 0x2dac01384948357 0x3ac3cd86cf1a8e 0x3be4534819f04fe 0x1d6446288231522) (w 0x1c3445c8ae70eaa 0x22fc42a8ce9068e 0x30544618873032e 0x9e3b785210dd6))) (q (q (w 0x22fa075c29b06e1 0x389452547ab8356 0x1ec62dc8e888f5f 0x1d243d78e371d9d) (w 0x19346ab47af865e 0x23b64768b9097fb 0x30ee06e81d717bd 0xe8c5de84430969)) (q (w 0x178c1d38cd68887 0x1d2a1d3c6210bd2 0x3aa25dec54d0ce6 0x16e42f14cd78cae) (w 0x1d1c29c8cd69c4b 0x24da66bcd8f0e92 0x1ff41554e8998b6 0x1ff660885508557))))))) (q (q (q (q (q (q (w 0x1ff23d7c7250f5d 0x34323fec7491c6e 0x3c3245dcccd1176 0x472197c725065e) (w 0x1a144204d0d80aa 0x3b3e2968efc8d0b 0x3bf63b6895518d6 0x2d2a5f4ca9d17d1)) (q (w 0x14e44564b4b8e4a 0x3fc3c04f0d8a9a 0x3c9633988ac9e47 0x3a22793c0550055) (w 0xa8c48f4e898e86 0x3ca6186833306e2 0x1534795c6670e99 0x2a4a66bccd7125a))) (q (q (w 0x234448f8669065a 0xd1c3b7860d03f2 0x246c0d18ee3126a 0x157c02c48d199ae) (w 0x18445e685871036 0x2354492892b1252 0x24cc0d186ed0ede 0x16409e893080b3)) (q (w 0x246c46889370c32 0x24cc771893519ae 0x3b4c49b4059868e 0x1a9c6f784490c32) (w 0x128433f84471252 0x269c49887550b1e 0x1c643a18ae710e6 0xd440c88210346)))) (q (q (q (w 0x3ca40da891b0276 0x1ccc02c83350652 0x24cc3b788d5124a 0xcd466b4059868e) (w 0x135c25089288b0f 0x4ea3a1c9331b76 0x206c3a38cb10e4a 0x35743088bcd0c86)) (q (w 0x1bb449884a11252 0x148c3b78ee3126a 0xd1c02c80dd05ae 0x24cc2c3891b0a46) (w 0x16649c891d0e86 0x27ba468c5391621 0x1c5467d4a938546 0x213442588250f16))) (q (q (w 0x104c0d54b1188a2 0x18445e641ab881e 0x1ad635a8b4499f7 0x1142588c3c71621) (w 0x1e0c42782ab00be 0x1d243928af8968b 0x3cb600d807495f3 0x2792797cd4719b5)) (q (w 0x26146748edf0dda 0x86408682e49dbf 0x25bc49f410d83ee 0x614184810d12c2) (w 0x1c9413c835f1dde 0x2c1c4bd418581ba 0x3bbe797896f92c2 0x3b7c0c28f318f36))))) (q (q (q (q (w 0x37407280e705b6 0x13643ac82c50e4a 0x328c1bd8b10830b 0x329c3ac811d092e) (w 0x1d647984b1189b2 0x7ac75e88449e63 0xb144b08973127e 0x3cbc086879a9e67)) (q (w 0xc0c0c181cb1e66 0x61416d8edf1b9e 0x2c4406e80e501ce 0x329c3ac82c50e4a) (w 0x61626c858f1952 0x1f64313848b0ba1 0x1c5437685ad0eaa 0x1dec44788410c26))) (q (q (w 0x7e40fa82df13b6 0x39c3ac82210432 0x3b7c4b7848b81be 0x2b408e811b01ba) (w 0x163c0c28def0896 0x21cc6538ca9032e 0x29ec43d87b917a2 0x20844118a9115ce)) (q (w 0xdd440c881b103a 0x1c940d484d90ede 0x3b7c77740ad858a 0x206440d8a9114f6) (w 0x1e6c40a832306e6 0x39439982a10f3e 0x21120c2c0dd01ce 0x7ac5de88d11e0a)))) (q (q (q (w 0x25844b9893f1672 0x326c2c4855b030a 0xbbc0d484d90ede 0x37416d80e50e4a) (w 0x6144b74715858a 0x1c544368ae70eb2 0xbbc0d484d90ede 0x29b20c2c2c50e4a)) (q (w 0x4044d3886d0d92 0x6a43b7855f032e 0x10c0238bc68e2b 0xaa44b74047808a) (w 0x136438a8047030a 0x2c420c2c7250352 0x20745738a7b0f72 0x163c65488191036))) (q (q (w 0x7b44cc47d989b2 0x2a4477748d19dc6 0x1054428885b1e4e 0x11441f58ca3081e) (w 0xc8c4688f0918fa 0x1e7c3cd884f102a 0x136439982a10f06 0x1d5413f8f3094db)) (q (w 0x2e1c7854bbd803e 0x3c2464f878718b6 0x114408e8c7d0f76 0x1e0c42784d9168a) (w 0x3c9c5488f2e9e17 0x103c20a885110b6 0xc8c78583eb1946 0x29b43cf879b102a)))))) (q (q (q (q (q (w 0x6a426c87330542 0x163c3ec8aad12de 0x6a426c876f1936 0x1ad41bd8bbc8647) (w 0x1e3453d811d092e 0x21dc4378a9115ce 0x13643b7832310da 0x61439282ef0352)) (q (w 0x29ec35a4323815a 0x65c4d3886f102b 0x243a0cbc76f0abe 0x29b639288e1160e) (w 0x6425decd3d0239 0x29b419180b10156 0x1dbc0568185032e 0x2fea056c1a909b2))) (q (q (w 0x1e6c777800107ee 0x1c6415d8675050a 0x24fc6f98c908163 0x1c8476f89df18d2) (w 0x2c605886df0e46 0x37407280e701be 0x21cc3aa8ca70fb2 0x202c5738a7b0f72)) (q (w 0x206c40e88211522 0x157c2ae843b1032 0x61626c8719134e 0x3b8c468826f1331) (w 0x17bc3068f09193e 0x16cc1118449076e 0x233414182f71da6 0x201440187df0fba)))) (q (q (q (w 0x3bbc473877b1002 0x157c21d87190ede 0x27b20c8c82f0576 0x642191c985160e) (w 0x1e7c3cd87c50252 0x157421d82a10696 0xdd414d8c890abe 0x25bc191876f0352)) (q (w 0x1bb430685d28323 0x103420784131d4a 0x21ec46682831da6 0x31a440088030fbe) (w 0x157c21d87190ede 0x204442d42838576 0x41fb8edf17f6 0x1e7c3e281290506))) (q (q (w 0x157c2ae843b0542 0x1dbc0d48719134e 0x37c07380dd09b2 0x9e46fa40018576) (w 0xaac49f89611922 0xb6c4ef88d10002 0x64436f87230e42 0x1c644d3855f0876)) (q (w 0x6141ba829b1912 0x37406f80e70276 0x13640d4876f0b1e 0x29ec05887548003) (w 0x21bc548880b15ce 0x39c06f800110da 0x157c2ae843b01ba 0x322426c8719134e))))) (q (q (q (q (w 0x4ec3b781a9030a 0x202c5738c988003 0x15408e87b51522 0x3fc09481910163) (w 0x157426c82bb1926 0xa843cf87c51912 0x10ec3b781a906ea 0x194c6ae42798abe)) (q (w 0xfac1fb89e508a2 0x6a438c89a70506 0x1332141c4d90ede 0x23442f18a410e0e) (w 0x2c414145b39dc6 0x3f407f81290b66 0x1c844ef82bb1926 0x1b6c36e86d30e46))) (q (q (w 0x213c44b87c504f2 0x1ccc15087830f3e 0x157c2ae843b0ab6 0xdd426c8719134e) (w 0x1dbc0d481851912 0x1d5456b86748163 0x2c4155827f04f6 0x1c644d3855f0876)) (q (w 0x409d818506ea 0x6a43b7858f015a 0x31a415540b189b2 0x125c13f801f06f6) (w 0x1e3453d8755023a 0x21dc4378a9115ce 0x10ec00080b110da 0x136438c89a70abe)))) (q (q (q (w 0x1dbc0d4818506ea 0x136402380ad0276 0x153464840018352 0x19a43a687230e42) (w 0x24fc4b0897b160e 0xc8c36f8ede8163 0x163c6f7844b0916 0x1ee45e888730236)) (q (w 0x208c5738a7b10f6 0x206440d881d1042 0x2c402d82a906ea 0x6a404280dd01ca) (w 0x4720c2c76f09b2 0x20843dc88731e06 0x2ef40cf4279903a 0x40c282790152))) (q (q (w 0x4ec38c89a70aba 0x6a426c876f015a 0x1c844ef874c8003 0x2a628987490e46) (w 0x2112000c0590002 0x258405d80ef01e6 0x3cc00b40ad927e 0xde2141cd1f030b)) (q (w 0x16ce4a380ef01e6 0x265c25086191bc9 0x26144cc89911da6 0x1dbc3aa867f0eae) (w 0x330c73d8a408ba7 0x174c268874b160e 0x13463b787570ab6 0x202408e820b0ce9))))))))) (q (q (q (q (q (q (q (q (w 0x11c26888d30f1a 0x6a43b783750536 0x712058c0b10e32 0x1dec3e382c10252) (w 0x124c1a98c571082 0x148c07380df0912 0x71640585150a3e 0x2e3c15487b908bd)) (q (w 0x3bc0c2445f8352 0x61a38000830b 0x33a477186ed19c9 0x3cbc1f583f713da) (w 0x1d640868ca90f36 0x2b9c53d8bd110e6 0x206c40e88211522 0x1dbc15183751032))) (q (q (w 0x1c540d4804701ce 0x3ba449f43f789b2 0x6e44f444d192f6 0x122c2e9c9dd13aa) (w 0x3f40f981f90896 0x69c10c858f1bde 0x208c02383f700b6 0x206c43d881915ce)) (q (w 0x32a440e8bd10f72 0xa8c1ba882110e6 0xfde0d4876f09b2 0x336c79786c906ad) (w 0x37341fb43578eb2 0x1f62329c72509a2 0x21cc08b81011b9a 0xdd440e88210f72)))) (q (q (q (w 0x194c26882a308be 0x1c940d484d90ede 0x1dbc0cb87d88ca7 0x208443981a909b2) (w 0xfdc4b3877a832f 0x37c09481c50f86 0x329c034875901ce 0x21cc654881d0f72)) (q (w 0x2b9c17a84d91042 0x2a4433a81c30e32 0x202c15d8b6f045a 0x1dbc18783731032) (w 0x259c62b43f78352 0x1f1c3cf827908be 0xfdc07f81290f8a 0x2dbc17a8285045a))) (q (q (w 0x2a4415d8b690cea 0x1d5403487591016 0x329c38c881915ce 0x21cc654881d0f72) (w 0x136418783731042 0x194c09d81a90ede 0x194e13c819687ef 0x39429187d99e42)) (q (w 0x6a426c876f07ee 0x602c8001068e 0xfde04b8f2b0029 0x6a426c876f0fb1) (w 0x9e23ecc52301ca 0x1dec3cf8c5701ce 0x4a43e187c50f8e 0xbd414281c3045a))))) (q (q (q (q (w 0x2da433a80ff16de 0x1a43aa8ca90576 0x2a444058ae710e6 0x1dbc1b988191042) (w 0x1c6418681a909b2 0x3284194813b0682 0xcd446c8947129a 0x1dbc3298bc48387)) (q (w 0x3941a081a909b2 0x4ec0e182798a46 0x602c80010652 0x25544c98ed11495) (w 0x1f0e6ff83748ca7 0x28043088eff148d 0x7e451d8a490372 0x88410c80fd03e6))) (q (q (w 0x2d0c79747c78236 0x225e3f087e31522 0x2802468c1b91491 0x2f4427587c700be) (w 0xdbc40e8a3b0f72 0x2e843cd47c789aa 0x27bc3f088971522 0x28ec2758a010c22)) (q (w 0x135448189e1142a 0x280409e8a3a912f 0x6940c9889700be 0x292430c8b610f8e) (w 0x291c18782bb11da 0x292c3d78eff135e 0xcd402c86530546 0xd1c000897512aa)))) (q (q (q (w 0x308c1498aaa8ca7 0x1d342a88c270862 0x19a439287230e42 0x1ebe14d8a4b160e) (w 0xaec3e388ed14e9 0x291c39289af0622 0x1ebc5258eff160e 0x25d40cd813f0666)) (q (w 0x292c2508a3a8f8f 0x20743dc8bab1402 0x264c18d82a306de 0x25d4072819b0f8e) (w 0x1640008653068e 0x1c3418e8aa48003 0x192c0d58bee80b3 0x1eac39a41ab8dd6))) (q (q (w 0x2c3c22886450722 0x1c34654858f0356 0x1e0c42786eb0a42 0x194e5a087348357) (w 0x206c5738aa1183d 0x227a3d5c70d1032 0x225e07787c781e6 0x50a4d7c8b71ca9)) (q (w 0x24e20a1c7b30c22 0x24d40a189290942 0x4ec05d8cad1386 0x9c18e8313123e) (w 0x3b7448d88d5124a 0x24e2013c9310dd6 0x9e49d80270e86 0x50e48e83470002)))))) (q (q (q (q (q (w 0x13643b7845f1621 0x29ec40c8ae70352 0x1d0e40e87b91036 0x37bc0d3844b0915) (w 0x39c086835700b6 0x21ec3dc8bd10e86 0x20744118a9115ce 0x32a41ba88191036)) (q (w 0x1c540d4876f0b1e 0xa8440941a789b2 0x1c540d382a30552 0x1dec342444b89b2) (w 0x1b2415f82bd0eaa 0x2b9c5488cdb06ae 0x1a160738d0c8917 0x2ad407980ef0711))) (q (q (w 0x3af21c4c0bb1386 0x7ac44f81311d06 0x225c05d82c517be 0xa841ab47438176) (w 0x2ad21abc76f0552 0x31a23d9cbcf0dc6 0x204e40087b70d0a 0x174244bc6ed19f5)) (q (w 0x104c2078bfb0b5e 0x5e444b845107de 0x1e2c42584d90dda 0xfbe43d8a7b0fbe) (w 0x1ecc68f803b113d 0x29540f68d271a5e 0x266c198881307de 0x69c15182a90542)))) (q (q (q (w 0x244c4f8858f0e2a 0x1dbc0d48ca9144a 0x257415d871909b2 0x1ee434243ef84f2) (w 0x136440c881d0916 0x121c5b282f68917 0x16b416187d50252 0x1f7c3cf8b0f0f8a)) (q (w 0x1a2094c6ed10f6 0x9da17bc34f15ae 0x288c0f687b302aa 0xa6c150812914aa) (w 0x1364409848b159e 0x289448989f10352 0xcc428f82bb0e32 0xbdc13c895d1336))) (q (q (w 0x1a141ab41298ede 0x2b9c411878d159e 0x1dbc43688771522 0x112a0aac1a909b2) (w 0x19945568a5518fa 0xfbc358899b0916 0xa6c15182a90892 0x224c0d38a090e0e)) (q (w 0x290c6548a250942 0x13643b7858f088e 0x6a44f8891302aa 0x29521f7c97d14be) (w 0x296c30883b50012 0x2e1c11084910792 0x2f44406845f089a 0x28941ba881d0916))))) (q (q (q (q (w 0x27c448981551952 0x290c37d84d90352 0x282402f851f0ede 0xcc43a1400992fa) (w 0x4ec09480348443 0xa8c154899b0442 0x128444987070012 0x244c4be81551952)) (q (w 0x290c26c81a913e2 0x148c4ae85130ede 0x40a183ef14be 0x2a4457383568013) (w 0x1cd468c88b901ce 0x1c343b78413081e 0x1d52094c6eb0a42 0x1ac433f86430ca6))) (q (q (w 0x3b4a1e4c70d0d5e 0x18645288b8718b2 0x212c22883c90c3e 0x4a43c581ab168a) (w 0x69c14d82a90542 0x157c21d80590dd6 0x111c023870d134e 0x136429081a90b1e)) (q (w 0x182435541298ede 0x19fc14d86430b9e 0x1d54567873513ca 0x208c54288bf179e) (w 0x215c42a85b315ce 0x33a405d885110b6 0xdec1c08985128e 0x1643758edd0252)))) (q (q (q (w 0xc4c09d82c5061a 0x163c223870d154a 0x1dbc26c85210352 0x7b41418bce8253) (w 0x256c4cc8a530176 0x1dbc15482a10356 0x1bac76e81a7058a 0x157c21d830d00b2)) (q (w 0x2a94189813b134e 0x14840d480470e1a 0x4a44f6876f09b2 0x55453d8ce88253) (w 0x1484375812910de 0x4a626c81a9008e 0x69e13d827f191d 0x6ac0d387ab06e9))) (q (q (w 0x26bc119809f0142 0x163c223897b1862 0x259c023855f0876 0x13407e8bcf12ee) (w 0x3ccc08281831d06 0x2b416d81eb108a 0x24fc05d82c5061a 0x1644b086eb1dba)) (q (w 0x25cc55283130276 0x1c340d489a70252 0x426c85210ede 0x275a0d3c74f08fe) (w 0xaf414280ab01ce 0x1d541ba811b1776 0x208c3c682e905ca 0x21b443b8a9115ce))))))) (q (q (q (q (q (q (w 0x211407e80c7034e 0xb6c05d81eb1e66 0x4a4056893f12c2 0xc3402c86eb1dba) (w 0x1dbc0d489a70abe 0x4ec16284d90a42 0x4a63868aa50626 0x255c4ca80bb1ba1)) (q (w 0x11fc0948142834f 0x22094c3470e9e 0x1d3c23f8129068e 0x8440cb8ace8013) (w 0x4a626c876f08be 0x11fc48e8347004d 0x103c32840278e66 0x125c2c786270b8e))) (q (q (w 0x361c438875519d2 0x1edc3dc8ae714f6 0x2b4094811d0f6a 0x4ec16282db01ba) (w 0xc34189843b0aba 0x3b745528059134e 0x1bac0eb876f068e 0x13640d485210e1a)) (q (w 0xeb2013c009004e 0x17a45d18277006e 0x247a02cc6650c3e 0x25720a1c93503be) (w 0x337c62741ab8f8e 0x266c17a80ff0412 0xcc415d8b690cea 0x1c644f8895d06ae)))) (q (q (q (w 0x20745e8880b1522 0x2ab440c8ae700d2 0x70e0e1876f061a 0x24e45838ee30285) (w 0x9c49d80090e4a 0x36344944143923a 0x24dc31781b91e22 0x1a43aa80fd03e6)) (q (w 0x2e8433a8b9116de 0x2b9c27f887316d2 0x20844988a911016 0xaec1888cb11032) (w 0x148c0a1813b0e32 0x23541a3876f0346 0x1a648e892b124a 0x25c6f4823704e9))) (q (q (w 0x24e20a1c1590a72 0x24ec034891b19ae 0x3a2449a4069804e 0x2a440ef80351722) (w 0x206448f81b50576 0x3ca419983350276 0x24ec48e80690652 0x240eb876f08fe)) (q (w 0x125a034c347004e 0x2b9c53d83570052 0x2b3c3da87b71522 0x6a40948197023a) (w 0x65e3b784d908be 0x2ab4567824b1335 0x147c4ae848b0442 0x117c0cb85130a46))))) (q (q (q (q (w 0x75c16282db01ba 0x5546548a250012 0x6a426c89f11226 0x1dbc03483471486) (w 0x1ffc33a4221804e 0x2b3c1088205023a 0x117c0cb851f0916 0x1dbc26c81551952)) (q (w 0x2abc52a42378352 0x266c3bd8a5f03b6 0x1dbc6f5819f0696 0x27c448981a903ae) (w 0x325452d419f944a 0x2e443aa81f30e0e 0x2a44573867516da 0x16242ad819f1032))) (q (q (w 0xaec38c86fb0352 0x1b8c3b7813b05ee 0x276c0e087d4833f 0xa84154879b1026) (w 0x1d520e0c2bb0e32 0x2b9c0e28ac10c5a 0x124c0e08acf1032 0x39c16d819f0912)) (q (w 0xbdc11b80dd01be 0x88409d87190576 0x27c451281551486 0x240eb876f1226) (w 0x13640d48347004e 0x317c3db419f80d2 0x65c08e837b0383 0x13640d480470252)))) (q (q (q (w 0xb6c06e8dcd0253 0x240eb82c50e4a 0x65e0cf8069068e 0x1dbc22f88430161) (w 0x19d4103811c8163 0x206440e8a910f72 0xd40da814b0162 0x37409485130a3e)) (q (w 0x9c004876f08fe 0x67c26c81a9068e 0x1a40cb813b04f2 0x2a40c8858e806b) (w 0x201c07f8b9b0d0a 0x19d47878bc702aa 0x84410282a90646 0x11c3b78acf1086))) (q (q (w 0x75c01a82db0dbe 0x67c0cb813b0012 0x1a426c81a9068e 0x3c443e28bf48153) (w 0x79c17d40038006 0x27741a989e90796 0x712058c37d06f6 0x163c24484931a3a)) (q (w 0x19fc08e80b10006 0x3fc0fa8209040e 0x1d4c3aa86851952 0x2da45d086751722) (w 0x2b9c3dc880d10e6 0x20744108a911016 0x11c17b80a91032 0xd416d86e30572)))))) (q (q (q (q (q (w 0x65c09d871904f2 0xd1c00481d70ede 0xe03484d90352 0xc9c4cd87d912b9) (w 0x70a01ac329064a 0x32a401a813b04f2 0x1ee44398ca70d0a 0xc34556881d1042)) (q (w 0x9c004876f0006 0x1a426c81a9068e 0x13443ec896e8007 0xc013897d0e4a) (w 0xfda023c069068e 0x13444bd87210e46 0x3bc0798845127e 0x9e449f802712fa))) (q (q (w 0xc03480470276 0xb6c36f84d08153 0x11c09d82790152 0x9c4be800903ae) (w 0x24fa004c00300d2 0xd419a813b04f2 0x1a4001897d0012 0x172a001c347004e)) (q (w 0x1e8440240098c8a 0x261c7978d470b5e 0x240c50a879b11ce 0x1634172402793c2) (w 0xf9a01ac8010f6e 0x3072023c4eb0c46 0x21ec0238a010c22 0x1a6525803514f6)))) (q (q (q (w 0x43444c86450d11 0x3cbc43f87550e6a 0x2a445738aa117a2 0xdd440c881b103a) (w 0x27c05080b900d2 0x10a4212817d0212 0x98c119854f02b6 0xc0407e8e830e5e)) (q (w 0x241450a8ee11ab6 0x1db437589e11206 0x4c44e18a470e1a 0x33ac16d81eb114a) (w 0x3bf405d82c5027e 0xd1c23f8001149a 0x1d3c001893301ce 0x3cbc080879a80d3))) (q (q (w 0x8c2054c801006a 0x28543cd80270fda 0x26bc0ae40279206 0xd7c04a8291036e) (w 0x1cd4322802702ca 0xa8415480a91542 0x240c4828a150536 0xbbc526893313c2)) (q (w 0x2ec4528131018e 0x16bc3eb40279326 0x226427b877b1a8e 0x192c344883f1136) (w 0x1cd40868b890c8a 0x2a845e88c030eaa 0x206c40e8a9115ce 0x1a401383751032))))) (q (q (q (q (w 0x1db437589e11206 0x31c4e18a470e1a 0x33ac16d81eb114a 0x264c05d82c5027e) (w 0x11fc0008a4d1dfa 0xc49980e7068e 0x10a449340278e9e 0xd7c5258c11008e)) (q (w 0x6dc04a80b90182 0x3af40828a011d06 0x9c034cdbb09b6 0x22940988f1d031e) (w 0x33ac16282db03d6 0x3bf44c9813f0176 0x44998347149a 0x11fc00189050e9e))) (q (q (w 0xd45f587b4804f 0x3af451d40a9822e 0x2a43e140b181fa 0x229409880688153) (w 0x2ec67582db03d6 0x3bf423f82c5027e 0xc3a78933068e 0x1b7423d8f0480d3)) (q (w 0x3a0c6f680db00fe 0x9c054410d8262 0x2c4034810d0a26 0x22940988f1d031e) (w 0x2ec67582db03d6 0x1db437589051326 0x45268efd027e 0xc1628933068e)))) (q (q (q (w 0x2d8a013c74f08fe 0x7dc344406983d2 0x2294058887f05ca 0x1a467582db03de) (w 0x190c44c8a4b0c3e 0x1cdc2948519104a 0x2a843aa8c15153a 0x206c5238a9115ce)) (q (w 0x3bb418e82ed1032 0x285416280270546 0x1c343b686eb13c2 0x45268efd027e) (w 0xc499834708fe 0x13e45fd40278e9e 0x1d5467980cd0c5e 0xd3c5b782f51806))) (q (q (w 0x2b9c4118b691742 0x22e44628a911016 0xaec189870d0eda 0x74c5578a468153) (w 0x292c587826f0c8a 0x319c67f8cf30536 0x27844818a1506e2 0x4a632183130eda)) (q (w 0x202c0aac75116d1 0x4a40c8c8191522 0x305439b85290a32 0x79415d80a90253) (w 0x27844818a150376 0x4fc386876d0dd6 0xc4c49983471dfa 0x452680270276)))))))) (q (q (q (q (q (q (w 0xc4c9874f08fe 0x2a440fa8674832f 0x1eca054c8b90152 0x2c3c3228a470c3e) (w 0x319c67f8cf31496 0x1db44f08903142a 0x14a428c81910626 0xaec0548c150e6e)) (q (w 0x28544c9819719d6 0x1db437589e11206 0xd1c77e813f0e1a 0x9c09d83131266) (w 0x1d3c23f8001149a 0xaec0aa41978006 0x305439b85290a32 0x206c548880b1542))) (q (q (w 0xc4c0cb8deb1032 0x3bf409f80270276 0x2934375876d0e1a 0x24cc4f08a150002) (w 0x1d3c23f8003068e 0xaec05481288003 0x285405d813b0626 0x40eb89e11206)) (q (w 0x1c343b686eb1326 0x24cc1a38efd027e 0xa1c5bf40278006 0x27ec0b1827504ee) (w 0x305439b85130c86 0x1f409d83130152 0x9c67588a517be 0x1c3477e813f1a3e)))) (q (q (q (w 0x241450a86eb0eda 0x75c1a389331206 0x9e00189930002 0x9d440c82231d2d) (w 0xaec188843106de 0x1d34391813b0aa2 0x255463587af065a 0x292c7688669160e)) (q (w 0x24cc4c98027149a 0x11fc00081d7068e 0x3c8c42340278006 0x305452484f510fe) (w 0x2b9c5508c5b1806 0x190c324864f1522 0x359c59388191036 0x240c50a86eb063a))) (q (q (w 0xd1c001893313c2 0x38543aa41298546 0x5565488ae70cea 0x4a40cbceff1499) (w 0x291c0ec81dd03ae 0xc000802703be 0x4a43b681968253 0x401381df148e)) (q (w 0x3bf452640018006 0x2922013c3330662 0x1e6a094cc5b167e 0xb540944197834a) (w 0x2a445508dd50c86 0x206440d8a470276 0x3bf46b382ed064e 0x264c15186eb0eda))))) (q (q (q (q (w 0x24cc1a38001004e 0x234451d41298006 0x19d445580fd03e6 0x1ee46908a0116d2) (w 0xdbc40c881d1522 0xcd409d895518d6 0xc340948a4d0652 0x401389930546)) (q (w 0x60018933068e 0x25d2013c42b007d 0x2112000c0030002 0xe4b081eb03ca) (w 0xfe4908325123d 0x4a627d846f0255 0x4ae2d5860d18e1 0x1ce20cfc327127d))) (q (q (w 0x1a0442041c38a32 0x81e2948824838b 0x826375831f1585 0x372c32681df0fc9) (w 0x22fc3a08af48443 0x30aa11bcdcb0c9a 0x9242e7424b88d6 0x15043a2424995ea)) (q (w 0x21ec12482f284c7 0x9261c885ab0fbe 0x31ea13cc76d14bd 0x1bc0f180570056) (w 0x15e55182088057 0x45a0f1c19b1d9d 0x2f440ba427b8f7a 0x3b2213fc819103a)))) (q (q (q (w 0x5ae67f837302d6 0xa0e782872d0025 0xa0a142c5330a86 0x1fc03c8b3d0e5e) (w 0xa146f6815d050f 0x7ac43482f78262 0x2647458d1517be 0x14a428c8b0c85f7)) (q (w 0x1d5439c81010d02 0x2b9c6ee8aa110fe 0x1bac40c881b1522 0x42c54043238e1a) (w 0x22e4548887f0222 0x1bac28c846d0e72 0xd2e2b08ddc8223 0x17cc1a9c60f076d))) (q (q (w 0x233c40487dd093e 0x189c314875511a6 0x2dc439c8529161e 0x21ac088834b1172) (w 0x33cc0c987831062 0x15f41918cff06e6 0xd1c38686eb0002 0x3417b411183f2)) (q (w 0x2f7c0f5801705ef 0xb1404c8185830a 0xc7418989990276 0x78c4ad8111061a) (w 0x243c0008939068e 0x9e452c89ed1442 0x17c10f409992f6 0x26604c8a5e8647)))))) (q (q (q (q (q (w 0xd2e098828502b9 0x2f7c0f582f710bd 0x255c4ca80bb1bc6 0x2b45ef42f7858a) (w 0x13e441f435792c2 0x2e8417a87551806 0x1c34548880b15ce 0x18b42e843758576)) (q (w 0x228c1cd81e10d12 0x1e0c3cd8f2f0eaa 0xa845488ae70e82 0x22e445f8193034a) (w 0x1bac39b8d57164e 0x6121bdc3470e1a 0x61616283270176 0x33fc6798c6719ed))) (q (q (w 0xdd439c88190a32 0x26640c2813b0152 0xdec5fc864b0c8a 0x1c34375800114a6) (w 0x256c4f68a21121e 0x4ea1d6c34703c6 0xa8c4cc80a9030a 0x243c3868737164e)) (q (w 0x2a64ad83471442 0x5840ae842d0101 0x4ec39c81310a26 0x206440d83751542) (w 0x5c776864f0c92 0xb640f782d51332 0x316c59d806903da 0xeb430b80a90c86)))) (q (q (q (w 0x41a381e312b6 0x27b438686eb0bd6 0x2a60c2895a8103 0xc4c18f89990276) (w 0x404083ad863a 0x26413c897b1272 0x257407781aa8103 0x2060408a5e8133)) (q (w 0x23120d5c19319b1 0x21fa1e4c8b91e36 0x300c0b488d31012 0xf24104816b035a) (w 0xdc41b98cff0552 0x24ac49a860d04fe 0x15f449b88d5124a 0xd1c386876d0002))) (q (q (w 0x21e478d888282d3 0x32b416d81d70b9e 0x246c2d583910176 0x24944958929123e) (w 0x1db4375893711aa 0x4ec17b8e45058a 0xc3418e8313063e 0xf920b4c00102d2)) (q (w 0x5a40b5cd7f1152 0x24c20b4c0810002 0x18640d6c0011a66 0x6b20b4c08102d2) (w 0x5a604081690c3e 0x66c072827b0411 0x30546d48144835b 0x33cc6338cff079e))))) (q (q (q (w 0x1db440c88331172 0x2774088414580be 0x1db451f8a1111fe 0x2754479811084f7) (w 0x30fa1e4ca0513f2 0x173c236846f0826 0x236c1e78af516e6 0x16ac70c883b1106)) (q (w 0x28fc50888ff13ba 0xe4402f84db0dd6 0x256417d899687cb 0xc341f242fb858a) (w 0xc4c09d82c513fe 0xf9651e8e4504f6 0xa146f6807f0505 0xfbe5f28c5287cf))) (q (q (w 0x1241be84390221 0x17c26d876d07de 0xdd40a240498722 0x192c32282fb0276) (w 0x25644cb837b0662 0x1244858a1d13d2 0x136c1c882210e3a 0x1db40f186eb0002)) (w 0x24c76d0792 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1008876143438897217),(1,90719507546152),(4,881451091183180280332014075940),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,131952268165252),(19,71636418715908711663075461),(21,157908300264026679235277382531611468398597),(25,71333560125763489279156357),(26,1029992711341084874621776502806),(31,103907741499416),(32,89070240825351),(35,8892299031810588311688),(36,21011316284035796488344857079613909457296381255705),(39,130857454854279),(43,97021019953573890250776605),(44,4888627755098493260315520018972829),(46,1427417854162196049566013710300546121934905350),(48,9740205152083120300036),(49,9664798852),(50,13422895236),(51,584376917404924074385321590917),(52,129757943210147),(58,1582216129874555527191914881269764),(59,212522434585259103273066868442397856799337966311882756),(64,9298239946887090839617),(67,132506655138007),(71,14942214005766452543494),(75,1139539363417579677),(76,1134996176539451420),(77,11678343335),(78,314474553264267572878445453350),(79,95668115996806),(84,1080987618177818652),(86,842255046887669788),(88,554653661449665383824548954135),(89,128451320029296518781566984),(93,102815948365981),(97,72846562344937563964932296),(101,2576128492272047016320048250077190),(103,1860033377093230611),(107,591806370107132173578044407959),(112,8707709982337003790499),(113,84628054184646193965113349),(117,11806713414681264373820),(118,207993875130472236912331505668),(129,193132549882357634578994298886),(131,10604437650),(132,14362591383),(134,4543804501661673148192130451275923),(136,11693429366128121702904687979942525981488511655942),(148,10404346509174138716187),(149,107598678076772488548032553),(155,986391685037916307),(157,1523770),(158,15571017929),(161,626464459966691111982079385749),(169,11843278096073809510408),(170,562187348620351752458955774320799220482107),(179,6491148538203333280464840870477855),(180,623960167806821912942479745048),(181,16175079625),(186,4605506799089232125968845076645362821188747270),(188,102762974726248130400165907),(192,1144036915530088609),(193,1269911),(194,1080987618177818781),(200,29322792862347254105501460070180543680689048272924),(202,10330613578821796044808),(203,970568567251504534098876243974),(204,84628054184644544429195281),(207,103916398510108),(208,1062181872851422762905601449992),(211,68915671471426349287440412),(213,119686534126683053747281926),(214,2596457951152719667378840056045590),(215,1013405584475791494),(216,2810220605802454502181747960533619841323745414),(218,15033704604),(220,1040449724912812182),(222,10920940892388331905032),(224,10367484548974702526484),(225,940873120095352198416634126396),(226,980486898604435046804801290306),(227,130869835760325128897200163),(241,316951038063898974984476008473),(243,1071983720075550921),(253,837764099160416317),(256,11678310562),(257,15436488871),(259,973058653721300481107919749186),(260,114852675792889670577692701),(262,15503909065),(263,1080992568060772484),(269,15975348768584749072420),(275,16576921702),(276,1139531664621674629),(283,2596462903820124648001714927444013),(292,38091746926302067978294099341261196273852969533485),(293,9076770979995399741523),(305,1139548160517742797),(308,596759038582118529417809731725),(316,1135039056150782017),(317,38219645628946066067619167782857678873),(319,436943829350541088065590804219347024936966),(321,65893984287358909412515987),(322,68010231660983016593006739),(323,31240651152300351843461196176707133574),(331,9076843046387410583717),(341,193133457167108237248782532614),(345,16107577516),(347,1135039063399366828),(353,1032478869355459468289701797907),(370,170428463366166),(374,316951038063971032578514092077),(376,15503917257),(379,68917073599646573250576412),(381,69521536509453887972147228),(384,855787295844155546),(387,1148550411701772486),(401,89464347903039054343880729),(406,139104060137645),(407,9335137985368012595284),(412,74356907868128918665093266),(415,106390194929469984315006999),(420,115457138711704185627746351),(421,557129844091804505550192017555),(422,1139541013557887076),(423,1396180759630569497),(425,1468231209796034601),(427,842263293224878108),(442,37726438434180851512871359130005140688626640183337),(444,89070240825411),(445,784732761025098332744151525060676454117238768216624537606),(447,59485062437015105915108400262820184068),(449,887298196832829572),(450,109412279795844),(451,950348591616016516),(452,72846340952458739624157318),(462,11953868503918762827780),(463,11953940561512800755716),(467,8707894637617501847686),(470,1080987614016184381),(471,1026932878649892996),(472,1026937276696404100),(473,2596457946921811340120965991735328),(475,21878079559),(476,21878325319),(478,14362935495),(479,15436677319),(480,15436792007),(488,8117526774615044055188),(493,42208060040567997848007791489848926358),(495,67405547480326508163293320),(498,2564896070910559240797069397422157746709798937),(499,557138911072408160958030184595),(503,19608222563472465615744608902299590664),(508,307042076882473918948337795116),(509,1148541614534877382),(510,923326993851793540),(513,9076798001593970114583),(514,986377388634980484),(515,1058434982672908420),(517,128657491853447),(520,106390194929471083827011616),(523,102762974708232082422341652),(528,129661279064764051601522700),(531,15101272263),(537,1053962173263740972),(538,71334740861516989100040349),(543,124825317342716425280978979),(544,8744603465536419225748),(545,69218973125754596944412806),(546,8707709974639616819249),(551,1513262256791060552),(552,1513254010118275088),(553,1513262256791060496),(554,1513262256791027728),(559,2596388616233801565535721243181073),(562,1080987069898653896),(563,1008921229187940496),(564,10920940890739064463368),(574,981902380739747986),(587,12544200349672429617172),(591,108210298332288151586324521),(592,16174997705),(593,8560320693827207323812),(594,76775681939150651088748752),(608,1139539913106366621),(611,107598678076772488548261924),(613,999917878962077846),(627,8302034750498034753696),(638,12819161250),(646,963886882651070610),(651,34712091307185863899253005725818393308889713082374),(653,459406197741830160),(661,2695465),(681,1135030266232471708),(683,1144042962843959422),(684,1135036313747824852),(689,1576329145255452702),(690,1576329145188302878),(699,1008928926708973726),(700,1144037465621479582),(701,732917329338174459687974780936),(707,139104395436056),(715,68010305578557651431817352),(716,1058469072567173276),(728,255045572327589054522597621764),(737,1053968771944571042),(742,13134568226422339960868),(745,747680008361279555),(748,76473155304808919395377300),(749,139105066270805),(750,74357350594493037107806406),(768,1071984270166769830),(770,193138595286318047908881178633),(792,128452869835063674763231274),(803,107598678072269438676475945),(808,269902968788186869195566759980),(826,170432825614374),(830,1139534415213011092),(834,84628054382809525573066757),(837,1648386740300103726),(838,1648386740300070958),(845,1148541614803312800),(846,1080995317913796782),(847,76775681930141252609392845),(857,314474553301111532426422091801),(858,12544339963460102823956),(859,5152301560964863849787328862765204),(860,871548477895258300936567914521),(865,39556270562335426689419636055983097770290832261124),(870,170430946590758),(872,129359564235807841105625138),(906,2576158202832879216503002648272921),(907,1062977070777000005),(909,1924881752448672614255098183005977527084704378400391954438),(910,38690238323562511285649468),(925,14020102025498287898684),(927,9224480053770520772786),(928,3449189),(936,28683330126454147512456834814838543505086860197911),(940,1720445434923180094),(941,68626081068725392844500248930141782078),(946,140203706269886),(947,106390084249006641368277017),(953,812119194395164532798566768648),(954,14352044320389790793794),(955,14499438098204019703812),(956,1825580282690812405835944039596036),(957,14647012050793696116740),(958,14610172612439680614406),(959,14794766178158820032578),(960,15089733908562725355524),(961,15089787958356128956422),(962,16980598910),(963,3481897),(964,3514709),(965,14351918195407746891782),(966,3547417),(967,1044961020786016419),(969,3350793),(970,584377824689863854081204355237),(971,9298208420038216753177),(972,386269332112014665571836854288),(973,14462598659850004201478),(974,126034132481866612198375459),(975,14794640053176776130566),(977,2023488),(978,127243058301481241373081635),(979,124825206662251983023669283),(980,129358678485806842428817443),(982,16980090938),(984,1139539913710534820),(985,8892375604548253098132),(988,3449113),(991,84628386370159656615223316),(992,3219739),(997,3416349),(999,3547421),(1000,129661795582611912733114394),(1001,9298244510967307911292),(1002,126035018231867610875183154),(1003,127243944051482240049889330),(1005,3481929),(1006,3481959),(1007,3416379),(1011,71334187369105191335133341),(1013,3547433),(1014,3219755),(1016,3350827),(1018,3416365),(1019,2535558722512516134796365530431500),(1020,3481901),(1021,3547437),(1022,5132068667451183481089886615126172),(1023,2547993),(1025,3449143),(1028,3547447),(1029,3383611),(1030,3449161),(1032,3547451),(1034,15385138550811373772820),(1035,900808995714924616),(1041,3547457),(1042,14499618272979467206722),(1044,3252549),(1047,3252551),(1051,1148553160883462366),(1052,774708206148550700),(1054,2150183033198643116711202311913476),(1055,33551602663466231138893870),(1056,14610298737421724516418),(1059,15053020595190753755202),(1060,1144003375592931454),(1065,2793753),(1066,3449173),(1068,2596457946921479298736985873817625),(1071,1026909785281298532),(1072,1053962173263609884),(1074,138553028739168),(1076,1035916984536039526),(1081,3514721),(1082,117658617004164),(1085,3416421),(1086,19275915564526236795160171968593469476),(1087,1396172513494769686),(1090,135256105328856),(1092,316951037252314309278749409321),(1093,954852191243370580),(1096,89070240825408),(1097,1135039611745788028),(1098,1396172513494917161),(1099,8458014897930527936529354805551140),(1102,89070240825368),(1103,1134996176338190460),(1106,1008895386771816544),(1107,21270183535852147602661353454072987698),(1108,2023623),(1109,3800322045598559969312),(1110,128657491853376),(1111,1139548159779242141),(1112,66498779121444518171295876),(1113,1053962173800874068),(1114,1067470223769706644),(1115,66801232054392092378579076),(1117,76473782548156669234938056),(1118,990909029164671124),(1123,96716463925156081484242976),(1124,1130522268021661844),(1131,1052278352537139713558777528328),(1133,71782125306129033434434345598039244868),(1137,32644797613771822331174953),(1138,1144037465621504158),(1139,193138594917351635189179219972),(1142,31133566376630258487336996),(1143,7859155233203050152083),(1144,527425932905113608858195280020),(1146,1031445275377049801),(1148,9224480051571094864050),(1150,67103352950441143751065734),(1158,8191345281055680061597),(1160,66801010702470958015553683),(1171,65893984296366659362726035),(1174,139105066909720),(1188,596749063320563530166000779398),(1191,1126004372998037658),(1204,71333523232275341860118673),(1216,9297996777242667491372),(1219,554626153516774707917492453380),(1222,792319407653467450360950235161),(1232,1144037465084567750),(1233,9408965512753543569554),(1234,846774598091571333),(1235,21270224100671354205007912149505785888),(1236,140203907670214),(1240,1032479775274921298433713315860),(1241,1801509126556827678),(1246,1130524467246309524),(1249,125906632155284),(1259,13904122818233013486354436),(1261,118780098020886115820675078),(1263,1139541013557887020),(1265,11806492721257092964381),(1267,767597181486169334589848281147),(1269,589888),(1271,89464237222574612355031048),(1273,107598678076771387828633636),(1275,8117414157133615825029),(1277,8117414164280441520261),(1287,8560320691627378376852),(1289,1026932878649893029),(1291,9335106465116342353948),(1293,9298212976966775767068),(1295,1139548159309480109),(1299,1135035763589218428),(1301,138552962375804),(1330,114852565085389885318594589),(1331,84628386424220445135052825),(1332,11806488233050628390960),(1333,42374031000832675645466398811871576228),(1335,114852675792886373586272315),(1336,1139548160517742805),(1337,2150158270771006118228631549427716),(1339,12819316881),(1340,1139540463466602721),(1341,3416405),(1342,9224480051571229081778),(1343,1396198905532104754),(1344,2596457951152867254853227287904276),(1345,9408839397116543647876),(1346,3481957),(1347,89767022219441209998868516),(1348,742796666782169733297973993489),(1349,2629929),(1350,1053968771944571045),(1351,596759340850394841636372840584),(1352,3383607),(1353,89464237222583958203867144),(1354,132506520920279),(1355,255035295425023582961746124832),(1356,3383655),(1357,35062907538965853551042601),(1358,114852675792886373519163437),(1359,8892344075504718184593),(1360,3416445),(1361,3121473),(1362,309521885637894506920878243865),(1363,14056995480657270898720),(1364,15638257688),(1365,584378427639960483573290868876),(1366,96718751479049958346686489),(1367,1085493419445690532),(1368,96718677692073663508480025),(1369,1085497268139327537),(1370,1085495068914892973),(1371,871548477895258300936769241117),(1372,14496350232),(1373,842270997860294804),(1374,959370086669648029),(1375,193140408490553001469529890820),(1376,124826092412252981700476978),(1378,3121467),(1379,2109588490735310581555671108599816),(1380,9076798002144061595846),(1381,72846340952459289380028561),(1382,15504023768),(1383,96718788372538105765691417),(1384,139654083911805),(1385,9224480046622621474994),(1386,102762974726248130400378900),(1387,3137847),(1388,9076798002144061595798),(1389,9076870068535266418854),(1390,4259758153341894388642371791951144607871352950),(1391,1139548160047677613),(1392,124825944802264998271008806),(1393,9335160513813053661347),(1394,959364587500781715),(1395,3383679),(1396,9408839395470833500310),(1397,1013428677710069917),(1398,9076770979996407218326),(1399,972894631594459205),(1400,316950433379682281980768419869),(1401,16175005895),(1402,13134568225872584286281),(1403,127008090161224),(1404,1139531664620732460),(1405,1139548158973935773),(1406,139102516633757),(1407,574473094970082794893887996036),(1408,1139534415078768788),(1409,990912329042010260),(1410,1139531665762721980),(1411,1139548160852983981),(1412,103064320593290271475793932),(1413,17114661080),(1415,2150158270771006118235229424582662),(1417,1004422574141300882),(1418,105015240040582),(1419,127008962281581),(1420,999917878962077719),(1421,1139543212447015100),(1422,1112515016337727652),(1423,38690238436163495743938608),(1424,125358553669749),(1425,120960709206164),(1426,114852675792886372512530491),(1428,8523368657784919367830),(1429,193138595101796555179694358532),(1430,1148557009375518910),(1431,140204713017564),(1432,139104999809221),(1433,2576170576490284032236265043787782),(1434,1139538264443338925),(1435,846774598091694228),(1436,139099832082580),(1437,1062977070912282820),(1438,619026846056096037842839535750),(1441,1032473428561955796012945842181),(1443,1022438076189417620),(1444,135256105222345),(1445,139102986395805),(1446,138001259675772),(1447,1139529467410686109),(1448,109960961777736),(1449,139642272211003),(1450,1148555359034204350),(1451,139104126533696),(1452,1148522920890466438),(1453,9298167914030587977789),(1454,9297996750854388424749),(1455,940873120169152685510756892701),(1456,16175128792),(1459,14020102025497213894707),(1460,170432825614358),(1461,102763306790159455309414420),(1463,94905362591999278646181930),(1465,881448370657337264749968433157),(1466,1085496718383685828),(1467,316950433269028853980017942569),(1468,990912329042010308),(1469,42207877511263383744038906176084705445),(1470,9076811514592278274246),(1471,797232802361991302),(1472,9076770979996406825031),(1473,2048741269480400219812491260272662),(1474,20771662175345689708212642909652328473),(1475,10920936402532599889928),(1476,10920936417926232481828),(1477,114852675792886373586591804),(1478,812119194395110487953636663304),(1479,84628386437713650757304337),(1480,1396172513494843433),(1481,96718788228421268288020505),(1482,63145550647122476612680803369643114532),(1483,2629913),(1484,10367362937489434476576),(1485,3514649),(1486,128655344099495),(1487,9261256435132012273865),(1488,1396180759630700585),(1489,71334187369106840803901597),(1490,89464347790447414392070149),(1491,8449626716386507464867),(1492,8302007727798409789597),(1493,84627943648301887787311124),(1494,135255299915977),(1495,140203102314697),(1496,12544673229832528240660),(1497,102762421346446116274118676),(1498,1004422576154566802),(1499,102762089264516543759417349),(1500,102762421346442267177754644),(1503,2576128492272046993798200480104454),(1504,2924841),(1505,89767022237457257977118756),(1506,96718788228421268220911641),(1507,292180447926948686237725278216),(1508,2596405940442917354560615774158856),(1509,31435871632025957303656456),(1510,69288362297324820596267217313528881188),(1511,1031427680707649684),(1512,3449129),(1513,2596405940442843567584320935952392),(1514,990910679707459780),(1515,15503892681),(1516,1445712109395918889),(1517,35062833729470457507553316),(1518,2596366326361586435410575623372808),(1519,102815948374164),(1520,1053959424954695720),(1521,114852675792886372848066589),(1523,17047535735),(1524,2329489014506730290142142308689471067226926271738367164422),(1526,115457101809206639528230974),(1528,131403183644834),(1529,68626385290013864731880937121567457321),(1531,93699942347398217106112574),(1532,1080989263283986477),(1534,314474553190449071387222319136),(1535,1032480683002335215376782622780),(1536,9076793500193768792262),(1537,115457138711705835902058558),(1538,1139543211641372845),(1539,8782540876508037190136792321564680),(1540,1148555360443678879),(1541,9408924972109620912304),(1542,1085498365838729361),(1543,56825896815999337094086801),(1544,8154447273364238590130),(1545,9298226489421435977940),(1546,114852675801898521180471356),(1547,1148553160682168510),(1548,1085497268139065455),(1549,117658617004167),(1552,8892375604548789969060),(1553,1085498366912733360),(1554,14564270144),(1556,1148553159742546110),(1558,8744815141316982169778),(1559,9224227824150619988131),(1560,1085464828586475654),(1561,579424855127228824541048578196),(1562,72846451448269549845381283),(1563,10920940922624901677064),(1564,7221379648655332684584615657373716),(1565,102815947333653),(1566,1085496718316232877),(1567,1393944954803470532306562123364968728857985028),(1568,63145226135999178799854289615189409812),(1569,108203214782563847118823465),(1570,15369691337),(1571,2251540604600547894077766844416004),(1572,70126147164364328548991108),(1573,8523427202930136350852),(1574,1612345298226036777),(1576,2023526),(1577,108203214755541699464314921),(1578,193138594917351632440735694852),(1581,129757876101284),(1582,102762974748764479068282905),(1584,15101272088),(1585,14563409944),(1586,15436816583),(1588,6287861437478485036451390524882948),(1589,1008892082800304153),(1590,9076770979996205891733),(1591,1080995318115123374),(1593,1008916273667153945),(1594,1139548709065424936),(1595,9335183033460592312404),(1596,84930765507130335947202580),(1598,30528955996465789566951449),(1599,8458349182547436151350929610416148),(1600,9076843046387410583663),(1601,7221379648655221950059385349939220),(1602,15101272128),(1603,139104999932061),(1604,96718788507646094385324057),(1605,1139539913710731452),(1606,102762974748767778006278164),(1608,128657491853352),(1611,12544308436063486500884),(1613,12987084341976047935520),(1614,75566940325728392431321220),(1616,139100904849436),(1618,139100905013276),(1619,1261056276323049479),(1621,96718788507646094385455145),(1622,89070979162136),(1623,1139545960823275707),(1624,96718788372538105765781533),(1625,10921215642752396894246),(1626,84628054292737532555853841),(1627,837758601670074426),(1628,107598678076773038303813667),(1629,1148555360443678783),(1630,1139541008322428956),(1631,139104127590618),(1632,131957100593356),(1633,139104127500461),(1634,89070979162196),(1635,8892344075504718553248),(1636,139104127500352),(1637,139105066909760),(1638,1139548160853319900),(1639,63475626803866295497465273195050983486),(1640,540420573343902236399103891997682659540996),(1641,89464348029139843910148101),(1642,38387305919409498479984711),(1645,51509978354137316664296981290180280324),(1646,103366039601189),(1647,65968943141580608305769767914208116742),(1648,9335183037309419749416),(1649,1148542164492017842),(1651,425883413369146834369548369936),(1652,12544308438262711230531),(1653,1008895386972848156),(1654,945862360236449245787837022270),(1655,1008910226822627356),(1656,131954079268892),(1657,96718788228420167501291537),(1658,554629177676250378731163729936),(1659,72539460291987127899766800),(1660,628911625031406149845175746576),(1662,102762974726249779869425732),(1663,96718788507646094452580393),(1664,1148555360108077215),(1665,309511609325692414002767011862),(1666,2048768509300306193827614299308036),(1667,1148553161084854494),(1668,33551602663466231138893873),(1669,89464348020128796163465224),(1671,71333560125763488809443477),(1672,8892344074404938490016),(1673,132506655170733),(1674,1035916984737120284),(1675,107599010100150317097525289),(1677,102763306790157805840179220),(1679,95118762942611),(1680,84627943648315082530856985),(1681,76170222585368194450989117),(1682,9408965510005369086167),(1683,1085495068914458787),(1684,20771662145633012960815346511126167597),(1685,619035913036677177452637946002),(1686,5111736741454959920948084743143484),(1687,1085495068914647213),(1688,2352977417163207235203741757112328),(1689,15571099863),(1690,1044962122311188642),(1691,767547912445664095210085416964),(1692,421999318507089066469463930456059356192793),(1693,465517444485211665817465389188),(1695,59489240989777104305813159375188410409),(1696,2596457949340068839245044148207648),(1697,1022435876964696212),(1698,70126147119328882098208916),(1699,1769950940862922756),(1700,8892344072205713907872),(1701,626473226154834541713504747720),(1702,76472970819351034809909448),(1703,2941239),(1704,72846340934460285912645768),(1705,10805764242),(1706,5111731758258414539489968646234137),(1707,38388006981259838450270240),(1708,4783844719658173783717840275825563337740255257),(1709,9224227824150619857043),(1710,2190750330402161762012256058769428),(1711,1139540462795399294),(1712,122060220833990),(1713,9076883580983483097254),(1714,11806492721257092972575),(1716,4888526236156368524870305942093964),(1717,2596457946922032773125039213584444),(1718,1139543212245614718),(1719,130870905883163232532135961),(1720,292180447484226824620203999240),(1721,65289927305007552445276183),(1722,1085493417432350883),(1723,139104060334268),(1724,1139548159779446972),(1725,10957658747848140128288),(1726,1139540463197987004),(1727,135256105296073),(1728,871548477895258300936769216537),(1729,1044961021927170211),(1730,316943782295268407325575421984),(1732,71335183677956398759051412),(1733,2596366326361660276430065990025224),(1735,9335178533708785746077),(1736,139102919499964),(1737,2576175540340474259265989263196185),(1738,292185283630272185699372548104),(1739,135256105197769),(1740,96718788372538105631416337),(1741,539070410129024260783701088647439603744828),(1742,114852675792886372445421597),(1743,39553203945808521255401133573806749152180040695814),(1744,140203907670232),(1745,67103352950441143750934551),(1746,108203214755541699262816303),(1747,990910679573217413),(1748,14020102025498220863548),(1749,959364588775964829),(1750,2150185509078721673959301611405318),(1751,9408893443614365548702),(1752,41543364920463858403387307941611061410),(1753,84628386370159656816549908),(1754,1135039056150536257),(1755,1008923970248548377),(1756,84628386370172851560062996),(1758,76776124724033519018672156),(1759,11693407061299534870681953027767661169450737238037),(1760,9408965512754818957487),(1761,1053966022695624867),(1762,66498890031626627358703748),(1763,123315045777658493968957506),(1764,15436013632),(1767,139100973129882),(1769,631425893670513640128393232596),(1771,702614872546091032),(1772,68916741670855888258367620),(1773,15571026046),(1774,124826313813707115767250985),(1775,1008928926708973759),(1776,77078245480485829444559047),(1777,1026909785482362908),(1779,107598235323386772274618404),(1780,1139541012483776675),(1781,6490995051168107917877686804258857),(1782,66497819940297229112336524),(1783,871548476862218111511356252177),(1784,619044377214708616912591798437),(1787,1112518865903722660),(1788,14020592919508079575100),(1789,139104999932091),(1790,68915708495540880294445188),(1792,8449581680390569533588),(1793,75566534542408513138040986),(1794,972894631593811989),(1795,124523639533361798771671076),(1796,74659729681894429093560452),(1797,1144051755916443772),(1798,93998484012079937745469490),(1799,2023550),(1800,5152276789468475225108085965226110),(1801,9298244510966569345148),(1803,16783085638161379763908153183918301207),(1804,589386341560348899265717274439046889021465),(1805,589386341560348899265717274439045479604230),(1806,1148553159808393279),(1807,1135002224927326332),(1808,1265576370638307350),(1809,1144039656389091391),(1810,1062978720246833316),(1811,8080529691580627828893),(1812,8892389116999154548900),(1813,13540261456164526620678),(1814,1139543212648267964),(1815,13422993545),(1816,1085498367650930864),(1817,8449599694786998206597),(1818,9335065914577821614165),(1819,139104999809212),(1820,140204712763580),(1821,7969952822025367298181),(1822,968391031631978653),(1823,1080989268317118505),(1824,41543364925418944029009601040052035788),(1825,131956832239721),(1826,126457259827301),(1827,631423777312360461390694465683),(1828,959364588775956637),(1829,126459138990180),(1830,138553901154423),(1831,77078097884011944036024486),(1832,11806713380046446755872),(1833,11678310565),(1835,126458870554720),(1836,75566755957381139312214060),(1837,77078245480485829981479129),(1838,1148555360443547711),(1839,1139527816330846334),(1840,1108004270019068039),(1841,54500457450346697638560182733929316360),(1842,70730204146716229030150216),(1843,8117540287063193190533),(1844,9408924974859943542985),(1845,9224480048271284650147),(1846,1148557008570065101),(1847,8634058123378244501636),(1848,1053962173263945860),(1849,1053968221517553861),(1850,10921215642751927107592),(1851,1053965472738410592),(1852,128657491935436),(1854,8855491117553848434820),(1855,9224480046622352752787),(1856,76776124651994072762384510),(1857,67707963312574717930692756),(1858,631425288764845945698136006820),(1859,631423777423040927482622025906),(1862,9408947492308324499622),(1863,1148557009711120606),(1864,75566940541931415745913010),(1865,139653413519479),(1866,71335257478451739890499797),(1868,17046626328),(1869,17047404663),(1870,628950013407461923093472321662),(1871,17046626368),(1872,1085498367919587473),(1873,1148557009711120574),(1874,1053967671761666148),(1875,132506520846462),(1876,128657491853336),(1877,212522434585249575366793082165420882310329876802019334),(1878,1148553160883396823),(1879,5172633493308538249684900942389463),(1880,139654889177207),(1881,9408695264887715373203),(1882,9408924972109150945425),(1883,106393626163482031922282528),(1884,140204578537635),(1885,8560320698771720806533),(1887,75566940483363176556175494),(1888,8449455560355388473408),(1889,6490925727432602161681675885813788),(1890,3813556047655863219273580453986451),(1891,76776124651994073097543806),(1893,1139548709065507020),(1894,596758432495665540243569868934),(1898,13134644787066249257001),(1899,14094388903002306756670),(1900,8634058127776761315525),(1901,68916741670855888258506900),(1902,38388006981253791136333853),(1904,470474041341850402655652970643),(1905,139104396026044),(1906,8412616112100734443564),(1907,139650795921569),(1909,107600485893721058859302980),(1910,96718788498638895332040745),(1912,7932942211147155800211),(1913,1040457422232682694),(1914,1026867449184165952),(1915,1026932878649893005),(1916,20804255751),(1917,4605397923188855557512458566089260153243680818),(1920,10921215642206197907497),(1923,1040457422366998728),(1926,1139539363417530432),(1927,38690312232139293054165030),(1929,96718788498656487719551005),(1930,124524082349806706055938108),(1931,4259736372611630898818654932863208900633542679),(1932,7708083210902230074478297239486505),(1934,23021148760014644191595623666231735954231065100420),(1935,3568293477440509266164672246844772583339425833),(1936,96718788372538105765666845),(1938,9335119983066211524672),(1940,792358096674179757583542591512),(1941,1139543211641512124),(1942,1582216129874555527191914881294342),(1943,534975390778069401881089139322836465270788)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2462740 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x234c46d824b1805 0xfbc1be84391c32 0x1db426d805f0722 0x3f443f41458b56) (w 0x223426582219012 0x92e4448c530ab6 0x1f7423681c51885 0x2e4440088050faa)) (q (w 0x1bac1cd83971a8e 0xdfa0e2c5ab0e1a 0x1f543ee85cf03b6 0x3cbc400880510f6) (w 0x16ac02a805b1a8e 0x1f8473a437d83f2 0x7e46368bf317be 0xfbe0f58bde8793))) (q (q (w 0x11e440b83f781e6 0x20bc0e2837d0792 0x2ec12583b7105a 0x2754479894b1312) (w 0xb1417d814513f2 0xc3418e83130276 0x78c38686eb0092 0x427483bf0eda)) (q (w 0xbdc09d40498df6 0x444186831d0626 0x286448389e514a2 0xf9469986090092) (w 0x1db4000834703c6 0xcc402c404982d2 0x34545e7411183da 0x2ad41988d270dc6)))) (q (q (q (w 0x34cc13d414592b2 0x306a0e2c0010c3e 0x7b41c48d271a3e 0x2d42125c9531322) (w 0x26240f683891a3e 0xc7c125813a84f7 0x34cc0e2831d0626 0x20402480010c3e)) (q (w 0x4040816b02d2 0x208c78f87548093 0xf2c419883b15ce 0x1914420882f0772) (w 0x23fc4ee837b0c96 0x1c7402f870d1422 0x27fc2f5876d0722 0x18444ff41c5868e))) (q (q (w 0x11fc7838a3d038a 0x173c61d8118838b 0x2004403887b1736 0x46c3bd81aa85f7) (w 0x236c698878d01ce 0x7dc0fa86cf057e 0xb1417d82e505d2 0xdee3c08dc683ef)) (q (w 0x232c43d8b430b92 0x7d4300867f0eaa 0xdf638686eb03e6 0xee632586451a11) (w 0x23342e4821f0eaa 0x2014401887b0f0e 0x11b41be82e71002 0x17ac38686eb0d9e))))) (q (q (q (q (w 0xdf428c84948793 0x1bac36882e70f12 0x385c10f437d8e1a 0xdf415e82df043a) (w 0xf2446d88090fd6 0x34d42d481f701fe 0x23fc4ee89910176 0x17c30883911422)) (q (w 0xc74186876d0dd6 0xd1c189813b058a 0x4ec17b895313fe 0xc3418e8313063e) (w 0xef478384d5038a 0x11fc6bf8d330e12 0x12430c86f90002 0xa024c08102d2))) (q (q (w 0xcc41ab80ad07ce 0x2da20b4c93f12c2 0x156c07e8c0315ae 0x2bd20e2c4c9099e) (w 0x21e42948b690ea2 0x2b0445388091022 0x714372846b11b6 0x2df40b4813b0576)) (q (w 0xcc4381870712e6 0x16ac11b871d12c2 0x25e41df89770722 0x1bac30486190c3e) (w 0x24fc26d896d12ce 0x24744b5834703c6 0x7163b680010e1a 0xc299847b1219)))) (q (q (q (w 0x78e49f835702d2 0x40e28d3312e5 0x4d408480da838b 0x14242b580030ace) (w 0x78c1ab80ad02d2 0xc7c09d893f058a 0x5ac0e2831d0626 0x12604080010092)) (q (w 0x1aa20b4c4010d3d 0x224c52141c58536 0x1240f1c57d10ca 0x2d2a024c0010102) (w 0x13a456640818a8a 0xc6c21941f79e0e 0x38dc32d853110c2 0x218211bc7470e92))) (q (q (w 0x2e221bec65f0a62 0x16ac15181df150e 0x1d342a0892c8793 0xf961998669160e) (w 0xf2449b8c6116c1 0x24d437686110722 0x24e41f2891f1252 0x178a1f2c0010092)) (q (w 0x2a5453c8f0716f6 0xf941f3c61f0cc2 0x4024874f08fe 0x14c475243e59272) (w 0x1d1c3a48e370cae 0xaec3d68746881f 0x77c47188ed0c86 0x70469044398546)))))) (q (q (q (q (q (w 0x1d244ad851301ca 0x136c39283290102 0x320c102836e8897 0x29ec43d881d0cea) (w 0x1ed43db87b91522 0xd1c0cd80e51a42 0x77c5e189ee889b 0x1c8c32189df0546)) (q (w 0x22bc3a68721090f 0x11344ad8545066a 0x17c000844b0276 0x1d32245c3910dda) (w 0x2182249c5410ce6 0x1d1a268c7210e46 0x124c268874906fa 0x83a1bec30d03f6))) (q (q (w 0x124c11484c10e46 0x256c4cc8545115e 0x112c09d8311061e 0x1241c8848b061a) (w 0x38fc1f28a530002 0x3ec16d420f940e 0x4c005801503e2 0x1d1c71b85310cae)) (q (w 0xb140408b070e92 0x2e620f8c7250652 0x26540cd8d210546 0x8a619a833312ae) (w 0x25645b084e912a5 0xcd4650844b8792 0x1844225448b8c22 0x2c1c24984d08897)))) (q (q (q (w 0x121a225c44b1282 0x1514457874d1c5a 0xe44226848b0896 0x112e02f86ed0c22) (w 0x1c8c1a68d7d1d49 0x112c114840f0e42 0x11fc0f8813b0682 0x38b439189de8453)) (q (w 0xdf42a288af0e9a 0x8a4188830f061a 0x12423f81f10276 0x21c50242298002) (w 0xaec5c8837d93fe 0xa8c1b788191522 0xccc4a589890336 0x22ac1be440f866a))) (q (q (w 0x2c732437d8336 0x1c8c249844b8026 0x1ccc72c89890e42 0x7c41be813a889b) (w 0x199c225437d889a 0x22bc3a68e2d0e46 0x103c1be894b0a8a 0xdf623f81f10276)) (q (w 0xdf4186830f0899 0x8a40f8813b0682 0x4024847f041e 0x231c4cc420f87ca) (w 0x66c69087b9103a 0x4ec4ad82298682 0xdf619a83290666 0x1d1c3a48531197d))))) (q (q (q (q (w 0x1c8c76c440f8e4a 0x2b7c53c85e70e42 0x112e33781ed0926 0x22bc3a68723197d) (w 0x112c114895b0a8a 0x11fc1be840f0276 0x1c9404082368453 0x19b42194237861a)) (q (w 0x22bc645874d0e46 0x4ec0fd830f0a8a 0x8de186844b046e 0x8dc1f38229140d) (w 0x83c114c74f08fe 0x83e1f280010092 0x1c00880d31bf9 0x18e416283091a56))) (q (q (w 0x5ac49c42378cee 0x11021bec001041e 0x4c0058d2b01f6 0x14c416282370cbe) (w 0xca43a487471c6e 0x22aa040c7250102 0x190c47143e58336 0x256c2a283350e9a)) (q (w 0xd040008a5907ca 0x164c1ef440f8546 0x13241c580530e9a 0x133c2e7821d0c86) (w 0x76c65c83b50df6 0x11ac1bf8c531482 0x1f543c387dd16e6 0x2e44400880510f6)))) (q (q (q (w 0x29642d582bb03f2 0x103c4cc8333121e 0xbc41e18a530dda 0xd0438c800109e2) (w 0x390c23f80810276 0x13c4178837d02d6 0x14e0248001041e 0x5ac0298c451481)) (q (w 0x2474029c001041e 0x83e029897a8103 0x151419a8ce1115d 0x4274897286fb) (w 0x3fc4eb437f80a6 0x2da4153829f03fa 0x20041b7834f0cea 0x1bb401582491036))) (q (q (w 0x66c1a087190722 0xae2d582bb01ca 0xccc583849318e9 0xc44015896083fb) (w 0x25cc37d8b7d03fa 0x2d8457989791c8a 0x4ec1be893f06fe 0x83c0b581f112d6)) (q (w 0x25dc000804908fe 0xf9a015c08100a6 0x124015820f02d6 0x6000874f08fe) (w 0x2bd2015c193032d 0x18d42e140498c86 0x20619a88ae80a7 0xcb20cbc4f105e1))))))) (q (q (q (q (q (q (w 0x192c39a41fd8cd2 0x45a107c6eb0a52 0x1272124c19b01ca 0xa3c04d432d8d96) (w 0xa3e2168ef68137 0x39221bec42715e5 0x19843e9437f858e 0x103e3348e1287bf)) (q (w 0x305a213c6fd1d19 0x1bdc75144338dfa 0x112e37f8eac8883 0x27ea226c5bb174d) (w 0xc7c53244878662 0x130638f87488917 0x382141c32b0505 0xcac14240e1864a))) (q (q (w 0x13463b68a2a850b 0x2d7a27bc2cd1dc1 0x183462144fb8ed6 0x15863768b7289ff) (w 0x3c4a197cafd065d 0xcdc0a145678ee2 0xcde195834a8287 0x343a1a5c0bb1c21)) (q (w 0x1bcc04e456b85ae 0xbb63b682ec813b 0x3b122c6c31f15e1 0xe0468245b38656) (w 0x28e0518f2c8703 0xfe2316c3511e1d 0x1dc41d943f9886e 0x10de3808eae8767)))) (q (q (q (w 0x2f32329c6ed10f9 0x1b04667466d8dda 0x2c616680b08cdf 0x386a339c6f30eb5) (w 0x184470c46898c22 0x1aae3f686c28d3f 0x2fa2361cc4514d5 0x1bd427f46d1863a)) (q (w 0x16363b8858c89ff 0x18b2021c0430145 0x182c32940a38de6 0x194e26b866c8c5b) (w 0x145a336c6c31599 0xa7c36845178ed6 0x1b0e11a8d2a853f 0x125a368c46d0fa1))) (q (q (w 0x1bcc00047358732 0x14ae29583ca8e87 0x1d4616d8ebb1891 0x1d4e00580151939) (w 0x922286c0d90a19 0x2f64655475b9c42 0x93c2e747a18576 0x73475f424f95ea)) (q (w 0x3e4078889c839b 0x1eb627289308f57 0xbb23d7c333160d 0x13d458742ed8546) (w 0x370c5bc47bd8c96 0x352461a83af1d52 0xdcc534818f0536 0x32023e1c76d068e))))) (q (q (q (q (w 0x1d5437c86190b7e 0x206413f8ae7126e 0x5ac49486110f86 0x246c18f893906fa) (w 0x3e43d582d905ae 0x24ac49288d501ee 0x1c343b6874f1d32 0x24d4176891f09da)) (q (w 0x24823e1c91d068e 0x3b6c2898bdf16ee 0x1f1e49a86e90966 0x1db43e384711261) (w 0x24d41a382ed123e 0x24e40b58b61126e 0x1f0e276891d0f86 0xc7449089c3123d))) (q (q (w 0x2a5449847c78626 0x145a3e1c7c31272 0x2a846cc8d6519fe 0x1db446988cb1046) (w 0x24dc61e89208a2f 0x22e45488bf316d2 0x14dc07e87391d52 0x2c8c26685130a92)) (q (w 0x156c27284710df6 0x235428b8bed1262 0x1c343b6892b124a 0x3b7448d82ed123e) (w 0xa0a3e9c3470dd2 0x1f762a487d98a6e 0x7ac44e87e5821a 0xc4c49082c517be)))) (q (q (q (w 0xcc41bf89390fa6 0x3b7448f891b01ee 0x1d3c74c86e905da 0x24da3e9c933068e) (w 0x2a845c8873b162e 0x1aec40c881b1522 0xc7c2938edd0ace 0x247407b82d91236)) (q (w 0x24a23f6c76d068e 0x36240ba83a30c1e 0x206440e864317a2 0x249446a8eed013a) (w 0x7e43b683471256 0x1b8435b893082eb 0x5d448f81ed155e 0x187c3a789370f5a))) (q (q (w 0x144c5b38efa82eb 0x11c45918e6115ba 0x2b9c550893109ca 0x247c77688191036) (w 0x5d437c85b71a26 0x1fb43e389390c3e 0x1f0c49987d3126a 0x1d3c74c876d0e1a)) (q (w 0x12c20bac347123a 0x1d3436e892d0856 0x2aa449b46b78e92 0x24d23e1c3470872) (w 0x1b5c38487c30bb2 0xccc58089bd123e 0x13b429e86b705ae 0x17660ba893b123a)))))) (q (q (q (q (q (w 0x247c4908725160d 0x246c7948f211962 0x183413f46b78b0e 0x1adc3d68b61126e) (w 0x249446a89351272 0x24ec1a3891d1256 0x1764499876f02ea 0x37dc3d6870884ff)) (q (w 0x187c771866105aa 0x5d449d827f1272 0x38345c84175925e 0x1d0c0ba427f8b56) (w 0x22143698ccc82eb 0x1ade73984b08bb3 0x1b5e36e872d0e5e 0x38c22ecc53d0bb1))) (q (q (w 0xf41c147c38cfe 0xebc2158270807b 0x16e47144271851e 0x1f4e3a18a2c8f8f) (w 0x1fb637980011469 0x2f7c404c0bb1989 0x204e2748a2c9023 0x377443f855b1631)) (q (w 0x2e1c3f08a2d1522 0x204c02f8b611466 0x25c41be876d068e 0x1fb400089fd146e) (w 0x21c74d482f82ea 0x1d3c417808797ce 0x5943cd482f8fda 0x9fc08382a91a8e)))) (q (q (q (w 0x3f423584791b2a 0x1bec2ad84cb0992 0x234c5168c030692 0x2d84519868903f2) (w 0x78430883471026 0x17c3b6870d0dd2 0x28dc518897106fa 0x23ec50689d913fa)) (q (w 0x20bc0ba87ed0002 0x5963a787ed010e 0x1ba418e864d1709 0xf3c15e8dac9027) (w 0x157433780cb04fe 0x1bec07e80ff0d02 0x2f1c27f8bed0692 0x20ec44688d3145a))) (q (q (w 0x17ac34481f9077e 0x17c4ec8a0d11f6 0x1844374870d0eda 0x6a400089fd09ba) (w 0x15741dc466f868e 0x364c6ab8bd30eaa 0x1ba4386876d0a2e 0xf2a1dcc3470352)) (q (w 0x239c3ed8395872a 0x28415087bb0a36 0x6dc5638bc70236 0x3c7407e81050e2a) (w 0x4340988ef10a26 0x7ac445800d018e 0xb1405d8cc517be 0x23ec1dc83131356))))) (q (q (q (q (w 0x137430889d9141a 0x3b744a883310352 0x204c4c786e9068e 0x17c51b870d145a) (w 0x15741bd40c7945e 0x362c6c98d5701fe 0xd1c0d486e90eda 0xc4c40889aa86f7)) (q (w 0x75c0f081db06f6 0x3b744a8866f018e 0x1374409898f068e 0x28bc02f870d0dd2) (w 0x27f451b8a3112e2 0x447d8a0d13b2 0x31e379817502ca 0x596374831d17f9))) (q (q (w 0x10d622c866b0869 0xdca337c4dd1475 0x20461a38b871516 0x20be0cd805f0eda) (w 0x210417382bf0ef5 0x191440c8d9d1522 0x355c1b988c50c96 0x23fc1a3868903f2)) (q (w 0x66c37886e90eda 0xb9e41781db03c2 0x36a439c83490f79 0x64c0d28ddd098e) (w 0x1f8444188c511a6 0xd1c5c386891022 0x1ba4386876d11fe 0x131e4ee8a1100be)))) (q (q (q (w 0x190c03e84451795 0x2f7c39b88750276 0xdfc0eb88c51a3e 0x131c34480f70662) (w 0xb9c69688ff12a6 0x17ac3748a1113ba 0x17c3b6870d0c1a 0x1bec2ee42e782ea)) (q (w 0xb9c4ff444589ca 0x31c2f583bf088a 0x131e2768b6085cf 0x284447f83b91475) (w 0x28ea1dcc74f1d36 0x3a6c50888ff06f6 0xee40f081db0e9e 0x28fc263866f13ba))) (q (q (w 0x786308805f1482 0x34244238cd30f01 0x1d5415e82bf1b3a 0x2b9c77d8aa117a2) (w 0xdee40c881b103a 0x355c1b9864b0c8a 0x288448783470de6 0x1c343b6819b13da)) (q (w 0x2bac4ad43b98dd2 0x39841be83b90de3 0xee627286fb08e2 0x240c4f08a1506f5) (w 0x3b741b9864b0c8a 0x66c1a386f31aae 0x1844374870d0eda 0xa3c04d827486f7)))))))) (q (q (q (q (q (q (q (w 0x12d476d86591ac6 0x33bc4c980f71866 0x1ef6525861912aa 0x20466c98d731b15) (w 0xbb43de84dd0352 0xee41bd83470de6 0x1bec2228e61077e 0x18440f084e508e2)) (q (w 0x5d43b680c700be 0x2f7c09d41e185ce 0xdd427284711db6 0x192c32289ff01ee) (w 0x2ab46ab894b1032 0x131c50081a91dba 0x1bcc1768a071312 0x78450289d5068e))) (q (q (w 0x1db4063817505ce 0xd1c76e41e18dd2 0xdd60f0897285cf 0xdee222837d12f5) (w 0x2fdc1dccedb1579 0x156c54880f70662 0x364c40c8961127e 0x1bcc1b981651dba)) (q (w 0x1db44ba81a9068e 0x13941bd84710dd2 0x31c0ba81e106ea 0x2bac23a8d2283c3) (w 0x26444a980bb1b56 0xc742768375858a 0x1f94691437b863e 0x254c05d8dab01ee)))) (q (q (q (w 0x1ef6162830d1322 0xdee18f831d06f6 0x11c4272837d0de1 0xb7c10f47e5888a) (w 0x3bec3dc8bd10236 0x1db45678819103a 0x371216fc6f3068e 0xe54797482f9b4e)) (q (w 0x1ed43dd8a910fb6 0x156c47e80fd0236 0x1db438a89a70f36 0xa8437983470e1a) (w 0x184426e82df0552 0x8d4138439580be 0x2f546d3882f05b2 0xa6c1ca85131646))) (q (q (w 0x17c30884dd05be 0x23644a38941129a 0x39844a58c6b12aa 0xed427286fb08e2) (w 0x3dc1dc4271888a 0x139416287e504e2 0x31c0ba837b08e2 0x4ec18f831d061a)) (q (w 0x2442138c1e10626 0x13b40848e830312 0x11d40988edb11de 0x24fc05683570006) (w 0xb7e18f831d061a 0xc740568edb06ad 0xb7c2728471063e 0x784189813b04e2))))) (q (q (q (q (w 0xdf452941e1818e 0x6a43b6881084e3 0x30f407b8c3285bf 0xc7c09d899512ae) (w 0x294c16f8313063a 0xefc1388a4709ba 0x17c71184450de6 0x280c48481750e9e)) (q (w 0x31c51e847109ca 0x2f4a0f0c1e112ee 0x78452142718546 0x1c6478b8b6885bf) (w 0x297a1bdcae71522 0x38141e5439583c6 0x17c3dc880d1b72 0x1aec17443b989ba))) (q (q (w 0x81443d8a910b96 0x2f1c01a86270f6a 0x16b407e87550236 0x112406588fd1666) (w 0x1c542c4858f0ab6 0x6a4308805f068e 0x81615482a109ba 0xa3c1d7866b04ed)) (q (w 0x2c8c5ea8da705b2 0xc344cd82050a26 0x2b3c1b9829b0546 0xee440e8871119a) (w 0xe5452681a914be 0x289448a8a550c22 0x11c4504891313e2 0x1d3c75884e509a2)))) (q (q (q (w 0x78422283b5068e 0x25f40ba80c705be 0x19ac35840c783c2 0x3d607a816283c3) (w 0x270a102c81906e5 0xb7e05d828f998a 0x2a5474d80011459 0xebe063874f0fda)) (q (w 0x38c0d086bb19b5 0x13740d4805f1dba 0x222a2c4c2a30de6 0x3bc416d81e903de) (w 0x263c2c48951064e 0x1ee46dc80dd1386 0x207441080fd1522 0x1db45568d8b1032))) (q (q (w 0x6a416289d9141a 0x162602f8a2d09ba 0x263c4a88d27051d 0x187c2c4831d063e) (w 0x27f451789710fda 0x2b6a147c3470e86 0x7cc33f8a330c3e 0x19d43aa8b91146a)) (q (w 0x28b437d86f30576 0xdcc40c8a9115ce 0x1d0c51789710352 0xa3c09d83410626) (w 0x1c343b680c702ea 0x156c6b0428f875e 0x2fcc0cd8204875f 0x11c437d86f10b13)))))) (q (q (q (q (q (w 0x1db452c83471482 0x1b9a38ac97b09da 0x179425384af0dae 0x129e16281ed1386) (w 0x7cc2388da305c9 0x17f42ff804f077a 0x300c3aa855b0cfe 0xdc440c8a9115ce)) (q (w 0x26641a386f30546 0x16dc253870d0eda 0x25ec27686f90c2e 0x183c66f404f8e2a) (w 0x13d44ff89dd1082 0x27415f8b67083a 0x2a840fc8b910d02 0x3be440e8bd11036))) (q (q (w 0x206457387591522 0xd1c3b682a314d2 0x300c3aa8c51013b 0xd1c534881915ce) (w 0x2644386876d0546 0x1b5455a8973057f 0x187c54a8087110a 0x13e276874f009e)) (q (w 0xdd42388a950de1 0x13c18e831f09da 0x13e14780c702ea 0x7e405183af1481) (w 0x2ad415f40a3877e 0x187c54a88850daa 0xafe3a78be709da 0xafc52c876d0145)))) (q (q (q (w 0x1bcc0aa40a38626 0x256c0f68ba882ab 0x20647768c891332 0x185c2db84c702aa) (w 0x1c343b680a30df2 0x25ca051c34109da 0x4ec051897b152a 0xa3c0638175009e)) (q (w 0x28e37d8aec809f 0x27fc31383490195 0x277439d858f147e 0x1d54601831f0a4e) (w 0x1d3c749876d15ce 0x122c51d40cb8e1a 0x206c5738aa10eaa 0x66c18f83731032))) (q (q (w 0x39ca15fc70d0eda 0xdd631986e70e5e 0x127c065809d0495 0x2a4454c8aa110e6) (w 0x364c40c881b1042 0x183c47f81a9155a 0x1ef204ec9ff147e 0x187c04e831d063e)) (q (w 0x3a6c26a809d9482 0x139451d83470e9e 0x128c16583748197 0xa5c69a85e30bca) (w 0x1be430b85b70bfa 0xb2c06589728597 0x28fa065c4e5077a 0x2ab440c8a91112a))))) (q (q (q (q (w 0xb2e18983411476 0x208c5568ec305b5 0xafc3aa84ad11a6 0x34d433f85e503a2) (w 0x16dc2fe8603052e 0x25cc16586f90c2e 0x4ec1a083131d36 0x1d3c27283bd0196)) (q (w 0x1c343b680c702ea 0x27fa065c04f051e 0x3a6c04e41d18cde 0xd1c4b98a3b0e9e) (w 0x179204ecacd03a2 0x1cbc73984b505b2 0x16dc16286e70e5a 0x1bec4d083bf0c2e))) (q (q (w 0x2763a7809d08e2 0xafe4b98acd0595 0x264c0aa88191955 0x2062165c34112ea) (w 0xefa1bacaad02aa 0x4ec15f89a1159a 0x5d43a780cb013a 0x13e027828f018e)) (q (w 0x27607c80f11149 0x31c5218a9514bd 0x13c52140cb809e 0x1cbc1ef8e94851f) (w 0x297c16286e70e5a 0x26841df86170b6e 0x3ac40008a3708e2 0x266a15fc6fb0e9e)))) (q (q (q (w 0x20646f58a5f1a26 0x11c44d0837b077e 0x3ac40008a3709ca 0xa3c15f813b0682) (w 0x2454063874f12fa 0x13c0658a4d0ede 0x1e2c4258452809f 0x32e1938abc818f)) (q (w 0x642138c1df04e1 0x1db46ab83730c96 0xc4c1a086e90e1a 0x11b454041918576) (w 0x1cb447c428f8a32 0x193c3248846857f 0x32a20ec73b075f 0x60c28840cb858a))) (q (q (w 0x195c5f0445389a6 0x14f45388d4b0cce 0x122e4ba897b09da 0x8da253c3bf1341) (w 0x1d1c3a485351986 0xca43e98afd1c6e 0x14d473c44af8e4a 0x38dc3a387490cae)) (q (w 0x1c9419484af098f 0x1dbc52544af8fa6 0xa8c6bd89ee89eb 0x2c1c3908c768cdf) (w 0x2baa249c3330926 0x20627680810dba 0x264236ac3331809 0xc4436bca3d0cde))))))) (q (q (q (q (q (q (w 0x1c5602f89530336 0x26f464882d71e55 0x1c5424587210e46 0x14f40408a410daa) (w 0x122e3e9857d09da 0x2c1c2a385351d95 0xc4436b83330daa 0x1c5602f8c6b12a6)) (q (w 0x1d3439186671cf1 0x152c19a8afb1c5a 0x122c52089730e2a 0x12bc09d89ff0fa6) (w 0x122e1a3804f02ea 0x12be1948ee31481 0x29041f384ed0bb1 0x5042c743e78e9e))) (q (q (w 0xbd451d8953088e 0x47433f82bb0d4e 0x2b9c3dc88730eaa 0x206440e88211016) (w 0x1d3c74d871906e6 0x27e4634414198d6 0x16c02a8a9113ba 0x2ab40a0881900be)) (q (w 0xc3419a8a3b0ede 0x290430f86611dc6 0x1ada0a0c3e703a2 0x74636e87210e46) (w 0x12bc09d814112e5 0xd1c02781750916 0xf9e3a189fc8283 0x14f425882d71609)))) (q (q (q (w 0x122e238867d1a9a 0x13c2748743146a 0x2b8c1df44af8282 0x1c9416d89a11d7e) (w 0x11c473082c50652 0x3b6a2ecc4e50df6 0x32bc73085d9039a 0xb143f684e508e2)) (q (w 0x73639286fb0e9e 0x207407e8b810771 0x13741888cb11b16 0x1bec02f8a4b12b6) (w 0x2d3c635847109ea 0x1bcc1bd43b989ca 0x252c658837b9032 0x2d3c73083b91402))) (q (q (w 0x1bec3f684e508e2 0x73409d84f51c7e 0x5041a3804f095e 0xa8c5e541cd82ea) (w 0x28cc4c7805f0276 0x424989fd03e2 0x5d43a780870916 0x18240e684e916c2)) (q (w 0xee602781411a66 0x285c0d4831b0cdd 0x28c4517832f131e 0x1d24583874300be) (w 0x1c9419487470cae 0xccc138898e865f 0xc3c3374271861a 0x38c6f78c688917))))) (q (q (q (q (w 0x208454887b910e6 0x25446588819103a 0x141439088b30a9a 0x263c36a8b070a26) (w 0x6a426e82710916 0x28344ec8a2f0c22 0xf9c02f87431462 0x1dbc3a18a2e84e3)) (q (w 0xf9c197813b04e2 0x7341a3804f02ea 0x2d8425342718772 0x5043a7827109ca) (w 0x17720e6c3b9039a 0x13944bd8b61077e 0x50437d874312e2 0x8a451a41cd839a))) (q (q (w 0x1dbc3d04229952a 0x4517898f1466 0xb5409d8c5b17ce 0x198477183290666) (w 0x13c3a782290fda 0x5d40e68141068e 0xb5c0e887488453 0x746272867d0a7a)) (q (w 0x32bc4d085b7077d 0x9c60e884710df6 0x2cd416581fb06e9 0x26841df86170b6e) (w 0x13d4138813b0e32 0xd1c3a78b4f03a2 0x8a4272888502ea 0x50437d81cd009e)))) (q (q (q (w 0x4ec1bd8bc48453 0x1d3c5a78271127e 0x11c446f834702ea 0x139444281d109ea) (w 0x13c114874312e2 0x13e0a086fb039a 0x122a0a0c6390611 0x5ac3f641cd80be)) (q (w 0xc944a041d1809e 0x5945294229864e 0x2664027816b14be 0x5d4027816b0336) (w 0x5ac193895b064a 0xbb44bd4271809e 0x13c0b58a5f14a6 0xb2e138813b0682))) (q (q (w 0xbb649f833112c1 0x173c0ed822f19a1 0x137c071422f873a 0x390c1a485ab045e) (w 0xd0402783c314b2 0x294c48789ed0e32 0x2064573880b0336 0x20743dc881b10f6)) (q (w 0x8be4bd81751912 0x187416b8b4702a9 0x8bc38c84f10df2 0x210442e87f1104e) (w 0x144c41288470eea 0x1cdc60a8d9d0c96 0x206440d8aa11b52 0x33c45298c890dd2)))))) (q (q (q (q (q (w 0xb2c52f89ed1442 0x9c409d83410e32 0x9e423f857d061a 0x8be0ba804f02d6) (w 0x188427882d71a89 0x744027822f05aa 0x256c1f28998845f 0x5ac09d8a5912f6)) (q (w 0x5d404083290666 0x744027822f17ae 0x8be16a8b1c8103 0x9c600086b31475) (w 0x263c76e833112a1 0x28bc4b88813068e 0x1c3459087431462 0x28dc758800084f3))) (q (q (w 0x2043a782790597 0xb9c4a0427982ea 0xc9438686e91026 0x15740c842e7864e) (w 0x364c76e8a1113ba 0x1ba4173813b068e 0x25cc51d81a9147a 0x3c520c8c30d02ea)) (q (w 0x2924374834717e6 0xb9e3868975148e 0x1ce41a38d6f1189 0xcbe386830d0dd2) (w 0x2ab41a4cbf31031 0x1d3c1978e2314a2 0x3b74176432f861a 0x25dc374834702ca)))) (q (q (q (w 0x144c17381a9065e 0x11c416b83bb07a2 0x13bc18686fb1342 0x5d4027808104f2) (w 0x2f9c0c841658e9e 0x2f5c3a7808102ca 0x5963b68279009e 0x5940c8ca2b1485)) (q (w 0x596027827909de 0xc340ba82711459 0x13c0b28c450102 0x29041178d9684e3) (w 0x8be027827102ca 0x9e623882d70969 0x9c427783a3045e 0xb2a117c04f02ca))) (q (q (w 0x9e452142718e9e 0x8bc13884ef0746 0x3ada0b2c04f02ca 0x2f5c51f422f8ab6) (w 0x1dbc4b989910f42 0xccc09d83471476 0x1f4c0b280810652 0x188c5254271809e)) (q (w 0x2040278271027a 0x9e625087ec827b 0x279a165c271009e 0xeec5f387570ab6) (w 0x2b9c16584711342 0x1dbc55688191522 0x4ec1a08719027a 0xc340ba874f0652))))) (q (q (q (q (w 0x13ac37d81650102 0x18a040c04f04e2 0x12c05e844301f2 0x18841d183e307ba) (w 0x13c0b58a40827b 0x2a6466a8c4c82cb 0x355c40c86810c96 0x6a46c98aad19da)) (q (w 0x23fc51d8a3f0a2e 0xf0c0ba8a1113ba 0xd1c374876d009e 0x25cc51e874f1d36) (w 0x1ef409d42719486 0xb2e189831d063e 0x290c165813d04e1 0x13bc0b280810782))) (q (q (w 0x1f4c5eb804f0fa6 0xb46a2413d809e 0xf7405e8063005e 0x812017c3a307c6) (w 0xd1c2c440bd97e6 0x25ec2388a590de2 0x74427584d10df6 0x5d4027816b027a)) (q (w 0x59430e8d3282cb 0x5ac1d6804f027a 0xaa40594165809e 0x4743bd8bbf0042) (w 0x366c292857f0b02 0x1aec15e8b670c0a 0x1a0443f8b9101fe 0x19cc3aa8a330d0e)))) (q (q (q (w 0x2a445738aa10f72 0x207440f855b0abe 0xdcc6c988191036 0x28bc0d483470de6) (w 0x25c450688fb13b2 0x59438684d10e86 0x5d4027813d09d6 0x11841c580468043)) (q (w 0x21e40db80b90b9e 0x3bc45f98f1d020a 0x222c00684790262 0x75c0f5860d0b56) (w 0x2f3c5ef8a311642 0xd1c05d8cc5146a 0x25c44c789511466 0x1bec0408be70002))) (q (q (w 0x4f4275816509a2 0xc7c18e874f009e 0x84189813b058a 0x7463a18950820b) (w 0x60c0c588e51d05 0xeec59484c918da 0x26c0c4830284e3 0x11e430183db020e)) (q (w 0x74413886e10dba 0xb14082861d0776 0x84189831f0276 0x13ac0b286fb0102) (w 0x863a7804f027a 0x3b7440c8bf31491 0x31ac374834706e6 0xd242b3410582ea))))))))) (q (q (q (q (q (q (q (q (w 0x4145238e2314a2 0xd1c05e41058e9e 0x5d4635810512b2 0x13345b38a7e817b) (w 0x206c2ad8a911542 0xd1c1b98d931032 0x2c8c28982e70352 0x11c426886fb01ee)) (q (w 0x844d083bb17ce 0x4f4275816502ea 0x3b72082c74f009e 0x25dc49f83470dd2) (w 0x1bec08280bd12ea 0x26841dd847109a2 0x1d3c27581650042 0x133205ec04f027a))) (q (q (w 0x31342ad888d0442 0x25641a381059112 0x2fcc703417592ae 0x21a20e8c60d0b56) (w 0x8864cb80bb0506 0x217a0e8c6e903a1 0x7444ca80bb0506 0x14dc1c583470442)) (q (w 0x32c59184b503ae 0x5d407b8e3d1c76 0xed423884eb0df6 0x13c3a789a10776) (w 0xc3ec8b2282eb 0xd5c05689611c7a 0xc7c09d8175127e 0x311405e8313063a)))) (q (q (q (w 0x4f427584d10042 0xe54010c165009e 0x296c0828a54817b 0x26841da83bb188a) (w 0xd1c0008a3708e2 0x1bec3a780bd1d62 0x13c09e84eb09a2 0x39c2000c02112fa)) (q (w 0x866d384b10742 0x35e436e87210e46 0x5ac3f684f10a7a 0x2f60008081009e) (w 0x4f602782790fa5 0x13c6cb86d3098d 0x609e80010102 0xbe2778621005d))) (q (q (w 0x264a000c0011481 0x41452c40818872 0x11c437d834714a6 0x26841dd83b509ea) (w 0x13bc00084a10e9e 0x311405e813d009e 0x3afa05ec04f0002 0x2f44bd41058b76)) (q (w 0x602780010942 0x13e4d6832712a5 0x2f600680051139 0x258209ec51919f9) (w 0x237c49f89630712 0x5160a2899682cb 0x2d720bac7950bc5 0x250a0e8c981063a))))) (q (q (q (q (w 0x1ecc04c8313196e 0x8860e8830d1a4e 0x1403e81eb1d99 0x37b403f828284e3) (w 0xa0e07784f684f3 0x3bc6f68287066d 0x380a143c2c5001a 0x30fc2e442cb8e5a)) (q (w 0xb9e09e83810b9e 0x46a0a0c72d0281 0x8ac5b742ed8422 0xe042e7422b8582) (w 0x1bac38881c28583 0xcbe3958b548387 0xd064ce89931322 0x28f452b832f148d))) (q (q (w 0xd1e1628341179e 0x3acc1a4c00306ad 0xd5e114893f12fe 0x1dfa1bac2e10af5) (w 0x2ffc674870f0832 0x29ec37587390e76 0x2f721bdcaa10386 0x16c11482c506ea)) (q (w 0x33cc40e8bd10552 0x419d80dd06ae 0xee63258346875b 0x7d40fc85d314e5) (w 0xee417581830136 0x1c2c38783050606 0x1ce45b3873b0d7a 0x136426d810f091a)))) (q (q (q (w 0x2a4455081c3075a 0xd5c67988191036 0x1bac19d8001010a 0x37c06e8229058a) (w 0xcbc4ee408581ce 0x2c3c67c8cf5021f 0x4197c3471b52 0x14840e180dd0676)) (q (w 0x1cac5aa88fe875b 0xeb41e8c9171206 0xeb6290833b0002 0x9c40208379161d) (w 0x4bc098823519ee 0xc14181879919ce 0x1cec385870f0c86 0xb1437583ad0e72))) (q (q (w 0x70c042833b0452 0x21bc2c783b88083 0x1cec20c841317fe 0x37411480410a52) (w 0x27a2020c0010676 0x33dc27f89dd1a4a 0x33e43458b0f19ea 0x23c450870b0e1e)) (q (w 0x261c08789f486f3 0xb02087c2bd1a8e 0xb8c08d8211042e 0xe041bc810f1582) (w 0x14642488489068e 0x374375833b0a42 0x1e6c54c80e701be 0x19146df4381994e)))))) (q (q (q (q (q (w 0x76c0e382310e1e 0x37417783470b5e 0x85c0048b0e875b 0x158c08d81db0fa2) (w 0x1afc36082e3068e 0x1bac19d83ad0d7a 0x1fbc3cf886701ba 0x351c06f88e7011e)) (q (w 0x329c3cd89db01ce 0xf1468540098f1a 0x1c44236871d114e 0x17c08d82e30aca) (w 0x242c786b908a2 0x33a44738d4713b6 0x39c06f86eb0702 0x219c3cd88730fd6))) (q (q (w 0x329c3c5884b0f3e 0xbb435540098f1a 0x46e3c68ca705c6 0x46c1d685650821) (w 0x14a44738d4713b6 0x49c00483eb07da 0x1e6c43387c50fde 0xddc653879f011e)) (q (w 0x1e3442a874110e6 0x231445f88c31046 0x8a417780411172 0xcec1ab80e701be) (w 0x27fa004c0850002 0x33d45aa818502d6 0xee43cc8ce719f2 0x1ce439d870b0e1e)))) (q (q (q (w 0x10611486eb0386 0x2c3c0ed86450ba1 0x46e3cd86eb13b6 0x27744f684a113a9) (w 0x1af43e8811a830b 0xeb42d78563024e 0x219c3e287ef021e 0x1e7c047879b13b6)) (q (w 0x239c114834705de 0x3741ab80e701be 0xeb40ed86aa8237 0x276c08d87ef021e) (w 0x239c1e8808f0f36 0x230c3a08347030a 0x123c02088c5117e 0x136426d848d090a))) (q (q (w 0x8a417780850012 0x3741ab80e701be 0x29ca004c0010676 0x1060e18b670f4e) (w 0x33ca004c3450011 0x1cea042ccb5172e 0x70c19785290772 0x32e432282308237)) (q (w 0xbb61088217087e 0xb74595834706ee 0x4743428c9705c2 0x1e3442a8741022e) (w 0x22e446288bf1046 0x1bac19d80010236 0x21404787ef05de 0x15941f68450865f))))) (q (q (q (q (w 0x21bc5d587670b1e 0x429089b10f6e 0x22342f94381810a 0x18ac62d81c71a2a) (w 0x1cdc0f686430c4e 0x36a438785b51bc6 0x1e243d441c78376 0x14a439c86c50d6a)) (q (w 0x2cac0e38231161e 0x2eac1088185076e 0x1fbc375811d0d0a 0x70c3c18831011e) (w 0x17cc1a985ec875b 0x378c0f68c5b1a2a 0x190c314862701c2 0xd4e6d4870f0e6e))) (q (q (w 0xf1658785291881 0x2a6453d8c9706a6 0xd041d687b50f6e 0x1bac17182e105ba) (w 0x20c419d835705de 0xeb614d81c30f06 0x34540fc86f506a5 0x3846f181ed18b6)) (q (w 0x36a438787370c86 0x29ec64b8341078a 0x45c3da87b71532 0xd5c375829b075a) (w 0x70c3c188310676 0x316c2f78d1486a7 0x1cdc0eb82150c86 0x1c3c0e385b51bc6)))) (q (q (q (w 0xedc1e281bb1b52 0xb8c17082dd1656 0x4743428bab0682 0x29ec3dc8c97022e) (w 0x206440d881d1532 0x1bac0e1835306ee 0xe0419787831062 0x1e7c433878b1096)) (q (w 0x419d8357010a 0x29820e3c2290012 0x34541818d130e56 0xb143d285ef0446) (w 0x105c58742158376 0x1b1436585b5051e 0x6ec1768de3042a 0x85c59583b70682))) (q (q (w 0xb8c17082dd0422 0x4743428bab192e 0x21543a08377022e 0x22fc54c88230f1a) (w 0xcbc0e388b9118a 0x1fbc42588310702 0x23c3c5878310ce 0x8a417786eb0f3e)) (q (w 0x419d8357010a 0x26c41e841c78012 0xcec0e38ca70f6e 0x4520e3c0090002) (w 0x20743dc8bd106ea 0x856679805b0552 0x16b43eb84830ba1 0x1bac58783790c8a))))))) (q (q (q (q (q (q (w 0x1464368432f8e82 0x27cc24e43538e22 0xcbc294864b072e 0x367c093821306a6) (w 0xb8c17082dd01fe 0x158c3e286eb0226 0x426c879f10ce 0x2982089c74110aa)) (q (w 0x253c3958a4f010e 0xbb43bb80cf023e 0x154105860505d6 0x1d041bb8113022a) (w 0x2a4454c88230f1a 0x22e446288bf1186 0x6141a083470236 0x1e6c26d82ef0dd6))) (q (q (w 0xd5c10a808f0fde 0xf4416282290012 0x419d81c709b2 0x49e5aa89dc8237) (w 0xb8410f86090e11 0x20743dc8bd1022a 0xd5c679805b0552 0x470784d50676)) (q (w 0x14a4325873a8427 0x8560e18da9161e 0x45410882170b95 0x1bac08986450b5a) (w 0x292a176c7410f1a 0x21c67540a98152 0x190c4a780e10e56 0x1afc06785cb023e)))) (q (q (q (w 0x181421f82eb0eee 0x154108820b042e 0x44c17681150462 0x1fbc3cd82ef0dd6) (w 0xcec1a080a9011e 0x2a4414d84d90002 0x1563a0878d1532 0x23e11482f7148d)) (q (w 0x230c411805506ed 0x85445c88c5117e 0xd040548ea7011e 0x136c26a8357030a) (w 0x419d84d907a2 0x240e3811b0426 0x26c443786b88013 0xd0c1a2800880ab))) (q (q (w 0x6b43638d028013 0x6c20f807681c3 0x1f3c08e81490156 0x1cec35a885b0f1a) (w 0x11429680e50412 0x106c03b411381c2 0x52424b80ab0036 0x1e343e78855023a)) (q (w 0x39408988c5117e 0x6e07080450a5a 0x29ec55086b50411 0x39400d83771036) (w 0xe6c020401b8a5a 0x45424e82e10b8e 0x88c06787b910aa 0xd1c08f87c90f9a))))) (q (q (q (q (w 0x253c0a483b90606 0xd0405580a5064a 0xb1437581850556 0x1cec19d83d101ca) (w 0x136c26c80010a5a 0x1b1438583450036 0x24104870f0d8e 0x3ec00180328083)) (q (w 0x190c192894f01a6 0x82439d80410e16 0x14b409f833b08fe 0xe00489610536) (w 0x253c019c72b12fd 0x23143e78147023e 0xcec00089610006 0xe004852d01ca))) (q (q (w 0x106420f8b090939 0x854363870f0ca2 0x1bac0e182090e76 0x3aac24e40418a5a) (w 0x21540a381490252 0x10446288bf0f9e 0xaa40c2879f0f8a 0x14b407286eb0006)) (q (w 0x6c26c83d109b6 0x419d82ef0012 0x2d544c84003868a 0x253c4ce80419326) (w 0x51c104811f0e16 0x1de29687cb1542 0xdda00fc01f00c1 0x136403b881b0006)))) (q (q (q (w 0x39419d80010036 0x26c403b40038012 0xdda00dc0e50002 0x6c40d800304fa) (w 0x2552001c33b0012 0xc9c027895f16aa 0x49c4fa400985de 0x237414f401b93c2)) (q (w 0x1a3203bc2a312ce 0x16d43eb86310dea 0x39c24489db021e 0x2ae7078760814b) (w 0x2cac0dd8bf112fe 0x4740218259003a 0x3ee1118245022e 0x16d408a82e30fad))) (q (q (w 0xcec0878777157e 0x2d544bf410f8f36 0x383c373850d12ea 0x7412c41138b52) (w 0x1f5c16e81150086 0x44c318868d0dea 0x3ec26d8481021e 0xebc111870f014a)) (q (w 0x6c1828303108e 0x1bac19d847f0012 0x14a428c8521058a 0x763c188a30f36) (w 0x74182811f019d 0xb1419d83d10012 0x1fec00ec5210066 0x231445f88c10f1a)))))) (q (q (q (q (q (w 0x146429480771172 0x9f415386eb0002 0x10e1a280030546 0x39c03a8cdd04b1) (w 0x1fec3c680fb01ba 0x2fc405540758446 0x9143bb81bb014b 0xc0c1e8879b0036)) (q (w 0x24182811f019e 0x22e4162833b0066 0x43e073873481f7 0x2154462807501f6) (w 0xc0c00d83d1117e 0xb1419d80330012 0x19fc055407592fe 0x211c38781130c62))) (q (q (w 0xebc11188c108fe 0x158c461811f06a6 0x25fc19d801b10d6 0x3ec4bf41138f06) (w 0xe64038842081f7 0x136c22a811301f6 0x158c1a983af00ea 0xc0c435884f023e)) (q (w 0x2400d8783060a 0xb1419d803307a2 0x1bfc4b940719186 0x107203ac97f0ed2) (w 0x1c400d87830386 0x1d207dc33b07a2 0x32344ed81bb17e2 0x1e6c2ad886b0aca)))) (q (q (q (w 0x329c67486b90f06 0x230c3c6885510e6 0x1bac19d88c5117e 0x1cea03ac4d9048a) (w 0x1bac0e180770c9e 0xcec03a830280ef 0xcc038819f058a 0x41a2804300ee)) (q (w 0xc151827d054e 0xcc05283028087 0x254a038c2c5033e 0x4bc0bd89550d36) (w 0x144c00e80a1013e 0x8ec00783050f72 0xc0c122897f00e2 0xb1419d819f0066))) (q (q (w 0x12740148252803b 0x1b1c53980e700d6 0x350439c80fb0c9e 0x33c03881bb003a) (w 0xc14181811f0446 0xcc1e8897f0036 0x206412282c50676 0x29ec3fa881f103a)) (q (w 0x206c5508a9d0386 0xc375804306ee 0xd141a18001033e 0x1ae41bd89b2803b) (w 0xd1400e84d90a42 0x70c41088730002 0x10c1bb881b1542 0xdec0bb89b2803b))))) (q (q (q (q (w 0xa626c85210d72 0x2145ee80dd06e9 0x16c1bb881d17a2 0x8640ec878080eb) (w 0x45405982e100d6 0x1d426d848d089e 0x2c3c067884d00b6 0x6c08f8847104a)) (q (w 0xcec0008009060a 0x1ee440f8819058a 0xd0c1bb881d17a2 0x2a5452b405b868a) (w 0x293c530864d00d7 0x1c2c3958737148a 0x70c294805a810b 0xcec1e8801d153a))) (q (q (w 0xddc40d8aa1010a 0x437580030086 0x184c0fc85f280b7 0x1d434584db076e) (w 0x20b4447889919be 0x1b144128841161e 0x1ce4327864d0d7a 0xd14067805b1a82)) (q (w 0x2f4440c8a990686 0x7454e81c3103a 0xc1408f801b07a2 0x206c55080850012) (w 0x1bac001804306ee 0xa4162833b0002 0x70c41088730002 0x10c1bb881b1542)))) (q (q (q (w 0x14a43278d40803b 0x10fc59540298dd6 0xe7c030811505c2 0x4a442c849d09b6) (w 0x20ac3e08d470f22 0x1cc3c1879b0f16 0x91c128824d00de 0x21540a3814902de)) (q (w 0x231445f878d0f9e 0x14b407286eb1172 0x7c24e404384fa 0x136c3dc8855022a) (w 0x5243c980e10f9a 0x1b1c12883af02e6 0x70c104873b00ee 0xf44019801b0086))) (q (q (w 0xbbc375833b0002 0xa9c00e852d01ca 0x20f200fc0030546 0x1ad400d849d09b6) (w 0x824037870b0d8e 0x29ec55081490386 0x206c32686490f96 0x7c1bb80291a82)) (q (w 0xc375833b0002 0x7e00e852d01ca 0x1dc2b283f50085 0x9f4151878310d6) (w 0x5dc0228377054e 0x26c402a80e11036 0xbbc000801f09b2 0x7429680e50006)))))))) (q (q (q (w 0x95c01182548007 0x231406787fb0ef6 0x81c39d401d9172 0x1bac00e81c3153a) (w 0x70c1a988c2803b 0x6ec00e801f875e 0xc0c038811f0446 0xcc4b3897f060a)) (q (w 0xf4412282c5033e 0x1e0c3cf88670ac6 0xf440d5802b07a2 0x66c0d481a50326) (w 0xc1b383430002 0x23045c540238676 0x9543f987f90f4e 0x7415e81d903ea))) (q (w 0x47c111801f0dd6 0x2400d83050606 0x2982004c3d1058a 0x155c27485431a22) (w 0x1cbc527895f148a 0x158c004872b0e5a 0x1df43c1879b10ce 0x4c3d10f3e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1040449),(1,31073300859412378315937478990073430041),(4,640375668718357414813499745515625953636338516387495059673091907198992),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,131952268165252),(16,70730277996751719241498825),(17,254552480640306203164159827886682411434009),(19,71636418715908711663075461),(23,125908377215174),(25,138001259675688),(26,1029992711341084874621776502806),(30,887299847174111366),(31,103907741499416),(32,9408965481963862097964),(35,8892299031810588311688),(36,13135149190224515080265),(39,117660428222492),(41,1067479570826682530),(42,21270183473947890939627882980831338516),(43,97021019953573890250776605),(44,4888627755098493260315520018972829),(46,1427417854162196049566013710300546121934905350),(49,9664798852),(50,13422895236),(51,584376917404924074385321590917),(52,129757943210147),(53,9372031480664136073316),(64,42041906523748002608766872830960189481),(67,139654151807095),(71,8412557525723898019868),(75,1139539363417579677),(76,1134996176539451420),(77,1400999),(78,1008923425392205920),(79,95668115996806),(81,972895731307823254),(84,1080966726516736028),(85,1148555359906414718),(86,842255046887669788),(88,67706745687849316379262999),(93,102815948365981),(94,10872741912),(97,72846562344937563964932296),(99,237708971168674583382570696710),(101,117110539059357),(103,1860033377093230611),(107,591806370107132173578044407959),(113,84628054184646193965113349),(117,11806713414681264373820),(118,207993875130472236912331505668),(122,66498779238544706290942085),(129,193132549882357634578994298886),(130,619044377030227657128129241222),(131,10604437650),(132,14362591383),(134,4543804501661673148192130451275923),(135,102762089264516544027893765),(136,72846230195440250728587421),(149,107598678076772488548032553),(155,986391685037916307),(157,1523770),(158,102763306875729497698246724),(160,8744815140217403359386),(161,76472712330718781350584469),(162,72846340956985424230055964),(169,11843278096073809510408),(170,68626385329632782282587374795018977339),(178,72846340952387812466163740),(179,6491148538203333280464840870477855),(180,9372031483413855486157),(181,16175079625),(186,71335183677961896250147016),(188,102762974726248130400165907),(192,1144036915530088609),(193,1269911),(200,16913203324),(202,10330613578821796044808),(203,15503990985),(204,84628054184644544429195281),(208,1062181872851422762905601449992),(211,68915671471426349287440412),(215,1013405584475791494),(216,2810220605802454502181747960533619841323745414),(218,15033704604),(220,1040449724912812182),(222,10920940892388331905032),(224,10367484548974702526484),(225,14020102025497146990652),(226,1085498367919587377),(230,2048704128861886609078791503609881),(232,1135009372222005309),(240,8892375593004521881773),(241,138554640179324),(243,1071983720075550921),(248,9335137994166656204987),(251,1040457423105196232),(253,837764099160416317),(254,139104395681965),(256,11678310562),(257,15436488871),(258,15200693613227263098912),(262,15503909065),(263,114852675792889671651598413),(269,15975348768584749072420),(272,623994626140784116731778408476),(275,16576921702),(276,103916398542876),(277,94905362591999278646140963),(279,106393700369310134737502240),(283,41543243233435992865833255967204409500),(292,84628054382822719511273494),(293,72846340952473583969730588),(295,484581366410980898208861948566294149603373),(305,1139548160517742797),(308,596759038582118529417809731725),(312,72846488341756046990352517),(316,66498963701488990584733843),(317,596757225082600549492833452076),(319,2474746160557424394478517586640937),(321,7010609527554449784979),(322,8302030231502895423635),(323,557139515535317968272617586835),(327,316950433490335737471323045908),(331,9076843046387410583717),(345,16107577516),(347,1135039063399366828),(351,9076856556085707235506),(352,3969690553638714926067063953873865666218475524),(353,1032478869355459468289701797907),(357,8670816494189718904986),(367,1031427130616160340),(370,170428463366166),(371,17879270029863546260076370463505778473528311694397320049246212),(376,15503917257),(381,3468020438328877186364361305179743901546889224),(384,855787295844155546),(387,1148550411701772486),(401,89464347903039054343880729),(406,102762974757775526815367188),(411,68008977214817165452148883),(412,74356907868128918665093266),(415,106390194929469984315006999),(416,7010605015706404388908),(420,842253397620228124),(421,628940037776913478527738871934),(422,1139541013557887076),(423,1396180759630569497),(427,7010604990412133564444),(445,8458757671324491769832583796998204),(446,16175079623),(447,117109599527069),(449,887298196832829572),(450,109412279795844),(451,950348591616016516),(452,72846340952458739624157318),(458,16913277052),(462,11953868503918762827780),(467,8707894637617501847686),(472,1026937276696404100),(473,309517654397525855717827125280),(478,14362935495),(479,15436677319),(480,15436792007),(484,287233524986002384269429022761),(495,1085497817693896828),(503,102815948243077),(507,102815948316805),(508,37480722275692617059024940),(509,1148541614534877382),(510,923326993851793540),(513,9076798001593970114583),(514,986377388634980484),(515,1058434982672908420),(517,128657491853447),(519,1085497816955330684),(523,102762974708232082422341652),(531,1148547113099509926),(537,140203505017022),(538,72846082657519208192385181),(539,631424986680964995730030403799),(540,626473221542612511907197067305),(544,140204713033918),(545,69218973125754596944412806),(546,1026938926836285638),(549,140203706245335),(550,1031441426414936227),(553,619044376771941718199822336198),(559,2596388616233801565535721243181073),(562,1080987069898653896),(563,1008921229187940496),(564,10920940890739064463368),(574,981902380739747986),(579,990887036314665093),(587,12544200349672429617172),(591,108210298332288151586324521),(592,16174997705),(593,8560320693827207323812),(594,76775681939150651088748752),(608,140204712886460),(613,999917878962077846),(627,8302034750498034753696),(637,114852638899398225428971549),(638,12819161250),(639,1612349146651205673),(646,117661972979867),(653,459406197741830160),(661,89766579425510451889864712),(681,1135030266232471708),(683,1144042962843959422),(684,1135036313747824852),(688,107598235323386772274356229),(690,1576329145188302878),(691,11806479210458210877469),(693,8707655931443618734229),(699,1008928926708973726),(700,1144037465621479582),(707,139104395436056),(710,4612222000113721409565),(715,68010305578557651431817352),(716,1058469072567173276),(728,255045572327589054522597621764),(729,463042169349179571497212215443),(737,1053968771944571042),(742,13134568226422339960868),(749,139105066270805),(750,74357350594493037107806406),(768,1071984270166769830),(790,255046176864330879080394727460),(803,107598678072269438676475945),(808,269902968788186869195566759980),(809,1032473428561996332260836057124),(822,631422266376505429229995458724),(823,2048704128861886613582391130980360),(826,170432825614374),(834,84628054382809525573066757),(836,71946554610135212425623432576966533126),(837,1648386740300103726),(846,1080995317913796782),(847,71946554610135212425623432578375950361),(858,12544339963460102823956),(865,5071142199596459437693659790934162),(870,170430946590758),(874,139104395952301),(875,37887338741398722643963993224741388296),(907,1062977070777000005),(909,1924881752448672614255098183005977527084704378400391954438),(910,38690238323562511285649468),(925,14020102025498287898684),(927,9224480053770520772786),(928,3449189),(936,574473397570472579474946146468),(937,619044377214654560520776073350),(941,2393542236369883359745276735856662),(946,140203706269886),(947,106390084249006641368277017),(953,812119194395164532798566768648),(955,14499438098204019703812),(956,1825580282690812405835944039596036),(962,16980598910),(963,3481897),(966,3547417),(967,1044961020786016419),(971,9298208420038216753177),(973,14462598659850004201478),(974,126034132481866612198375459),(977,2023488),(981,117108861214744),(982,14564368408),(983,139105000104109),(984,1139539913710534820),(985,8892375604548253098132),(988,3449113),(991,84628386370159656615223316),(993,1085495067303870575),(995,1085496718383685796),(999,3547421),(1002,126035018231867610875183154),(1005,3481929),(1006,8154420250116200046739),(1007,3416379),(1011,71334187369105191335133341),(1013,3547433),(1018,3416365),(1019,2535558722512516134796365530431500),(1022,5132068667451183481089886615126172),(1023,2547993),(1025,3449143),(1028,842268248611397716),(1029,3383611),(1030,3449161),(1033,309521885785522502704942096409),(1034,15385138550811373772820),(1035,900808995714924616),(1041,3547457),(1042,14499618272979467206722),(1044,3252549),(1047,8117540287063797284998),(1051,1148553160883462366),(1052,774708206148550700),(1055,33551602663466231138893870),(1056,14610298737421724516418),(1060,1144003375592931454),(1065,2793753),(1066,3449173),(1071,1026909785281298532),(1076,1035916984536039526),(1081,3514721),(1082,117658617004164),(1085,3416421),(1090,135256105328856),(1093,954852191243370580),(1096,89070240825408),(1097,1135039611745788028),(1098,1396172513494917161),(1099,8458014897930527936529354805551140),(1102,89070240825368),(1103,1134996176338190460),(1106,1008895386771816544),(1108,2023623),(1109,3800322045598559969312),(1110,128657491853376),(1111,1139548159779242141),(1112,66498779121444518171295876),(1113,1053962173800874068),(1114,1067470223769706644),(1115,66801232054392092378579076),(1117,76473782548156669234938056),(1118,990909029164671124),(1124,1130522268021661844),(1131,1052278352537139713558777528328),(1133,71782125306129033434434345598039244868),(1137,32644797613771822331174953),(1142,31133566376630258487336996),(1144,527425932905113608858195280020),(1146,1031445275377049801),(1150,67103352950441143751065734),(1171,65893984296366659362726035),(1188,596749063320563530166000779398),(1191,1126004372998037658),(1204,71333523232275341860118673),(1222,792319407653467450360950235161),(1233,9408965512753543569554),(1234,846774598091571333),(1236,140203907670214),(1240,1032479775274921298433713315860),(1249,125906632155284),(1261,118780098020886115820675078),(1263,1139541013557887020),(1265,11806492721257092964381),(1269,589888),(1271,89464237222574612355031048),(1275,8117414157133615825029),(1287,8560320691627378376852),(1289,1026932878649893029),(1293,9298212976966775767068),(1295,1139548159309480109),(1299,1135035763589218428),(1331,84628386424220445135052825),(1335,114852675792886373586272315),(1337,2150158270771006118228631549427716),(1339,12819316881),(1341,3416405),(1342,9224480051571229081778),(1345,9408839397116543647876),(1346,3481957),(1347,89767022219441209998868516),(1348,742796666782169733297973993489),(1349,2629929),(1350,1053968771944571045),(1351,596759340850394841636372840584),(1352,3383607),(1353,89464237222583958203867144),(1354,132506520920279),(1355,255035295425023582961746124832),(1356,3383655),(1357,35062907538965853551042601),(1359,8892344075504718184593),(1360,3416445),(1361,3121473),(1362,309521885637894506920878243865),(1363,14056995480657270898720),(1365,584378427639960483573290868876),(1367,1085493419445690532),(1368,96718677692073663508480025),(1369,1085497268139327537),(1371,871548477895258300936769241117),(1372,14496350232),(1373,842270997860294804),(1378,3121467),(1380,9076798002144061595846),(1381,72846340952459289380028561),(1382,15504023768),(1384,139654083911805),(1385,9224480046622621474994),(1386,102762974726248130400378900),(1388,9076798002144061595798),(1391,1139548160047677613),(1392,124825944802264998271008806),(1394,959364587500781715),(1395,3383679),(1396,9408839395470833500310),(1399,972894631594459205),(1402,13134568225872584286281),(1403,127008090161224),(1404,1139531664620732460),(1407,574473094970082794893887996036),(1409,990912329042010260),(1411,1139548160852983981),(1413,17114661080),(1415,2150158270771006118235229424582662),(1417,1004422574141300882),(1418,105015240040582),(1420,999917878962077719),(1421,1139543212447015100),(1423,38690238436163495743938608),(1424,125358553669749),(1425,120960709206164),(1426,114852675792886372512530491),(1428,8523368657784919367830),(1429,193138595101796555179694358532),(1430,1148557009375518910),(1431,140204713017564),(1432,139104999809221),(1434,1139538264443338925),(1435,846774598091694228),(1436,139099832082580),(1437,1062977070912282820),(1438,619026846056096037842839535750),(1441,1032473428561955796012945842181),(1443,1022438076189417620),(1444,135256105222345),(1446,138001259675772),(1449,139642272211003),(1450,1148555359034204350),(1451,139104126533696),(1452,1148522920890466438),(1453,9298167914030587977789),(1456,16175128792),(1459,14020102025497213894707),(1461,102763306790159455309414420),(1466,1085496718383685828),(1467,316950433269028853980017942569),(1470,9076811514592278274246),(1471,797232802361991302),(1473,2048741269480400219812491260272662),(1475,10920936402532599889928),(1476,10920936417926232481828),(1478,812119194395110487953636663304),(1479,84628386437713650757304337),(1480,1396172513494843433),(1481,96718788228421268288020505),(1482,63145550647122476612680803369643114532),(1485,3514649),(1486,128655344099495),(1487,9261256435132012273865),(1488,1396180759630700585),(1489,71334187369106840803901597),(1490,89464347790447414392070149),(1493,84627943648301887787311124),(1494,135255299915977),(1495,140203102314697),(1496,12544673229832528240660),(1497,102762421346446116274118676),(1498,1004422576154566802),(1499,102762089264516543759417349),(1500,102762421346442267177754644),(1504,2924841),(1507,292180447926948686237725278216),(1508,2596405940442917354560615774158856),(1509,31435871632025957303656456),(1511,1031427680707649684),(1512,3449129),(1514,990910679707459780),(1515,15503892681),(1517,35062833729470457507553316),(1518,2596366326361586435410575623372808),(1519,102815948374164),(1521,114852675792886372848066589),(1526,115457101809206639528230974),(1528,131403183644834),(1532,1080989263283986477),(1535,1032480683002335215376782622780),(1536,9076793500193768792262),(1539,8782540876508037190136792321564680),(1540,1148555360443678879),(1541,9408924972109620912304),(1542,1085498365838729361),(1543,56825896815999337094086801),(1544,8154447273364238590130),(1545,9298226489421435977940),(1546,114852675801898521180471356),(1548,1085497268139065455),(1552,8892375604548789969060),(1553,1085498366912733360),(1554,14564270144),(1556,1148553159742546110),(1558,8744815141316982169778),(1559,9224227824150619988131),(1560,1085464828586475654),(1563,10920940922624901677064),(1564,7221379648655332684584615657373716),(1568,63145226135999178799854289615189409812),(1570,15369691337),(1571,2251540604600547894077766844416004),(1572,70126147164364328548991108),(1573,8523427202930136350852),(1574,1612345298226036777),(1576,2023526),(1578,193138594917351632440735694852),(1581,129757876101284),(1582,102762974748764479068282905),(1585,14563409944),(1586,15436816583),(1588,6287861437478485036451390524882948),(1589,1008892082800304153),(1590,9076770979996205891733),(1591,1080995318115123374),(1593,1008916273667153945),(1596,84930765507130335947202580),(1598,30528955996465789566951449),(1599,8458349182547436151350929610416148),(1602,15101272128),(1603,139104999932061),(1608,128657491853352),(1613,12987084341976047935520),(1614,75566940325728392431321220),(1616,139100904849436),(1618,139100905013276),(1619,1261056276323049479),(1622,89070979162136),(1623,1139545960823275707),(1625,10921215642752396894246),(1629,1148555360443678783),(1630,1139541008322428956),(1631,139104127590618),(1632,131957100593356),(1633,139104127500461),(1634,89070979162196),(1635,8892344075504718553248),(1636,139104127500352),(1637,139105066909760),(1638,1139548160853319900),(1645,51509978354137316664296981290180280324),(1649,1148542164492017842),(1651,425883413369146834369548369936),(1653,1008895386972848156),(1656,131954079268892),(1664,1148555360108077215),(1667,1148553161084854494),(1672,8892344074404938490016),(1673,132506655170733),(1675,107599010100150317097525289),(1677,102763306790157805840179220),(1679,95118762942611),(1680,84627943648315082530856985),(1682,9408965510005369086167),(1684,20771662145633012960815346511126167597),(1685,619035913036677177452637946002),(1687,1085495068914647213),(1688,2352977417163207235203741757112328),(1689,15571099863),(1690,1044962122311188642),(1691,767547912445664095210085416964),(1692,421999318507089066469463930456059356192793),(1693,465517444485211665817465389188),(1695,59489240989777104305813159375188410409),(1696,2596457949340068839245044148207648),(1697,1022435876964696212),(1701,626473226154834541713504747720),(1703,2941239),(1704,72846340934460285912645768),(1705,10805764242),(1706,5111731758258414539489968646234137),(1708,4783844719658173783717840275825563337740255257),(1709,9224227824150619857043),(1710,2190750330402161762012256058769428),(1711,1139540462795399294),(1712,122060220833990),(1713,9076883580983483097254),(1714,11806492721257092972575),(1716,4888526236156368524870305942093964),(1717,2596457946922032773125039213584444),(1718,1139543212245614718),(1720,292180447484226824620203999240),(1722,1085493417432350883),(1723,139104060334268),(1727,135256105296073),(1728,871548477895258300936769216537),(1729,1044961021927170211),(1730,316943782295268407325575421984),(1735,9335178533708785746077),(1736,139102919499964),(1738,292185283630272185699372548104),(1739,135256105197769),(1740,96718788372538105631416337),(1742,114852675792886372445421597),(1744,140203907670232),(1746,108203214755541699262816303),(1747,990910679573217413),(1748,14020102025498220863548),(1751,9408893443614365548702),(1752,41543364920463858403387307941611061410),(1753,84628386370159656816549908),(1754,1135039056150536257),(1755,1008923970248548377),(1756,84628386370172851560062996),(1758,76776124724033519018672156),(1760,9408965512754818957487),(1764,15436013632),(1767,139100973129882),(1769,631425893670513640128393232596),(1771,702614872546091032),(1772,68916741670855888258367620),(1773,15571026046),(1775,1008928926708973759),(1776,77078245480485829444559047),(1779,107598235323386772274618404),(1780,1139541012483776675),(1784,619044377214708616912591798437),(1788,14020592919508079575100),(1789,139104999932091),(1792,8449581680390569533588),(1796,74659729681894429093560452),(1797,1144051755916443772),(1799,2023550),(1806,1148553159808393279),(1807,1135002224927326332),(1810,1062978720246833316),(1811,8080529691580627828893),(1813,13540261456164526620678),(1815,13422993545),(1816,1085498367650930864),(1817,8449599694786998206597),(1818,9335065914577821614165),(1819,139104999809212),(1820,140204712763580),(1823,1080989268317118505),(1824,41543364925418944029009601040052035788),(1825,131956832239721),(1826,126457259827301),(1827,631423777312360461390694465683),(1829,126459138990180),(1830,138553901154423),(1831,77078097884011944036024486),(1832,11806713380046446755872),(1833,11678310565),(1835,126458870554720),(1837,77078245480485829981479129),(1838,1148555360443547711),(1839,1139527816330846334),(1841,54500457450346697638560182733929316360),(1843,8117540287063193190533),(1844,9408924974859943542985),(1845,9224480048271284650147),(1846,1148557008570065101),(1847,8634058123378244501636),(1849,1053968221517553861),(1851,1053965472738410592),(1852,128657491935436),(1854,8855491117553848434820),(1855,9224480046622352752787),(1856,76776124651994072762384510),(1857,67707963312574717930692756),(1858,631425288764845945698136006820),(1859,631423777423040927482622025906),(1863,1148557009711120606),(1864,75566940541931415745913010),(1870,628950013407461923093472321662),(1871,17046626368),(1872,1085498367919587473),(1875,132506520846462),(1876,128657491853336),(1881,9408695264887715373203),(1882,9408924972109150945425),(1884,140204578537635),(1887,75566940483363176556175494),(1888,8449455560355388473408),(1891,76776124651994073097543806),(1898,13134644787066249257001),(1899,14094388903002306756670),(1901,68916741670855888258506900),(1905,139104396026044),(1906,8412616112100734443564),(1907,139650795921569),(1909,107600485893721058859302980),(1910,96718788498638895332040745),(1912,7932942211147155800211),(1913,1040457422232682694),(1914,1026867449184165952),(1920,10921215642206197907497),(1923,1040457422366998728),(1926,1139539363417530432),(1932,7708083210902230074478297239486505),(1934,23021148760014644191595623666231735954231065100420),(1938,9335119983066211524672)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2462740 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11f45f881d30dcd 0x389c6ad87610606 0xd0c004401b8e56 0x66c0c7833b0002) (w 0xd9c0d481a50326 0x3272004c0230006 0x24146758d5b134a 0xb1437f8b5512aa)) (q (w 0x1fc4fb401d985e 0x36bc43a801f8a86 0x28ec7138d5b025e 0x30bc11c801d12a6) (w 0x8a418183050082 0x7c4244023858a 0x8e47138d5b0aae 0x293c4ce895f185e))) (q (q (w 0x8a416283030046 0x34c07988488047 0x150c03f834b02be 0x26744af85570176) (w 0x1cac396872f149e 0x2401180298452 0xc0c7819b0352 0xb6a001c0010676)) (q (w 0x8a004c0f303de 0xc18e831f0002 0x3c0d740238676 0x15b43b4829317e2) (w 0xae5ad89910dfe 0x6bc0028b5510e9 0x2e401389688083 0x39dc0db8b7f03d6)))) (q (q (q (w 0x8cc0208905114a 0xc0c0158c2f0472 0x52c0978d5b1c4e 0xb141868305029a) (w 0xcec0118733063a 0x2d544a940238006 0x8c19d802792aa 0x7a011c003063e)) (q (w 0x356c4248557035e 0x30bc11c82331c4e 0x2464527899d12be 0xcec00083030046) (w 0xc7418f830d058a 0x7ac1fe401f8006 0xc040a5813105b6 0x155c0d780bb0466))) (q (q (w 0x2464527899d12be 0x1cac396872f0052 0xb1419d8001003e 0xc18e831f061a) (w 0x8e37b8760803f 0xb1418683030526 0x1e3434287768053 0x2dac428885b019e)) (q (w 0xb141ab86e708d6 0x261447089db09b2 0x27c050879b1c1e 0x238400781bb03a6) (w 0xac5f880228057 0x41a183450052 0x7c18e831f06c6 0xc14097811f0606))))) (q (q (q (q (w 0xb1419d8003061a 0xa600080aa8047 0x205c1c581c11b71 0xad435184a11842) (w 0x13640f686710ad6 0x1a72015c0f301ba 0x13ac0dc8aff0c46 0x205c63c8db88083)) (q (w 0x11fc01581a70082 0x21d4079838501ba 0x12c048840b0052 0xb140798e0f193a) (w 0x41ab81830a42 0x21bc44b88168053 0x156c2bb87670082 0x32740258e1d0ec2))) (q (q (w 0x13642be833b08fe 0x383c42f83850a42 0x2f3c5ef81d703d6 0x41ab809b0052) (w 0x389c00f831d063e 0x8e4617812f1ab6 0x60c18180230466 0xcec001830d060a)) (q (w 0x19ac1384023858a 0xae0c38e1c8053 0xac09c850b1c39 0xb1419d830d060a) (w 0x32ec349895a8057 0x8e45ef86e7151a 0x34c5e780d90606 0xb1419d83050056)))) (q (q (q (w 0xc7c186831d1282 0x8e37b80030046 0x30bc6ad83f71091 0x4011899d12be) (w 0xc7418f830d0676 0x3cc4d240238006 0x282c0238a608057 0x1cac1ab81091706)) (q (w 0x6dc05c804181fa 0x295c212842902fa 0x2f3c086815b03ae 0x3bc0988d1f0506) (w 0x2ec03f802b1092 0x1cbc4ce895f0aae 0x1364011872b0e5a 0xc7c18e801f0afa))) (q (q (w 0xc186836106c6 0xe162833b0002 0x12ec0328a8f0e11 0x27c373845b0942) (w 0x39dc00781d31496 0xa4c31f8bf116aa 0x383c3b187610036 0x11fc079814f0296)) (q (w 0xc1409783031c4e 0x2fc200fc2c5064e 0x383c3b082db0396 0xb141938303003e) (w 0x740158874803f 0xc9c6ad801f185e 0xb1419d8001027e 0x13c40328596803b)))))) (q (q (q (q (q (w 0x17d434987091496 0x1b9c03d825d151a 0x249c04f8bcf05b6 0x1c00680d301b2) (w 0x18fc09c80110482 0x1d8428581870526 0xc141818e0f0ec6 0x142c5894007858a)) (q (w 0x29243268a9a803f 0x25d47538da1148e 0x2d5425d83411496 0x74c373850908fa) (w 0xb1400f830b17e2 0x27fa011c67f1c1e 0x29044b9816b1756 0x2eac500404396aa))) (q (q (w 0x292c51d84a112ea 0x51c3e687b90086 0x47c01380e50a5a 0x8c0088bf10616) (w 0xc9470787630ec2 0x423f801d000e 0x1dc416286eb0676 0x1f8a003c36b06ca)) (q (w 0x19344f782550fea 0x2416d8a5703ae 0x12ec286401d81e6 0x1b9c2a18a9f1a22) (w 0x74c00a809f035e 0x8e097823b047a 0x2124015801d1339 0xc1418182230046)))) (q (q (q (w 0xb141938e271ab6 0x76707897f1232 0x125c522839100d5 0x14b469087b714f6) (w 0x74011c95f01ca 0x282c26d897f00be 0x1c5278ad102d6 0x1dc419d800108fe)) (q (w 0x5a2003c36906ca 0x1fda00eca951e0e 0xec421a402783be 0x29c013899d0056) (w 0x301c41d83cf018e 0x7452b86110722 0xc9c2a18343068a 0xdac1b282c508fe))) (q (q (w 0x103448b86db06d2 0x136c397872d0aae 0x2b440b58a0b00be 0x1c019872b149e) (w 0x8c00080030ee2 0x2b440b58a0b09b6 0x1c3958033149e 0xe00080030ee2)) (q (w 0x28a43958b551421 0x7bc64e401d8002 0x193416d8a190396 0xc7402a873b01ba) (w 0x470788f70876 0x326c4378aa10a42 0x3272011c1a909b2 0x8c6738c2f0056))))) (q (q (q (q (w 0xb141938d5b0606 0xfa4046808b0112 0x1cac47b83f307e2 0x28540008e0f1452) (w 0x39402a4023803a 0x6a4011894d063e 0x1cac003801d142a 0x4001843b1452)) (q (w 0xcf409d40038676 0x86c44140038006 0x1e3068ed503be 0x39f200ec4e907f5) (w 0x1c9c394800b1d72 0x116c15781e08047 0x1c7c39589b6804f 0x195c2988e788067))) (q (q (w 0xca471b87470982 0x2d545218a41135a 0x1a4473b40438066 0x1d8c3b08e370ae6) (w 0x11637f8a4d0652 0x39e2025c0970aa1 0x38dc3a38c110cae 0x26b419482c50982)) (q (w 0x2b8202ac0331486 0x183c37387b50b52 0x25f425d8db303f2 0x224c5048e4d14b6) (w 0x546d8405b8942 0xca471c80618e92 0xb1402281a900b6 0x1a4c33f87630ae6)))) (q (q (q (w 0x11637f87610d22 0xb6c0e98e1f0481 0xc9c75986e70606 0x1d8c449895d0976) (w 0x1bfc3b086910d2a 0x38dc030405b858a 0x374072805b0652 0x15cc34882c5008a)) (q (w 0x1bfc09d87630ec2 0xc021803300aa 0x15cc02540558676 0x38743a4863f1b62) (w 0x1bfc18184411c72 0x29044da8329058a 0xcc23f805514be 0x10e19d80030086))) (q (q (w 0x1d4a025c523028d 0xcf402140558026 0x16e19a8e348087 0x152030c33315bd) (w 0xa4c34e40558816 0xca43fe40658c7e 0x1d1c319805480d7 0x1d24614806f9c6e)) (q (w 0x153459740718ec2 0x170c37340738cce 0x1de616855680eb 0x1d2471b87470a62) (w 0x176c19d82c50652 0xcf44dc800314c6 0x1d1a03dc0010086 0x1ac09a8e3700ee))))))) (q (q (q (q (q (q (w 0x1ec1628dcf0652 0x298c2ed833b08fe 0x10c19e89b90006 0xc446de40038002) (w 0x1d1a021c30d061e 0x4042b2406b866a 0x21cc17488670ece 0x206c4108a9106f6)) (q (w 0x1b2435e87111032 0x6a42908aa506e6 0x1542a18cc680ef 0x1da03dc75f0d22) (w 0x2a7a03bc0030002 0x1cda03dc07b0a66 0xdf400e4085954e 0x25b403b808992ea))) (q (q (w 0x17e40d8408b92e6 0xd6c1ac875f00a2 0x34cc274856d003a 0x1da046c72b16aa) (w 0x208443980919936 0x22204bc1a906e6 0x25ec4b9808b0ee2 0x22604489728117)) (q (w 0x22e04584d912f6 0x29615181531dd9 0xcdc7598359035d 0x2ec015887501de) (w 0x39e2053c2c51202 0x1d7435386550cc6 0x118c03d861f0ad2 0xd645ac8a3d035e)))) (q (q (q (w 0x264400d82a3000e 0x13c39582c5014e 0x28f200dc9010276 0x75c02c826f0092) (w 0xcc41798b870446 0x26443ef887b0f0e 0xa6c1518801100a 0x1c4c15d8bcb1722)) (q (w 0x17c0fc860f0036 0x744d489ff147e 0xc23f837d02d6 0xefa00dc0011c1e) (w 0x27ba024cbaf03ee 0x281c02f83910a56 0x2fe44718a59041a 0x13e52980030546))) (q (q (w 0x1665c88d4f1899 0x1fc0778cf102c1 0x26640c18189020e 0x8c0278ae90a86) (w 0x1d7c3b284db0dba 0x296410685f9140e 0x12452982bb00b2 0x7409d8609076a)) (q (w 0x2342748d330ada 0x4707800308fe 0x22c00d8a410116 0x7e430780a48037) (w 0x8e5008a4900be 0x21cc01181a90121 0x13e0018eed1042 0x1ee4c989050711))))) (q (q (q (q (w 0x10da048c003012d 0x1ec01186930b6e 0x187c75384d50122 0x25e39580030002) (w 0xc01184d9009d 0x158410782e68047 0x220c46286c708de 0x16ac34488db10b6)) (q (w 0x23c52483910c22 0x278450a89031402 0x8c16286eb0122 0x1a4c6f083068047) (w 0x8a027cb610c32 0xc9c2508c73012e 0x4707872b009e 0x2cac3418a728047))) (q (q (w 0x126c20b85190726 0xaf40d2810b0932 0x2e4424f836f0d9e 0x2a4454c8a7b103a) (w 0x1f843f18bd101fe 0x1bac001821f1b2a 0x25e30781f900be 0xac64e8ceb0161)) (q (w 0xdb44c98bc70176 0x17c0fc80970546 0x24145008e571492 0x1dc44f08a151206) (w 0xb14193804f0046 0x470780030e56 0xb0a011c4a118e6 0x1c6c39b8b0f0c52)))) (q (q (q (w 0x1f7c550881902ce 0xaa415088011522 0x25c5c885190a52 0x1bac72b8a4916ee) (w 0xaec4818a1513c2 0x2960018713154a 0xac4198866b0fcd 0xa541008e310392)) (q (w 0x17fc5ce8e7714ee 0x12fc36d87270eca 0x1a4c183804f0896 0x2caa055cb610c32) (w 0xbcc5c38685037e 0x2f1c3ef87871736 0xdb44008805100e 0x25c5c882a90542))) (q (q (w 0x395c52480a503f2 0x280415d805f0156 0x2a944f08a151206 0x31cc011813b0e26) (w 0x470780030942 0x28ec3b880768047 0x242052ca111b6e 0x8c525809189b2)) (q (w 0x1dc452540ab814a 0x29401180ab0167 0x256a00dc08b0036 0x1da011c01d06fa) (w 0x8c4aa877109b2 0x6e00d894d12a6 0x8e0988285050d 0xdba03bc01b12f9)))))) (q (q (q (q (q (w 0x3bc444f408b82a6 0x266c05d802b0132 0x2f1c07e808b0546 0x39340fc860f1486) (w 0x257419382c514b6 0x13c279409980be 0x11fc504809916c2 0x13640d48e0f0006)) (q (w 0x2d3403b8395149a 0x290a04cc0010036 0x6c04c80a58942 0x1a140ed87768133) (w 0x2e6c3cd8a55170e 0xaa415081110f0e 0x201c08080ff0536 0x2f1c5e5899b100a))) (q (q (w 0x7e430788ab1722 0xc23f8a5b1c9a 0xaec4f88a251226 0x9d2055ca0900be) (w 0x7241988269081e 0xa5471882010562 0x29dc2ff8b9d144e 0x13c3b286db0e4e)) (q (w 0x26a4279844b097e 0x2ac5b086190d26 0x6a40008e0f08fe 0x2944db8a4d09b2) (w 0x25741ca80990157 0x6c52f80770036 0x1de3b880908037 0x20da048c37d1351)))) (q (q (q (w 0x1a4c30085ff097e 0x139a04ccb610c32 0x254a067c45d0ada 0x16c070c37d003a) (w 0x402d895b0002 0xe144d4405b8036 0x544ef843910d2 0x3244005834d0026)) (q (w 0x13043a385390cae 0x1d1a039c33500e6 0x321c29c8335197e 0x294c07dc0010bb6) (w 0x17c337899881ff 0x292c4bd8cc30352 0x79c6ef410b8006 0x18d452c84410ebe))) (q (q (w 0x266433b84390c66 0x17144bd8cc3140e 0x383c07f810b0227 0x321c3a38e370a72) (w 0x42ed8073066a 0xd7207fc0030036 0x16c07f410b82fe 0xd3432b8a5281ff)) (q (w 0x1a4c4ac4115997e 0x250428084390ebe 0x38dc5838cbd0aa2 0x256c49f87470e92) (w 0x256402789528237 0xca465089431156 0x11fc707893f0236 0x400d85db0006))))) (q (q (q (q (w 0x16c07f895b18d6 0x11dc2b984528037 0x3c541840a80b7 0xdca07fc00d000a) (w 0x3f43ad405780ae 0x11ac36784d30237 0x2acc1b741278006 0x4e633382628253)) (q (w 0x11dc28882f90e91 0x2d541ad8daf0a62 0x4e437f856d1a0e 0x1b9423b8054828f) (w 0x33c0c483bf09a6 0x4e40a3810b06ba 0x3a3c14c8d071a4a 0x33e5aa856d0dfe))) (q (q (w 0x92209cc3331331 0x144c5d8414b90a6 0x5366b686610bd2 0xdcc02b88151035) (w 0x1ffc5c840578a5a 0x28fc4ff82bb1a42 0x2b545c841538006 0x1ed43db8a9114f6)) (q (w 0xc51f89ff1a42 0x1bac296808901ca 0xdf46bf801d03c6 0x15f40008e0f0122) (w 0x294c15d805882bf 0x2341da80490276 0xe440e04059803a 0x294c0cb8a071a42)))) (q (q (q (w 0x7402c804914b2 0x383c23f852d1482 0x3940af897b0002 0x57c52f80030036) (w 0xca477140498036 0x2220b3c1f102bf 0x11fc0b3813b02a6 0x33c7078d7f0afa)) (q (w 0x6c04880010bb6 0xca408540918092 0x31bc1eb87470b4a 0x2d5474783bf0532) (w 0x15b4274801d1a66 0x176c7078a41019f 0x54e04880010092 0x7469985f91d1d))) (q (q (w 0x54c520816f8ada 0x24402480011c1e 0x14b436a87968093 0x1b5c53d84970a26) (w 0x348402f83910f6e 0xc4b989ff147a 0x187c00d80e50336 0x35fc00e89fe8123)) (q (w 0x1644bd415386fa 0x2904001847f14b2 0x470784db02a6 0x176c06740598092) (w 0x136c0a98a4100b2 0x1660008e0f0092 0x136c02c819715ed 0x52a024c04909aa)))))))) (q (q (q (q (q (q (q (w 0x49c2698c5d01fa 0x46a02cc57308ee 0x11dc02c84d30d76 0x34ba02cc0030ae6) (w 0x1edc4c98a7b1762 0x14b404b8d210546 0x240c5268e5712ea 0x25e07289e1142a)) (q (w 0x2a6414d8c19093d 0x7e43da808b1522 0xf7c3df805f0c1e 0x1bd403b805912fa) (w 0x6c072819b0006 0x128463980011c1e 0x15a02cc61f0092 0x16404b411b8ee2))) (q (q (w 0xefc0248c730036 0x296a02cc61f0942 0x282204bca4900ee 0x125a093ca0100ee) (w 0x14b41c8868910b6 0x240c5268a4712ea 0x52e07289e1142a 0x46c0a9cd5512f9)) (q (w 0x25c09380590296 0x6c072819b0006 0x16602484a118e6 0x154412485730805) (w 0x216c59886e10f1a 0xb540a685e90bc6 0x187c58d8d6d0cc2 0x383c072813f08fe)))) (q (q (q (w 0x42ed84a118e6 0x291c0408974812f 0x7e4151808a8103 0x25dc4ca805f0c1e) (w 0x2a14127836e8237 0x258442d88571046 0x31f45dc8e450722 0x66c00186ed0b56)) (q (w 0xc040811b01ca 0x20600085db0336 0x25e45288c7d1491 0x10e44c440818102) (w 0x2045028a0312d6 0x1642ed80970f5e 0x12400d80030002 0x1c2202cc4a1077e))) (q (q (w 0x383c23f84f30122 0x12402c8db70002 0x28ec03b8a428103 0xf6441181288123) (w 0xb540a685e910b6 0x28f204bcb1b0cc2 0xc4b989910872 0x28fc00085db0f5e)) (q (w 0x188c3848091012e 0x3940cd80030102 0x36dc0008e0f0036 0x15a02cc04900b2) (w 0x31cc02bca5f0166 0x206001819b01ca 0x45415181390e8d 0x183c0fc8c7d0116))))) (q (q (q (q (w 0x292c503897b00be 0x2042ed8dd30ae6 0x6c0cd800308fe 0x16402480011c1e) (w 0x66c07280568117 0xccc50f40578006 0x25ec52984391332 0x176c6e98c450ae6)) (q (w 0x6c001847f00ae 0x16402480011c1e 0x136452540578116 0x296402c804900ae) (w 0x15e02c8a4100b2 0x39dc40e8e511c61 0x13c69087270f72 0x1284044844b1402))) (q (q (w 0x66c00186190d26 0x1240008e0f0036 0x1660248a4b00ae 0x38c414a8a770561) (w 0x54c51387651a26 0x1c9c25f8aa51412 0x26a4385871f0e56 0x1a4c250844b009e)) (q (w 0xc30c8b610132 0x15c0008e0f0036 0xa8c4cc408980b2 0x16dc30b836f166a) (w 0x31f43dc8a53103a 0x66c001897b0f7e 0x8340408a0701ca 0x12400d80590112)))) (q (q (q (w 0x14046fd405980ae 0x1d7c145857706ba 0x290c2ed8b2d1a02 0xdbc40d8a3b1362) (w 0x26a41ea8c0b0536 0x11fc5b0869309e6 0x6c072819b0006 0x16402b80011c1e)) (q (w 0x6e02c8a410092 0x12604f8b591b81 0x30c46ca856f1631 0x190c33f86ad0536) (w 0xf3c57a84ff088e 0x20ec441888d133a 0xe4434481f90792 0x182452b8a5d0dda))) (q (q (w 0x13a46998a9516c2 0x246451489170006 0x17c26d837d13ea 0x47078d7f1416) (w 0x6c043897f148a 0x3ec52b40578002 0x299c02f89ef12be 0x2f4452284a11416)) (q (w 0xa8c1b7881d0f72 0x176c3d7897f133a 0x293c0d4807714c6 0x400d800300ae) (w 0x6e00d800114c2 0x23c54a861f0495 0xc7c18e83130276 0x34da02bc1e30afa)))))) (q (q (q (q (q (w 0x346c24b8c9b0726 0x1ee45488a7b10e2 0x117c5d587b50f6e 0x16629081a90006) (w 0x7e477880fd178d 0x1ecc0f489971072 0x17c02c80dd05b6 0xb14004831d0006)) (q (w 0x9ec0d4801b061a 0x1de00d831d00f6 0x250402c80dd179d 0xc3403b89551296) (w 0xb1400d831d063e 0x1ee03d895480ef 0x11fc279804f00ed 0x46ed8e0f0e56))) (q (q (w 0x1ec3b8831302ca 0x6c18f831d0c3e 0x1dc250824a80ef 0x4ec18e831f0c3e) (w 0x28f203bc01b0626 0x1a4c54686e708f2 0x99412e80c10d5a 0x15641848f1d16b2)) (q (w 0x347c08681311ab6 0xac05d885f034e 0x24244ab89951c1e 0x4ec39582c500ee) (w 0x11fc18f831d0626 0x6c02b830d0002 0x3bc40f48c9c80ef 0x2e6c08e80dd05b6)))) (q (q (q (w 0x2f1c10f80fd0fd2 0xa8c52d860f03f2 0xb144cd804f0012 0x257411083890e56) (w 0x245400d830d0006 0x17c0008e0f0c3e 0x7b4565407b92fa 0x4ec022899b16b2)) (q (w 0xc44072831b0066 0x11fc50484f300f6 0x6a448a801b061a 0x4753861f149a) (w 0x15c03b8a55014a 0x3a9c52340338036 0x512022c4d509b2 0x1cac37a824b009e))) (q (q (w 0xc74189813b0c3e 0x74203bc6ef063e 0x39340278d130e56 0x1de37780771486) (w 0x1cac725804f1479 0x1dc52a83130276 0x15c02280330dde 0x2642019c01b0002)) (q (w 0xdf4070801d014e 0xc7c18e83130276 0x1160f1801b061a 0x43423c855900e9) (w 0xd2405680bb00af 0x1de162893f12c2 0x3744418eeb05b5 0x1dc402c869f0b56))))) (q (q (q (q (w 0x2624772898b132e 0xc340018b5b130a 0x6c18e86ed0b8a 0xbec172407b98e6) (w 0xe442d581f90162 0x292467588a500be 0x2ec63986ed1402 0x6545c38e628103)) (q (w 0x1f8c41a82a90542 0x75c44b8bc90f6e 0x1641c880dd05b6 0x6c186800300be) (w 0x21e3b885210352 0x21c40b80ef00ad 0x11fc05d802b0102 0xc7c2e2830d0006))) (q (q (w 0x15e63982c50036 0x15c4aa80871295 0x31cc162801b063e 0x13c722807700f6) (w 0x1714186847f0942 0xc7418f80450066 0xc4c09d82c50e56 0x15e00d80011c1e)) (q (w 0x25cc51d808713fd 0x11fc27987090c12 0x383c189813b058a 0x1de6db801b0002) (w 0x30c423082650d61 0x1ee1ad8b590612 0x356a040c67f09fd 0x240468f813100f6)))) (q (q (q (w 0xac05d872b10ea 0x254c00d830d058a 0x4ec18e831f1322 0x1dc311801b0626) (w 0x15e022803300ae 0x13fc236862707f1 0x223446d83cf15ea 0x1a241e4883b1106)) (q (w 0x391402f83910b56 0x12840278a0914b6 0x2894376801b061a 0x383c489897d13e2) (w 0x290c162872b0002 0x257203bca4d09b2 0x1dc09d83110156 0x15c00d897d0066))) (q (q (w 0x16440b4033808a 0x294a022c0dd01de 0x270c71f8a07010e 0xc3405d802b008a) (w 0x36d44ad82c50036 0x31cc4bd89990152 0xc7418f847f011a 0x290400d80011c1e)) (q (w 0x6c18e8998808b 0x11e4165807480af 0x5c02cc0bb0262 0x6c1868c45041a) (w 0xac05d80011c1e 0x15c395801b061a 0xc7c4ad82c5008a 0x6c189813b0036))))))) (q (q (q (q (q (q (w 0x5e0198a410066 0x5e00b803314bd 0xce23b85730999 0x13fa022c2cd00b1) (w 0xb1403840579a9e 0xf0c089811480b3 0x2c2c72986070c4a 0x54426284bb05b6)) (q (w 0x18d40a0865b195e 0x1cc03780550ebe 0x38e47078003058a 0x1d2429c88af0e8e) (w 0x42ed801b061a 0x383c02c8359002e 0xc3400b80010bb6 0xb1403740738036))) (q (q (w 0xd6c03985770ebe 0x14e44578e0f00b2 0x176c00d830d0e92 0x266202cc0170002) (w 0xc3c66189df0cae 0x14e43a380590276 0x176c00d830d0e92 0x33a02cc0170002)) (q (w 0x312037c14702de 0x9842328bdf1c5e 0x904583826704ca 0xc2407f81d316b2) (w 0x1024280850719c6 0x38e403781b50aa2 0xd6416287470e92 0x1cc0b38a4080e7)))) (q (q (q (w 0x383c02c82c500e2 0xc3400b80010bb6 0x189203ac47f0036 0x32bc2ea86a10bea) (w 0x14042818b0b0ebe 0x1cc03a855109e6 0x1d1c3a48e3908fe 0x383c162807100b2)) (q (w 0xc3400080170bb6 0x14046e940738036 0x83403784a10aa2 0x8dc32f805480df) (w 0x38e40b58baf0a62 0x1d616287470e92 0x74c1208b071481 0x140c2838caf0612))) (q (q (w 0x1bc03a85510812 0xb14038835900e6 0x1d2471c8e0f08fe 0x5c2ed801b061a) (w 0x256a037c0590002 0x4ec0fd8311160e 0x5c2ed801b061a 0x5e03780590002)) (q (w 0x1660b080b502b9 0x147c28a84910581 0xc7c189894280df 0x2aac03c809e80e3) (w 0x356c773830880e7 0x225c01a40758262 0xbfc02380411416 0x13644ce89191292))))) (q (q (q (q (w 0x42405c8a6101fa 0x5f42148425036e 0x1b7439780db0aae 0x295c0d4815700ea) (w 0xb2c5278f1d0a26 0x8c08689c303ae 0x21240778d1f0262 0x26744bf80bb0056)) (q (w 0xc23f8a63063a 0xb1448c801b061a 0xe00b8001027e 0x363c6438e9d0e8d) (w 0x400b8a608047 0xc3400185db0046 0xe00080170036 0x267418f8b4d1c15))) (q (q (w 0xc4af801b0636 0x10a001c0170002 0x26e41898a630bb6 0x400b801b0006) (w 0xd6412083088007 0x6e38f8ccc802f 0x3902011c6db1d09 0x1d3c330801b1abe)) (q (w 0x111201ace6d0e3e 0x13947538b61077e 0x3872020ce0f1b2e 0x1044b940438ab6) (w 0x11e001897112f6 0x2a8c2b340778e9e 0x1ee3b8833d17c6 0x56a043ce730bcd)))) (q (q (q (w 0x2260c1810702fa 0xf32045c65d1c49 0x270a046c81d101a 0x1b0a047c2c5020a) (w 0x32c0788ebf15a6 0xc940f689c3011e 0x1d3c753408f858a 0x25e3a780408123)) (q (w 0x29621e8e2b0d15 0x29f2053c7290a21 0x1c4c40940a98e4e 0x260c18b899e8157) (w 0x25ea056c1d113a2 0x7a41c340b18546 0x206c43d85d08167 0x1934409898d0d8a))) (q (q (w 0x173205cc6e903be 0x77c32689ef1782 0x2ca067c6110546 0xcf444a40b383de) (w 0x260c0ef896481c3 0x4c400b40fb9396 0x2f7a00bc72b1ab6 0x184468b40ff81e2)) (q (w 0x1d243918cc8820b 0x102433d41138e9a 0x13945ea411b87fe 0x4a627283bc824f) (w 0x22b209cc6fd1c9d 0x13944e3414582d2 0x1c7c1998746828f 0xafc23a8ec08297)))))) (q (q (q (q (q (w 0x24f20a6c0ad058a 0x5460008a390006 0x58a0a9c0db1121 0x9c403e848702f6) (w 0xc6c1bb41578662 0x1943b041658346 0x3102032c72b0606 0x59e3758a7b1542)) (q (w 0x13ac4df83c70239 0x11ac26c858f099a 0x45a08ec9c70df6 0x1edc072811d01fa) (w 0x21bc55b855b0a5a 0x59c62e819d09b2 0x136429684970dd6 0x218c2b2411781ca))) (q (q (w 0x5c420a870f104a 0x52427d81c30e72 0x21543e788bf0096 0x163c55b811710b6) (w 0x27044dd816710de 0x136429680e50dd6 0x7ac448404b833a 0x47622289c6822f)) (q (w 0x52621384fd0865 0x5a60eb8bdf01f5 0x2a544e7416b933e 0x35d4448416f938e) (w 0xb6407c80f1095a 0x1de4087883e82e3 0x2fb40bc84f9045a 0xbd4179822b0eaa)))) (q (q (q (w 0x21541a78ba11722 0x22fc548880b15ce 0x148426c8c151172 0xd4415d870d0dd6) (w 0x43e47489bb0096 0x17840ad86db00e9 0x153c60984290862 0x4dc77881311d06)) (q (w 0x56e19382c501de 0x224416c85bb0ea1 0x56c4e341739d82 0x56e162800902e6) (w 0x34ba0bbc2c7166d 0x12844e341858c3e 0x31f40c9c9bf031f 0x65e49189cf12ca))) (q (q (w 0x3cc4a281851396 0x30820c2c03b139e 0x19346ae419f8c3e 0x25944e580fb137e) (w 0x260c290861f0c46 0xefc02d800a834b 0x274c33186db0b6e 0x17a42f286fb0942)) (q (w 0x272c4e3876b0f8e 0x154c19081970096 0x6940798923128a 0x273c23f81851306) (w 0x15f401d803901ba 0x3e44e2404b8e66 0x187c2f4404b8096 0x6164e789cb16ae))))) (q (q (q (q (w 0x3cc4e281971289 0x12c4e8818501f2 0x35da01cc03b0072 0x2df416b8c6d1992) (w 0xdf44e386fb09d2 0x12e01c89c9139e 0x69627886231aa1 0x13fc0ed86871655)) (q (w 0x11ac08c89cd0c5a 0x17c0cc8b6113a6 0x1bec274801d18da 0x27044dd89c712ca) (w 0x214454c837d0032 0x14b424b885b0f1a 0x12c4e880f3128a 0x248c26d839101ba))) (q (q (w 0xe44e481a5137e 0x27144e7802d0076 0x2a544e3401981f2 0xe44e480191396) (w 0xf0c08e4019939e 0x760b789cf06fa 0x2bc6d28413018d 0x2eac10f83cf0b92)) (q (w 0x1fac54c87db150a 0x214442b81010f1a 0x16ac24d8d3111b6 0x273423581f900be) (w 0x31b430482d312ca 0x13a46998b611b92 0x23a44e089c70df6 0xe44376857d01ba)))) (q (q (q (w 0x271426d816f1396 0x273c1be8923003a 0x1584623401d85ae 0x13fc5c78119043e) (w 0x2a643c687eb150a 0x16ac428885b10ae 0x13044e8402d83f2 0xc1a01cc5130a42)) (q (w 0x27341e58619076a 0x2ecc42b802d0fb6 0x3bc44881bb0072 0x27141c88c7d128a) (w 0x3744e089bb012e 0x744e484dd0032 0x273c4b2805f0c22 0xd5476b403b9246))) (q (q (w 0x160c1da851b0bfa 0xf2c30c85bf0b0a 0x36cc5c78195079e 0x2b9c3c687db139a) (w 0x214442d8857005a 0x184426e89c11376 0xb60dd839100be 0x144c290811313a1)) (q (w 0x3bc448802d1766 0x6406e8c7d128a 0x2594491801d1392 0xec4e989cf0df6) (w 0x13945b083be805b 0xb5c016403b888a 0xf0c4e7803b138a 0x31fa016c9c70b8a))))))))) (q (q (q (q (q (q (q (q (w 0x299c45687b70cc6 0x1b6c4a2855300b6 0x3b8c01c80ef077e 0x5cc33687c71892) (w 0x13cc16c82d305ae 0x6406e86f70122 0x271426b861f0786 0xb44e589231392)) (q (w 0x360201cc9cf003a 0x134c3dc855b10e2 0x2514279876b14ce 0x3441df870913a2) (w 0x382477180ef01aa 0xb4c16b81731896 0x187c1e1801905b2 0x248c4e489c509ae))) (q (q (w 0x273c00e802d1396 0x664b2803913a6 0x764e58171139d 0x7401cc7a30e11) (w 0xb44e5861f0032 0x30944df4019939e 0x273c00c8192803b 0xb60c789ce8033)) (q (w 0x1243b181870609 0x13fc4e6404996b2 0x512025c67f0d26 0x273c03a86db0e5a) (w 0x1d43958b3c80eb 0x4c400c88eb1a76 0x396c2a74075826e 0x1cac2008691029a)))) (q (q (q (w 0x260c1908945002e 0x2b409b801113a2 0x1cb412040af861a 0x2bc1af8d5b0602) (w 0x1d404a809300b2 0x2438280110262 0xc8416289451d82 0x1ecc4e88983015a)) (q (w 0xe400c89cf1dc6 0x195c7864075861a 0xc543a38113128a 0xc344e7899f015a) (w 0x13ac23e40af9306 0x26fc37380d909de 0x46c02f86350282 0x38c4354821d0cf6))) (q (q (w 0x220c14d867f0fd6 0x193476a80071536 0x248c4e789d10dd2 0x260c4e5860d03f2) (w 0x1c142f5807501f6 0xe418680af058a 0x195c2818df0818f 0x31c3a381131992)) (q (w 0x2bc16282db0e0a 0xc3401c8019139e 0x1f0a063c5eb00ea 0x19340038a9b0536) (w 0x1cb44e888ad0dd2 0x4060fc87250e5e 0x44c665854d1289 0x4044cf80ad062a))))) (q (q (q (q (w 0xc344e78983018e 0x31e2f580751396 0x332c39084250949 0x273c38f86690226) (w 0x26fc32988868203 0x1a9c4e483e10096 0x10942a18429138a 0x38c208cc5130a92)) (q (w 0x4b4618809f0d2a 0x1cc4031811902c2 0x1004013866b00fe 0x1292031c8eb07fe) (w 0x574741826b0b3a 0x1ca409980db02c2 0x36e36e86df115a 0x1aa41a8829b11d9))) (q (q (w 0x1c9c31b863d13a6 0x141406d41198576 0x25140318119115a 0xc342f5899f0632) (w 0x18e4e881d70c1a 0x4344e28c7d1289 0x10944e489bf096e 0x129422c84570846)) (q (w 0x1cb439588ad0cd6 0x224408080630e5e 0x1b7c36e82db03d6 0x248c01c8c65139e) (w 0x5dc2f580751396 0x18e1868019018e 0x129422c845709e5 0x124373847908ea)))) (q (q (q (w 0x2f7c0f587051122 0x5dc01c88eb058a 0x19ac01384010032 0x1c1437340db939e) (w 0x58416480d90203 0x5dc4e781571122 0x1fac780410d8032 0x12c121888d04ea)) (q (w 0x1a9c252829b055a 0x1fc08684250d62 0x36c4cf8319128a 0xe4200866b0b86) (w 0x5dc2f580751396 0x1ebc4e8830d0032 0x12e06389cf00c6 0x1b9423d811705b5))) (q (q (w 0x134c4e340db82ee 0x3194243850b021b 0x45e00c80db0bd6 0x22408b85010219) (w 0x224418c894500fa 0x1b6416282c9133e 0x170c45680db0202 0x640bb803918ca)) (q (w 0x18c3d789d1061a 0x17ac03a80c7139e 0x13bc2ac40db8096 0x1a9c086c59b08ce) (w 0x1f404982750c7e 0xc644a2815704e2 0xb244cf889105a2 0x640bb8039058a)))))) (q (q (q (q (q (w 0x273c32c89d1061a 0x27141c8801c8127 0x173c1c5810d096e 0xa6c5c487e310f6) (w 0x18ec75086a70d52 0x1ba42d5860d0202 0x17ac03a89cb13a2 0xb6c0eb80390cb2)) (q (w 0x1ebc02580db0126 0xc3406389cf00c6 0x11e44e340758032 0xb6c0f5889100ea) (w 0x1ebc02580db0126 0xc34063817700c6 0x272a025c019139e 0x11ac23c8ec10c5a))) (q (q (w 0x16e444b89ca80c7 0x18c5c381010fc6 0x26fc4e2852100be 0x13a425084e51392) (w 0x273c16d81d7138e 0x18e49184d50032 0x25144c1865902ad 0x148430781971a52)) (q (w 0x15644df89c51396 0x139438987c71392 0x224416884e90942 0xb2416389c7133e) (w 0x135400c89cf058a 0x34a203ac9d10072 0xc9c4c1899f0e26 0x272c0cb89450662)))) (q (q (q (w 0xb54290860f0f8e 0x13944e489bf138a 0x13544e784e90942 0x1d403189c70072) (w 0x18e025803913a2 0xcd40a38c850b31 0x18c32b87470e8a 0xc8a031c039139e)) (q (w 0x1e1c00e80758c1e 0x1aa433a829b100a 0x18dc31e89d3133e 0x273c03187270e5a) (w 0x760fc89230072 0x5a031cc250071 0x272c5e78ec10376 0xe44162832714e6))) (q (q (w 0x39c4cf8945071a 0x1c4c62e849513a6 0x1c3435a87110e1e 0x23a44e089bb0d8e) (w 0x17b2049c52102f2 0x1e7454c82250d16 0x226423481d90fc2 0x7e441285b114e6)) (q (w 0x4f438b87d4818f 0x2eda06dca7b08da 0x76c44b40e781ce 0x183c0638a730ca2) (w 0x1e345338944818f 0x260c3d9888d0662 0x189c32489cb0bda 0x26ec2d880c70c8a))))) (q (q (q (q (w 0x7e44e788e91382 0x1484073805f0c1e 0xcc42a940c794f6 0x272c394805b0f66) (w 0x193c32588ad1306 0x3bd202dc9d1081a 0x16c063813d01b6 0x1cf43b5864313a6)) (q (w 0x14840bc80930e72 0x17ac6e489cf13a2 0x272449189c7138a 0x44a02dcaa114f6) (w 0x24e4a28ca51e1a 0xe2c77182d50309 0x39463e84971396 0x29ec02d80930a46))) (q (q (w 0x319426a8019139e 0x271400e804b0bd6 0x13a44e486fb028e 0x248c03189bf138e) (w 0x34fc4e9405b8072 0x267c36f85ab06a2 0x4445ef82db1396 0x75c69c89830662)) (q (w 0x87413e89450536 0x1f8c5c88a6700ea 0x26ec40088870f6e 0x7e400c89cf1382) (w 0x1bec4e2805f0c1e 0x31e49189bf138e 0x148c0728bb10309 0x2744771809305aa)))) (q (q (q (w 0x16c37686eb1396 0x13544e780c714f6 0x27240a389c5003a 0x248c03189c709d2) (w 0x5c760405b8072 0x272c4e98d2f00d2 0x190c316876b0716 0x1cf40eb8739092a)) (q (w 0xc9c4e882db0a42 0x2a8462e89450126 0x2aea063c9cf14f6 0x299c10e894503ae) (w 0x267c06387b70fc6 0xae436486cf0576 0x13a44e4805b0d76 0x17c0a389c5138e))) (q (q (w 0x7403189bf0c1e 0x6449181f90096 0x87a00ec03909aa 0x394c33689cb0c22) (w 0x7cc718829b0512 0x1c9c3948139115a 0x27344e786930db6 0xe427589bf003a)) (q (w 0x26fc02f875f0097 0x26a44e384eb097e 0x1be401c89cf0d26 0x744e687e308fe) (w 0x7cc33a899e80b7 0x16dc37385ff058a 0xed425e87731396 0x5ac10e406389aa))))))) (q (q (q (q (q (q (w 0x272c0f986110cea 0x1be40318ef30c02 0x18e27589bf08fe 0x72c5f880291121) (w 0x356c18188ad025e 0xc9c71382db060a 0xcec1a8899f058a 0x2744386876b0eaa)) (q (w 0x18c33f868f0126 0x273401c8019139e 0x272a014c945003a 0x130c3b98ef11d82) (w 0xc9c16d8297076a 0x1dac3aa406389aa 0x17fc049867f13a2 0x19d41a881f31ac6))) (q (q (w 0x1b7c3858063133e 0x299c4a280290db6 0x271c27589bf00be 0x232c02d89d31d3e) (w 0x20043db87e3106a 0x1be401c8019139e 0x54a014c01d139a 0xb6c74181e50056)) (q (w 0x1dac39c830d015a 0x143c28286eb0a42 0x15f4049873113a2 0x251438586dd0dbe) (w 0x18dc061405b93a6 0x802056c4010d1e 0x272c14a866d03d2 0xed425f87730eca)))) (q (q (q (w 0x273c34989a90272 0x30e23f803909aa 0x260c152806d11ad 0x272c5488d1318d2) (w 0x31f407387b50f76 0x16c2918a67033a 0x273c4e089bb133e 0x260a036c9d300be)) (q (w 0x65c19089cb1a26 0x27444a286eb09f6 0x274c036872500c6 0x1b6c36f80ad0186) (w 0x1be426a8019139e 0x2a8453d801d139a 0xf0c279805f0052 0x18e23f857d0072))) (q (q (w 0x1be477985b71d21 0x30e406f806e80db 0x1bb45a1806f912e 0x1b44e581690c22) (w 0x135447489c1058a 0xf0c279887b14f6 0x43a036c47f0afa 0x274c74f89d10ed6)) (q (w 0x13c45d899f015e 0x1be4491801900da 0x11fc2be83c309e6 0x1b64e78d131306) (w 0x24c02d832702b5 0x1fac533804b128a 0x2b4031883b0f1a 0x644e78d1300da))))) (q (q (q (q (w 0xa4550801d139a 0xf0c279892300be 0x12e23f857d0072 0x1bb443d8a7b00dd) (w 0x20ca02dc6111686 0x1c641a8876b02aa 0xed44e989d10ee6 0x1b7c69a804f0f5e)) (q (w 0xcc40bb82db0dc6 0x75c0b480fb133e 0x272c63e894500b6 0xf0c02f84f30096) (w 0x644e788e91382 0x1be423f803909aa 0xa42be801d139a 0x22426740299246))) (q (q (w 0xb6c44886e500fa 0x12e19881771a3e 0x13645c3805b0fc5 0x1c1c025405b80be) (w 0x31f44a2805b03ae 0x18644e589cd077e 0x273c47489c10c3e 0x271c37d83c30032)) (q (w 0x16e4f5802913d6 0x3c92031c4bf0779 0xd4753406d8cbe 0xd637b874f0c3e) (w 0x27140fb80291391 0xe400e89cd028e 0xb44df89cf0c3e 0x34cc4e3403992ca)))) (q (q (q (w 0x2e1a037c9cf0c32 0xe443768611150e 0x11ac26740898b56 0x35c438c827f01fa) (w 0x251415d835101ca 0x5a407d804b133e 0xfec4e9808903ae 0x7e43818707138e)) (q (w 0x1bc4e68dc9003a 0x17c00c89cf06fa 0x248c01689bf09b6 0xe44e586ed12ca) (w 0x186404489cc8033 0x272402d802901f6 0x26fc02f89cf0032 0x272c4918965005a))) (q (q (w 0xec4e340198072 0xb401c8019138a 0xe1c2584019939e 0x5400580130706) (w 0x1704010401d8816 0xe8473740218dc2 0x1bdc6cb4029874a 0xe60688d52805b)) (q (w 0x12e393873f0ec1 0x2a202dc50b1769 0x2a845ca406f8dfa 0x1884507408990f6) (w 0x2b603e80f48127 0x2be17a8ac50e6d 0x30e5198003126d 0x2732063c2c915c9)))))) (q (q (q (q (q (w 0x25c52c40c38186 0x452e80c3147e 0x1c4414740c3939a 0x36e2908b2481a3) (w 0x23aa06fc05f186d 0x2f644580bd0006 0x30a072c6190185 0x17ac1df40e78c2a)) (q (w 0x3ee2f583c081eb 0x30a080c5b70185 0x17ac2e1410d8b7a 0x4462f58a8c821f) (w 0x30a089c5fb0185 0x1a4c06141178bee 0x46e2fe80c28233 0x1a7208ec6070185))) (q (q (w 0x186c061412d8bd6 0x4ce30e80c2825f 0x30a09bc7010185 0x185c061413d8dfa) (w 0x5162fc80c28283 0x30a0a3c5eb0c49 0x1a5c061414d8b7e 0x5561dd80c282a7)) (q (w 0x30a0abc1ff0185 0x2ca4061415b959a 0x5ae5b080c282d3 0x30a0b7cc5b0185) (w 0x368406141719a6a 0x5e64d480c282e7 0x30a0c2cd010185 0xc1c061418f97ae)))) (q (q (q (w 0x65668980c28327 0x80a0cbc5eb1c85 0x39a406141998bd6 0x69659d80c2833b) (w 0x30a0d3c4330185 0xa5c06141ab9d6a 0x14e2f58052835b 0x30a0d7c2f10185)) (q (w 0x264061404f809e 0x1162f580448133 0x30a09cc1390185 0x17ac03240a98152) (w 0x1be03780c280cb 0x2f2061c1490185 0x2f60078005001a 0x14402684e50145))) (q (q (w 0x3c00280bd10ea 0xcf46c24005801a 0xce4267400d8576 0x21d4026c4e5001f) (w 0xc44580011c1e 0x1460028385070e 0x13bc25a40a3913a 0x4040a085e4817b)) (q (w 0x27e002809e8293 0x30c20d8c0051679 0x145ac41b9800a 0x6fe0028b148377) (w 0xff20e0c00511f9 0x1445b41c3800a 0x7260028386838f 0x10120e5c005080d))))) (q (q (q (q (w 0x141c141d1800a 0x78e0028c9c83c3 0x22c20f3c0051d7d 0x1422141f1800a) (w 0x7de00283a683eb 0x23a0fdc005105d 0x14039408f800a 0xf6002803c80e7)) (q (w 0x2ca014c0050051 0x1402440b3800a 0x151c29a8cc0800b 0x11c409b86e68093) (w 0x80612282b683ff 0x4411a80bb1a55 0x383c6cb8a4a8407 0x6ec145835c840f))) (q (q (w 0x1d7c3548ea1031a 0x4643af42098ec2 0x83619a8e5e8417 0x15cc1648e870969) (w 0x1bdc6b0804d18da 0x1e3c04e420f88e2 0x18841d184b505b2 0x3d4107409d88e2)) (q (w 0x2760ad8a3b013a 0x83e52780011391 0x139451d409d813a 0x2cc251409d813a) (w 0x64c527421188ea 0xef44e480011496 0x84e38384e509de 0x31440a68ad30405)))) (q (q (q (w 0x84c0b58a4a842b 0x3d42228a3a8427 0x84c04e874f040e 0xc4e4409d841e) (w 0x276499809d145e 0x81e09e81190ec1 0x572107cce31ce5 0x3a02cc0590362)) (q (w 0x1bec0aa81710022 0x57607c83ee8023 0x3a020cec4570339 0x6c671b87490cbe) (w 0x14d42548b750aad 0x22146b6861f0a8e 0x14942c742139c1e 0x4a438442178892))) (q (q (w 0x13c404e4129831e 0x876276809c8437 0x272110c4e90139 0x164404e42258a7a) (w 0x8ae2a2809c8453 0x272116c53f0139 0x14ec04e42318a82 0x8de2b6809c8467)) (q (w 0x27211dc5690139 0x164c04e423d8ae2 0x90e2ca809c8483 0x272123c4630139) (w 0x14bc04e424989c2 0x936298809c8497 0x272127c5a70139 0x168404e42518b3e)))))))) (q (q (q (q (w 0x95e2d1809c84a7 0x15da04ec5a50139 0x15f42bc42598afa 0x6d62be81b484bb) (w 0x153a130c57d09e5 0x15f42aa42638afa 0x6de2be81b684cf 0x84a134c31d1319)) (q (w 0xc7405c4035806a 0x22637480888173 0x2ba06fc60f01bd 0x1bd413f40af8e26) (w 0x4609980108427 0x1d7a135c2250e91 0xef40c94271846e 0x4f438f804f01ca))) (q (q (w 0x73619e81cc809f 0x400180411419 0x288450889c11256 0x1bfc11b8d0684f7) (w 0x94c060825084fb 0x3dc0bd81b284ff 0x94c259827f0a22 0x6ce39484730496)) (q (w 0x11c40378101041d 0x247c0018982841f 0x24e4072813884a7 0xbcc40788031722) (w 0x247419e82bb0273 0x1d2c49d83130e26 0x73c0e981591d72 0x9bc13b8ba30446)))) (q (q (q (w 0x794000893d0662 0x3bc44e80bb1242 0x27a13fc00301e6 0x6640ab82b5030a) (w 0x29c2b9893082af 0x75437085c1002a 0x1fc03c8eb902ae 0x4e203cc25f029e)) (q (w 0xcf411181cf03a6 0x4e638983130576 0x4e413a815900f1 0x248448e8001127a) (w 0x321a03cc0030176 0x1e449d871f0286 0x794000893d0662 0x3bc001889d058e))) (w 0x40a03cc27f01e6 0x5b406682a90542 0xcf418980af163e 0x57c27b0576)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1040449),(1,5704785945),(2,631424986976153409663912001680),(3,37782732347126299540922406),(4,1031427680707518597),(5,128657491853445),(6,38689426549713732351893536),(7,9076770979996205891730),(8,8338901217047823851622),(9,128657491853459),(10,128657491853475),(11,5172593861695974921981642996424851),(12,64),(13,1148557009375502556),(14,8634067138275356352716),(15,122606016749714),(16,68614657812426118185689251),(17,77078282319927483605622948),(19,1085495067303846033),(20,1053962173867958469),(21,846774598091645061),(22,140203907522761),(23,125908377215174),(25,9408947483511224983702),(26,1139543212245557374),(28,10805764245),(29,1085492868952006856),(30,108312969625746),(31,103907741499416),(32,132505581297790),(33,1148553151285567551),(34,41543364905606763952923993293121020007),(35,69273594953753),(36,1139542662825353429),(37,9408947492306915147954),(38,9076766475297066893458),(39,1148557009375264870),(40,729663412841750553),(41,1067478471247413351),(42,9224480051020600803506),(43,1400679964164792361),(44,619036517499586984766352867476),(45,122608030015634),(46,1427417854162196049566013710300546121934905350),(48,139105000005805),(49,122610110759111),(50,631423777828743182569226780775),(51,584376917404924074385321590917),(52,129757943210147),(53,139105000063133),(54,1139541012483776576),(55,1148547111690059878),(56,837755300987019325),(57,4787228079226556281432398797979805),(58,89464311009550906924777497),(59,140192094945305),(60,8707642411848106156097),(61,4612208489314839388189),(64,1612420065151197225),(66,2596457951153752788629761435336736),(67,71335257464938191491080356),(68,1032479775680835256241600561188),(69,1058473471150235812),(70,97020134343202075430141960),(71,9224480048271486050477),(72,140203907653848),(73,1031441426146427028),(75,140203907539157),(76,9408947495605785378918),(77,1400999),(78,999917878492004448),(79,11678236816),(81,89070240825409),(82,38085258972452033805811718),(83,9408839397670125191322),(84,9408947492306915049574),(85,309515538777251454825487736857),(86,66498779238551853317988485),(87,21270183520993842934944189637065891846),(88,131945757810733),(89,125908242702482),(92,309515538777264968922904731673),(93,102815948365981),(94,959382182841319572),(97,1148547110884622438),(99,117108324352147),(101,117110539059357),(103,309515537891821253384846254088),(104,38690238323562511285583892),(107,591806370107132173578044407959),(109,940873120095325166373106581563),(111,10920936402532599889945),(112,1396172513696243753),(113,84628054184646193965113349),(114,16175145062),(115,132506789388390),(117,11806713414681264373820),(118,207993875130472236912331505668),(122,13423403111),(125,14362927207),(127,959369536578289811),(128,15369789542),(130,107599010086637867270250537),(131,10604437650),(132,14362591383),(133,105015844126881),(134,15772442726),(135,1053967672365301863),(136,1053967672365326439),(137,124807925784678),(138,139104127500388),(139,128108339978342),(140,140203907735654),(141,9076870068534930620518),(142,9076870065234516426854),(147,120960709206212),(148,1108013065977782374),(149,107598678076772488548032553),(150,1080995317913337959),(151,132506789159014),(153,15638012006),(155,16577650790),(156,631401107628534019316594843672),(157,1523770),(158,17114783846),(160,15638241382),(161,76472712330718781350584469),(162,131407277514854),(163,1080992018976014439),(164,125907236061286),(165,140204713017517),(166,15235047526),(168,17047388225),(169,140203773485158),(170,118210990497894),(173,15369699430),(174,117110539133061),(175,139104396026043),(178,96718788372538104826142749),(179,1032480683002335215376782557204),(180,7969961829224621981798),(181,16175005798),(183,129757741351014),(184,1044959371652776038),(185,140203907547238),(186,71335183677961896250147016),(187,103365704179860),(188,140203907399782),(192,1144036915530088609),(193,1269911),(199,14295834726),(200,16913203324),(201,1148550411701502054),(202,132506520494182),(203,131956697014375),(206,9408924974858198655078),(207,1085493417432424612),(208,1062181872851422762905601449992),(210,1062977070777794662),(211,140203504681062),(213,9408924955614798553190),(214,9076843043636752195686),(215,14497161318),(216,628950013739503312021124128894),(217,9408839397120168075360),(218,10805805153),(219,88521290416225),(220,132503030833310),(221,140200551866512),(222,10920940892388331905032),(223,12819243169),(224,8191327264458147430550),(225,112710814679172),(226,1085498367919587377),(227,8154447272264659714180),(228,116009349562500),(229,129203489095812),(230,250085953230197249214081400857),(232,120407396073604),(240,108312768168068),(241,9224480020230516654212),(243,9224480039473044013205),(248,8117526748223207784580),(250,8449581680389965447316),(251,1062975419631042706),(253,990910679573217442),(254,139104395681965),(255,9224389968582357172326),(256,1135039063399366701),(257,75565907353110007013286051),(258,15200693613227263098912),(259,1148555360107741286),(260,77078245480487480121458920),(261,9408965512754819219558),(262,139102516387966),(263,77077470577609399957078118),(264,1044961022195704019),(265,302092432234885799152122740777),(266,619034401879402659166370947174),(267,871548477895258297637496496160),(269,14564270176),(270,14564368480),(272,14564384864),(274,139103053717600),(275,16576921702),(276,122610379333728),(277,139103053258848),(278,121510330343520),(279,106393700369310134737502240),(280,139103053652064),(281,121510330736736),(283,140202699579488),(285,140202699612256),(286,140202699120736),(288,122610379268192),(289,122610378874976),(291,132505178087520),(292,119311441764448),(293,121510733455456),(294,139103053766752),(295,990910679237263456),(296,999920078052524128),(297,11543420972),(299,999920077515260000),(300,1004422578033639521),(302,1144036915529629793),(304,977398781112287329),(305,9298154428528259072097),(307,9298154428527721807969),(308,96718677692073662367473689),(309,1139548158973935712),(312,9408965512754617835616),(316,66498963701488990584733843),(317,79),(318,1148550411902967904),(345,16107577516),(357,8670816494189718904986),(367,1031427130616160340),(370,170428463366166),(406,102762974757775526815367188),(415,106390194929469984315006999),(447,117109599527069),(462,11953868503918762827780),(473,309517654397525855717827125280),(478,14362935495),(484,287233524986002384269429022761),(546,1026938926836285638),(549,140203706245335),(550,1031441426414936227),(564,10920940890739064463368),(579,990887036314665093),(592,16174997705),(608,140204712886460),(613,999917878962077846),(639,1612349146651205673),(688,107598235323386772274356229),(691,11806479210458210877469),(707,139104395436056),(710,4612222000113721409565),(729,463042169349179571497212215443),(749,139105066270805),(750,74357350594493037107806406),(803,107598678072269438676475945),(836,71946554610135212425623432576966533126),(870,170430946590758),(910,38690238323562511285649468),(925,14020102025498287898684),(928,3449189),(946,140203706269886),(962,16980598910),(981,117108861214744),(982,14564368408),(984,1139539913710534820),(988,3449113),(1006,8154420250116200046739),(1007,3416379),(1013,3547433),(1018,3416365),(1028,842268248611397716),(1030,3449161),(1033,309521885785522502704942096409),(1041,3547457),(1044,3252549),(1056,14610298737421724516418),(1060,1144003375592931454),(1081,3514721),(1085,3416421),(1090,135256105328856),(1093,954852191243370580),(1099,8458014897930527936529354805551140),(1102,89070240825368),(1108,2023623),(1109,3800322045598559969312),(1113,1053962173800874068),(1114,1067470223769706644),(1118,990909029164671124),(1124,1130522268021661844),(1144,527425932905113608858195280020),(1146,1031445275377049801),(1191,1126004372998037658),(1233,9408965512753543569554),(1249,125906632155284),(1265,11806492721257092964381),(1289,1026932878649893029),(1293,9298212976966775767068),(1335,114852675792886373586272315),(1337,2150158270771006118228631549427716),(1339,12819316881),(1341,3416405),(1348,742796666782169733297973993489),(1349,2629929),(1352,3383607),(1353,89464237222583958203867144),(1355,255035295425023582961746124832),(1356,3383655),(1360,3416445),(1367,1085493419445690532),(1368,96718677692073663508480025),(1371,871548477895258300936769241117),(1372,14496350232),(1373,842270997860294804),(1380,9076798002144061595846),(1381,72846340952459289380028561),(1385,9224480046622621474994),(1388,9076798002144061595798),(1391,1139548160047677613),(1396,9408839395470833500310),(1399,972894631594459205),(1404,1139531664620732460),(1409,990912329042010260),(1411,1139548160852983981),(1415,2150158270771006118235229424582662),(1424,125358553669749),(1425,120960709206164),(1429,193138595101796555179694358532),(1431,140204713017564),(1436,139099832082580),(1443,1022438076189417620),(1444,135256105222345),(1449,139642272211003),(1459,14020102025497213894707),(1467,316950433269028853980017942569),(1475,10920936402532599889928),(1476,10920936417926232481828),(1478,812119194395110487953636663304),(1480,1396172513494843433),(1481,96718788228421268288020505),(1487,9261256435132012273865),(1490,89464347790447414392070149),(1494,135255299915977),(1509,31435871632025957303656456),(1511,1031427680707649684),(1512,3449129),(1517,35062833729470457507553316),(1518,2596366326361586435410575623372808),(1519,102815948374164),(1528,131403183644834),(1535,1032480683002335215376782622780),(1536,9076793500193768792262),(1540,1148555360443678879),(1542,1085498365838729361),(1543,56825896815999337094086801),(1544,8154447273364238590130),(1553,1085498366912733360),(1559,9224227824150619988131),(1576,2023526),(1578,193138594917351632440735694852),(1585,14563409944),(1603,139104999932061),(1619,1261056276323049479),(1622,89070979162136),(1625,10921215642752396894246),(1629,1148555360443678783),(1632,131957100593356),(1634,89070979162196),(1645,51509978354137316664296981290180280324),(1649,1148542164492017842),(1656,131954079268892),(1667,1148553161084854494),(1679,95118762942611),(1695,59489240989777104305813159375188410409),(1696,2596457949340068839245044148207648),(1697,1022435876964696212),(1701,626473226154834541713504747720),(1708,4783844719658173783717840275825563337740255257),(1714,11806492721257092972575),(1716,4888526236156368524870305942093964),(1717,2596457946922032773125039213584444),(1729,1044961021927170211),(1736,139102919499964),(1739,135256105197769),(1740,96718788372538105631416337),(1742,114852675792886372445421597),(1747,990910679573217413),(1748,14020102025498220863548),(1754,1135039056150536257),(1756,84628386370172851560062996),(1771,702614872546091032),(1772,68916741670855888258367620),(1773,15571026046),(1779,107598235323386772274618404),(1780,1139541012483776675),(1788,14020592919508079575100),(1792,8449581680390569533588),(1799,2023550),(1806,1148553159808393279),(1817,8449599694786998206597),(1819,139104999809212),(1820,140204712763580),(1823,1080989268317118505),(1827,631423777312360461390694465683),(1838,1148555360443547711),(1843,8117540287063193190533),(1845,9224480048271284650147),(1849,1053968221517553861),(1852,128657491935436),(1855,9224480046622352752787),(1875,132506520846462),(1876,128657491853336),(1881,9408695264887715373203),(1884,140204578537635),(1891,76776124651994073097543806),(1898,13134644787066249257001),(1901,68916741670855888258506900),(1910,96718788498638895332040745),(1932,7708083210902230074478297239486505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2462740 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bc3b882211571 0x7540f982e51262 0xcf446a8b91029a 0x84c08c40af8576) (w 0x8ec053875f08d6 0x196449a8eb900aa 0x144c49c86650cd6 0x1cdc39e811f0ee2)) (q (w 0x20043ef8aa105ea 0xaec7078139015e 0xb1c0f2893d067a 0x247438983130c86) (w 0x2ec49080010dd6 0xc07980ef113a 0x50c260407980f2 0x24f40f280791276))) (q (q (w 0x3cc0018001113a 0x64129833101de 0x2be00580a280f3 0x6200ac013002a) (w 0x3be3c280cd8002 0x2102079c27b1655 0x9ec62a410384f6 0x4e613d8b0e823f)) (q (w 0x1720a1c27b19b5 0x9ec344405d84f6 0x55e13d8a72829f 0x1620acc13d0415) (w 0x222a02cc72f026a 0x331402c82790056 0x16605d832b058a 0x2ee10d82210779)))) (q (q (q (w 0x4d632a86631165 0x5b637f82370ec5 0x22ca0c2c291013d 0x22ca0ccc66b0cb2) (w 0x88451641cf9a0e 0xa7415280f283ab 0x37c03a846903ba 0x263a06fc1f900be)) (q (w 0x4ae32186690256 0x3a9a030c78500c1 0x28dc3b88a3503aa 0x7a0eec00100c2) (w 0x7ce16f89c301a6 0x1b9c08882071469 0x7c06980d905b6 0x3acc44540d38ec6))) (q (q (w 0x8e40f980d30056 0xb143b18303060a 0x22ca069c3250e56 0x28dc3a38e370cbe) (w 0x1ab405b827281b3 0xbf451a81990372 0x1bdc06981bb0eba 0x142c1628203030e)) (q (w 0x4e205bc3250e56 0x2dc18240d38686 0x1d74192872b058a 0x7ce00089c4830f) (w 0x1c9406c42079472 0x81a06cc325146e 0x451c40b7816e 0x634182872b0417))))) (q (q (q (q (w 0x88e4e282c5064a 0x1ab211cccc5181d 0x111c51a825f8372 0x21cc39d858b0c86) (w 0x149c40d88211542 0x25442b3831f0346 0x8d419d81bb0472 0x1cac0c38309129e)) (q (w 0xb141928771040e 0x2dc11189c50ab6 0x3642808af88447 0xc941778245146e) (w 0x98c6118a3481b3 0x253c0df87330a02 0x81c0c382230e56 0x6d20dfc0b701b2))) (q (q (w 0x36411181bf00b2 0x6ec6068a3480b3 0x61c11d894f1166 0xb2c02c82070e56) (w 0x1661628325016e 0x27f44598623004d 0x1b9c446814f08f6 0x341c08784ff125e)) (q (w 0xb1447d89d902b2 0x1d7c33f89c512e2 0x1cac37b87630376 0x7940f5888b00b2) (w 0x9e51a81ed1462 0x159c4fe81d51691 0x28dc4468823029e 0x28d40ac8b0709fe)))) (q (q (q (w 0x1d7c33f88fb13b2 0x16439587630676 0x24bc37b89c512e2 0x9c16d880912a2) (w 0x2b2a05bc325058a 0x2dc5188a350c3e 0x1bdc3b181bb004e 0x9e3958059064a)) (q (w 0x82a02cc31f1725 0x3002013c9c5004e 0x24ba05bc13702aa 0x1c4c3b880850352) (w 0x2164e2833d0626 0x1d7c5c8867f00ad 0x1ca4042823b02b2 0x419e8a391c1e))) (q (q (w 0xaec5908a31138a 0x66401389ab12e2 0x199451a4057946a 0x19a451a405780ae) (w 0x61202bc057146e 0x9dc13780b502fe 0x39408c81c4810b 0x2a444118b9106e2)) (q (w 0x2ac205ac8b9118a 0x24bc54881d51032 0x2c840ca88851722 0x1bdc4b880b50e6e) (w 0x52c51b83130e26 0x26ac19e82bb00ae 0x81c4e28a35004e 0x36611b84c8816b)))))) (q (q (q (q (q (w 0x3d4109846b145a 0x5fe383862301ca 0x2c840bf81d50e11 0x77415d833d1462) (w 0x1c4c3b88a3512e2 0x28e4707814b146e 0x15c01389ab0002 0x1d8202bc9c5016a)) (q (w 0x2c840bf40b586ba 0x75438480911462 0x47078a391562 0x27145c88a911032) (w 0x2320bfc971125e 0x27f4558861100be 0x2ec1ea892f088e 0x28c426a86a7076a))) (q (q (w 0x3940b5811902f2 0xaec19e817f032a 0x28dc4b887130626 0x27140008a390296) (w 0x190c01389ab146a 0x1c9c459402780ae 0x4bc0ce82090e52 0x4940ab40578232)) (q (w 0x1c2c409408d8246 0x13c0318a3702b2 0x25c45188027131e 0x28e407281930176) (w 0x28d40b589c50002 0x48e2508a2c8177 0x28d205dca350176 0x4ac3a341238246)))) (q (q (q (w 0x34fc4d586bb0652 0x16ac1518e0f1796 0x1f8454c8a910c1a 0x21ec76a8a370f0a) (w 0x27f402f8a930fc6 0x24bc05d8a310246 0x9c4c78a3912e2 0x2ee51a89c50002)) (q (w 0x73a091c31714dd 0x108c0ba41258462 0x39c02b81a50d4e 0x15e08c80bb0202) (w 0x15c09a844b1459 0x31444e281510232 0x8dc09240578176 0x25c2092c6ff049a))) (q (q (w 0x26ac09281a31156 0x1d1c19a815f12a2 0x263c33080ef0036 0x271402b80bb004e) (w 0x6e0f98a39145a 0x7e41348a8b00e9 0x25c449780758546 0x271402b8027131e)) (q (w 0x12844fe801b146e 0x8846ed401b945a 0x2ec516801b0c3e 0x108c353401b83e6) (w 0x6c51a40278bc2 0x341c11e825e80af 0x88426440bb8d22 0x1d12095c237024b))))) (q (q (q (q (w 0x14e4763412f844a 0x4d43c28c86826b 0x55e3118dda826b 0x1e1409a865700d5) (w 0x4d610e815080d7 0x3e37282c9001d 0x5d63c281b10e8d 0x3a41cd832d0ac1)) (q (w 0x5fe1648e7e81d3 0x94423984710301 0x8741128d4b049e 0x376c35287448303) (w 0xf0c2e2818114c2 0x8745318785044a 0x240f4889c8303 0x61600085da8013))) (q (q (w 0x3620c3c4750391 0x36612484710dfe 0x720b3c52d02cd 0x72c0e881c304ce) (w 0x16ac3058de6832b 0x67632581388333 0x6ba0d2c1450ebd 0x8946a541af8436)) (q (w 0x6d6238812a8363 0x64e07281290325 0x128427288850075 0x263c4c889990df6) (w 0x62c12e41bb84a6 0x24c16a81f48317 0x62c56441bf89de 0x38a0aac15502d2)))) (q (q (q (w 0x138c0aa40e38336 0x1c44081415588e2 0x63412c41038e1e 0x62e3af81698ec2) (w 0xb6a059c0b305b5 0x71625b88b51426 0x72619f834505d1 0x73e23882490965)) (q (w 0x12d209bc13702a9 0x8220aac3a501f2 0x341a09ec13d0232 0x3c620b4c69102d2) (w 0x206440d8a911542 0x2ee32c80ba83ab 0x672003c2a3000d 0x1cec6d48d9d0686))) (q (q (w 0x149c2b38d991aca 0x2a8444688230ee2 0x67c0dd419d910e 0x2e1c10f81d70546) (w 0x1b320cfc1f90c1e 0x17c42f7867f1976 0x77637a8a911532 0x7a637d82210e11)) (q (w 0x70e0e181d104cd 0x28f40e8c6e900f5 0x7d64a98a4303e7 0x81e18983111435) (w 0x304409d81f50031 0x43c05b81090312 0x141428386e7018e 0x376421482670812))))))) (q (q (q (q (q (q (w 0x2de0e18475096a 0x24f43748b770151 0x31e49d891d126a 0x43403780111489) (w 0x445c880468023 0xcf41b988191522 0xa406381a90576 0x4600084b51bb2)) (q (w 0xc4c531802d14bd 0x466ec80010022 0xb604980f103ed 0x37e2023c0771239) (w 0x75440d816f1542 0x1be189833d13c6 0x99c217843104e9 0x12ac0ca8235038e))) (q (q (w 0xc945ef815d01fe 0x31e02089308127 0x31a086c74f1272 0x43e49c80c78002) (w 0x15a0cac0ef15bd 0xc51641c38006 0x7de27781c79262 0x82e49a80031395)) (q (w 0x4491421f9462 0x295c00089ca8447 0x93e0668a608473 0x752111c2231279) (w 0xc7c29385670ee2 0x24e4250893083ab 0x163c1e3819e84a3 0x2f44439813d0716)))) (q (q (q (w 0x2074410864317fe 0xa8c0b283b31036 0x1dc429381a3063e 0x4ec395861f09ae) (w 0x120cfc6eb00f6 0x6ec01f81ed1596 0x4ec39582c5033e 0x24f43758e0f00f6)) (q (w 0x248c49c861f0002 0x247449782511252 0x67e33281ba807f 0xfc49c87ad0121) (w 0xfe4918001127a 0x246759835b0b65 0x6ea0f6c1ed0375 0x8c47544251981a))) (q (q (w 0x39c33180268463 0x39e1268230804f 0x24c206dc77101b5 0x1d7a073c0e704fa) (w 0x195c3508ea90476 0x1d3c7078b2f0cce 0x24c2073c0e70e3e 0x24e411180e703d2)) (q (w 0x7a619981ba81cf 0x1b2111c23b1cf1 0xccc0a58749049a 0x8c619e8b5280db) (w 0x3dc1bf8d1f03e1 0x9b40dd40ad815a 0x936235812a83e3 0x9c20cac1950375))))) (q (q (q (q (w 0xb1455d42538dfe 0x273c001893884bb 0x6ea131ca3504bf 0x7ac0dd426d8662) (w 0x7960f281ba83d7 0x6ea137c3250375 0x19c40dd427184ee 0x1fe03f81ba84e7)) (q (w 0x8fa13ac2750375 0x914041423f848a 0x8d611a81ba8107 0x19da03ec07d0375) (w 0x9940dd4277848a 0x9e632f81ba84cb 0x6ea13dc2450cf1 0x2ce40dd427d855e))) (q (q (w 0xa0e5ef81ba84ff 0x2fc20dcc1b90375 0x23c40dd4285848a 0xa266b481ba850f) (w 0x6ea147c2450565 0x30bc0dd4295889a 0xa661bf81ba852f 0x6ea14ecde90375)) (q (w 0x121c0dd429f979e 0xa9e58381ba854b 0x6ea155caaf0375 0x23c0dd402b8056) (w 0x22e04581ba811f 0x6ea022c0450375 0x1f740dd407380e6 0x5de0bb81ba855b)))) (q (q (q (w 0x5a07fc0ff0375 0x80c0dd4017848a 0x85610a81ba8407 0x6ea0aec15d0375) (w 0x7f40dd4085810a 0x5d60ba81ba83fb 0x6ea030c0610375 0x52c0dd40bb8176)) (q (w 0x24e04981ba8297 0x6ea048c0910375 0x2b40dd406d80da 0x9bc11a8274815b) (w 0x74398842b085a 0x7636e84b103f6 0x8b407b821d0965 0x12e401e82da8377))) (q (q (w 0x3dc14c86e508ea 0x87413681bb045a 0xa7c07a800e807b 0x10452241bb82b6) (w 0x640008151049e 0xa4414581f0846b 0xa3414981f0848b 0x94a0f8c2450ec2)) (q (w 0x4ec498867f0e56 0x2a4454c80e109fe 0x5ac494819910f2 0x98c0ccc74f02ae) (w 0x75c0f6820b18c6 0x2474491847f046a 0x2743508084849f 0x24c411b825302da)))))) (q (q (q (q (q (w 0x1cac002824704fa 0x9344984085858a 0xaec389833d0426 0x5ac07a80850276) (w 0x11fc37b826302ae 0x24ec375891d1246 0x8d43a78ddb049e 0x24d47538262810b)) (q (w 0x11fc11a874f010a 0x694007408598c6 0x3544d1416d8dbe 0x3d409584cb0dba) (w 0x8dc37b8bad0376 0x6206ac221046a 0x61a042c0850006 0x1cac10a412b83d6))) (q (q (w 0x3c41438012834b 0xd7408382910516 0x1d940548ae90312 0x5b411b847119c6) (w 0x6d411b8145022e 0x1d3c6ed86f71482 0x21402b821d02e6 0x61c6ec4107846a)) (q (w 0x57439581a503ce 0x63c0ad8107058a 0x21402b821d0dee 0x9441114107846a) (w 0x22342f6867f0ebe 0x91c0a785ab0176 0x23fc4ff8a3d03f2 0x25cc002893113ba)))) (q (q (q (w 0x3d40a380d90dea 0x2ee39582c50c12 0x94c57480d70259 0xd64520823708e2) (w 0x2ec0ab806506b6 0x1bdc162872b011e 0x15c10e8ddb007a 0x6411a874f010a)) (q (w 0xe405e4065820e 0xf5c1e9809d15d2 0x29040da823708e2 0x8746ed86f702ae) (w 0x484052409d8e9e 0xa8417982f50c5e 0x22342f687df0552 0x53c2d588011796))) (q (q (w 0xaec19e80e100be 0x254c4ff8a3d03f2 0x25cc49889dd11fe 0x27407a80d90dea) (w 0x1d3c10e8ddb0c12 0x354520409d8e26 0x4ec038809d1d4e 0x8743a7810700ca)) (q (w 0x8d40428057007a 0x61c76d403d8032 0x19616c81eb03ca 0x642038c23b0365) (w 0xf40428057043a 0x39c0e1806c807b 0x1d3c01e878504d6 0x5cc131403d846a))))) (q (q (q (q (w 0x3a40ed808c80db 0x82c32586450332 0x2a8430f82f50e7a 0x98c3ef8a7b10f6) (w 0x182403680e11002 0x249446a874f1bb6 0x24ec29687130dd6 0xc19e82bb008e)) (q (w 0x9b448d8c6300ae 0xc340f4826f0276 0x8d402b8003007a 0x364520406d8032) (w 0x1d3c7538bad01ea 0x6404e86f7043a 0xc34136826f0276 0x64411a806d007a))) (q (q (w 0x1b401e81e9043a 0x2a41198cc0810b 0x5cc5208471039e 0xb3c16b8071010a) (w 0x1bdc01e806d043a 0x15d405a403d846a 0x383c222816d028a 0x56c0008ddb031e)) (q (w 0x9e4024406d8dbe 0x7a43c287490e8e 0x4707819314be 0x61c0f38e668093) (w 0x13bc0fd86e50dba 0x5e467882da810b 0x61c0f383bd03d6 0x383c37286dd08e2)))) (q (q (q (w 0x5e4520408d8002 0x2340fd84e5077a 0x2760008e0f010a 0x296163826f0349) (w 0xa644a9809712b5 0x1ba4529409d813a 0x25c093820f00f6 0x1ccc03781f4816b)) (q (w 0x2ee293813f0ee2 0x22c739802315a5 0x2ea011c1490282 0x24d203bc077016a) (w 0x8c03bc07703a2 0xf416381e5029a 0x27402480011c1e 0x1dc08080228117))) (q (q (w 0x7ca011c0011c1e 0x7ac0c381fb09ca 0xf404e802303da 0x7ca011c08b0092) (w 0x28c07c88bd0756 0x1b9416481fb09ca 0x12401e808b0046 0x10c55b4023813a)) (q (w 0x2204411887300b2 0x10e0d187711106 0x10c52986e90b9d 0xe2c09e8e3f021a) (w 0x11c26a870703ae 0x3fc25b81c50b52 0x79c373808503f6 0x23c052818703c6)))))))) (q (q (q (q (q (q (q (w 0xb14137815d0e56 0xf404e80230276 0x8e02480011c1e 0x24c03284e51481) (w 0x294c374807b0276 0x383c0c9818f027e 0x1ccc01e80230002 0x1f412240438092)) (q (w 0x139403680a300ca 0x2a41de82c9058a 0x23466080c3034e 0x33c414c85370a92) (w 0x383c0c9818f12b6 0x10e02180230002 0x7b40a484a902b5 0x4ea011c0230086))) (q (q (w 0x60c053404383ea 0x3d401085730066 0x8627286e1009a 0x52c26085350539) (w 0x7c18480428067 0x38740ea8a42803f 0x8c01e8953003e 0x74c2dd80f701e2)) (q (w 0x79c16b8033008e 0x7e36d80011c1e 0x81c0fc81dd0409 0xed40d4813b067a) (w 0x65c6da810f0126 0x7c04b8021009a 0x170416b80470066 0x3dc0f381e50b76)))) (q (q (q (w 0x8c23f803d01e2 0x470786e10db6 0x44156813a803f 0x13946da851304ce) (w 0x63412c80971646 0x12c0e5863b0ebe 0x4440f584010812 0xf414f817705b6)) (q (w 0x383c37086db0046 0x3002008c01f0002 0x175c0a3826707a6 0x350c38480970852) (w 0x867078b2309ca 0xce40c8a9101c1 0x290a024c9e312a5 0xce01980490ee2))) (q (q (w 0x149c0374049808e 0x11c4a98a430ee2 0x9bc09d804303da 0x7c008826d0042) (w 0x46011803d0002 0x52c030827f00a5 0x8c000801f0022 0x14d413c80548023)) (q (w 0x1c7c0a584c11c72 0x391c051401f83d2 0x99c14c802b030e 0x383c00f8011007a) (w 0x1ca456940218002 0x99c13680208097 0x12c00f803d085e 0x860008e0f0022))))) (q (q (q (q (w 0x15423886330315 0x4c05740538dce 0x14e02987271d72 0x9bc02cc26d0085) (w 0x84215812704e6 0x7c008804b00a6 0x18601e80011c1e 0x1960bb812b05b5)) (q (w 0x80c036c0f70085 0x9cc36e806503ce 0x14c010842b024e 0x383c00f80110096) (w 0x186030803d0002 0x1b9c45a872b00d9 0x9cc215812700c2 0x7c01e802100a6))) (q (q (w 0x470780110096 0x6a414d800c8043 0x2e7c218810f04e2 0x36d4021804d01ea) (w 0x1cac09d8023007a 0x3ae414a81e501ee 0x383c07c80a3008e 0xca006c0f10002)) (q (w 0x3dc023800d012e 0x1cac09d8023007a 0x25405f8072801b 0x58c0b0817b036e) (w 0x1394021854900fe 0x7ac05180131192 0x3414f817705b6 0x84025801f007a)))) (q (q (q (w 0x44373872b0e4e 0x12d2006c0011c1e 0x2c8c27282670852 0x1b9c39580428027) (w 0x12c006826d0026 0x4707801f0022 0x7b40434013807a 0x10e024813a8067)) (q (w 0x3401982d70025 0x4402586e70e4e 0x3601080011c1e 0x9bc0ae8203030d) (w 0x3dc03240138dba 0x7b4037402184da 0x126021803c8067 0x3423880130042))) (q (q (w 0x44025801f0046 0xf2006c0011c1e 0x4600682c500b2 0xa94085805b0ec5) (w 0x440f88043015a 0xf445e83ab006e 0x3e416286df0046 0x470780a303d6)) (q (w 0x139400682c70592 0x2c0b48a408023 0x4402485370a92 0x1b7c011803d09ca) (w 0x470780a3058a 0x4600682c70592 0xa243518c090371 0xeac01b814703e2)))))) (q (q (q (q (q (w 0x1c2425a8155059e 0xb1436f80230022 0x1b9405181eb01f2 0xb1c16480011c1e) (w 0x9e40054011801a 0x52c2608e390a6a 0xb24051801103d2 0x5d4006c00d058e)) (q (w 0x2912008c1e90002 0x4e006800108e2 0x37416d829f1db5 0x38409b8a0b1b72) (w 0x206440e8a910f72 0xf41188a451562 0xc4c009897f127a 0x4006801114c6))) (q (q (w 0x3c415680b6803f 0x7b40f2805103f6 0x24f401e80111c1e 0x574009800d0002) (w 0x80c396801c8043 0x32c07f80931092 0x7c09d815d0042 0x340008011007a)) (q (w 0xed44068b8c803b 0x17c007881d0472 0x2ac41c583ab09ba 0x8c425a8a0b148a) (w 0x4ec07c81550626 0xb1c16482c51092 0x3e000897f127a 0xa7c76d83a5016d)))) (q (q (q (w 0x1b9c0f38d4305b6 0x740fd85370a0a 0x445318013001e 0xf40008e0f001a) (w 0xa5c19d81d4803f 0x8e2010c72f042a 0x4ec03d806f0dd2 0xa644af85270042)) (q (w 0x3c00e801f03ca 0x4453187711c1e 0x4009897f007a 0x1394522400f801a) (w 0x3e000800d001e 0x1ec374803314ad 0x149c3b8800112fe 0x9b409d895f007a))) (q (q (w 0x44531800f04de 0x3600c8001001a 0x1ec48d400f82a2 0x4ec1368003007a) (w 0xc0f4893b04de 0xa9c49c40118dda 0x44001893b030a 0x39402289308027)) (q (w 0xc2406082650d62 0x25413e81310122 0xa0c01580050146 0x470782c50e56) (w 0xc00881770b8a 0x76007800d04c6 0x24a41ea80eb0d5d 0x5ac08c80e51046))))) (q (q (q (q (w 0x2ddc462805d02f2 0xcf418980db0e26 0x23543b885210dda 0x1aba00fc003124a) (w 0x188c23081ab0102 0x8e10b80d28043 0x21bc38783731aca 0x225c02e871d1036)) (q (w 0x8449484d70722 0x9f40d1831f033a 0x140eb891b0142 0xb143958283003a) (w 0x2494131801f0276 0x4707800d11aa 0x44376800f0006 0xf400987710a42))) (q (q (w 0x3c001891c801f 0x3402b400f8032 0xfc48d400f801e 0x4e0e180119276) (w 0xa7c37182ab04c5 0x3401e801304da 0x7a40ca40138032 0x3410f81ed0026)) (q (w 0x8c2b3400f801e 0x206c400886f0392 0x34436486bd0e1e 0x24a426b805d02ce) (w 0x14050827d0042 0x1ec0ce813b0e56 0xb5c1698011126a 0x24ec3b886eb063e)))) (q (q (q (w 0x249446a815101ba 0xf448d81a30a46 0x47078939123a 0x15c001800f00f2) (w 0x1e141534005801a 0xc49c800503d2 0x6400680570002 0x1d3c10d8156800b)) (q (w 0x199c32b8054801b 0x9ac0978071059e 0x39c0018057043a 0x3e37b80190e3e) (w 0x3d475385dd1485 0xc02b8193043a 0x1bdc00c874f1276 0x19345ed400f801e))) (q (q (w 0x3a9c51e81df0dd2 0x1d3c0c9821d0082 0x6402382a30dee 0x87c0ef81988027) (w 0x11c002874f1d4e 0x318c00c801b0006 0x64009801b0006 0x27f2007c00f000a)) (q (w 0x3a009c9290006 0x1d3c0ab400d801a 0x6427581f6801f 0x36c497400f801e) (w 0xc51b401d9276 0xcf4776401f9276 0x48c46288230043 0x11c10f8b210c9a))))))) (q (q (q (q (q (q (w 0x863b880208047 0x52015cdd7152d 0x98432b86670ae6 0x3940b5813d02b2) (w 0x1c7c007800d0032 0x11c2c3802a8067 0x1400d830f0006 0x6419e82bb0066)) (q (w 0x68c455402b801a 0x13c106804712a6 0x3c0068019000a 0xae3a7802b0082) (w 0xf6015815f0275 0x11c37683910791 0xac09d81fd0036 0x6400780130c16))) (q (q (w 0x6e019803d043e 0x38e429a86570029 0x6c38f84c10e8e 0xac09d83290032) (w 0xae06380188037 0x290c002807513fd 0x1bdc0158193008e 0x6c007800d0032)) (q (w 0x52015c74f0082 0x146838023004e 0x112c0bc80630226 0x4ec0b582610132) (w 0x7c3b8800f0dee 0x64006801b0056 0x18c38440238232 0x1bdc072800f02f2)))) (q (q (q (w 0x8e011872b02b2 0x9e01581c70031 0x190c0cf8d6b043d 0x1ca42b98e5c8067) (w 0x1954411801506e2 0xa8c10f88c50cc6 0x1bdc0198d6b0e76 0x8c3b8800f0026)) (q (w 0xac00f800d0a42 0xc48e80270036 0x12013c6430032 0x32cc12e4033863a) (w 0x84656813b03f2 0x246c10f861f00d2 0x1fac3a081651daa 0x1dc446288bf1046))) (q (q (w 0x183c00282a3004e 0x2474011800f0026 0xac00f80330006 0x3e00c800d0036) (w 0x1a4412e80170011 0x441048cad064e 0xb1410f861f00d2 0x1cec09d870b0c9a)) (q (w 0x1bdc007801d0e72 0x1401386eb0ee2 0x7c01985210006 0x64006801b0056) (w 0x3a9a004c02b00ae 0x240008151043a 0x7e4003400d8032 0x6411c800112fe))))) (q (q (q (q (w 0x62003c00d0012 0x1c004816b026a 0x6046cb8a0a800f 0x8e400081511c1e) (w 0x2400680070032 0x128401d4007800a 0x3dc57780b8801b 0x11c4531893d000a)) (q (w 0x5440008a4509ca 0x24000806b12fe 0x1332007c0070032 0x11c42728b23045e) (w 0x21cc5ee80fd148a 0x282c41084dd00be 0xa8c18e81bf04d2 0x8e400280f712fe))) (q (q (w 0x1ac5318771001e 0x24f40d48e0f02a2 0x1c00c80090002 0x8640ec80f2801f) (w 0x2f740a1811f0686 0x137402f81a101c6 0x2084151858d0352 0x2f443dc88191522)) (q (w 0x206c5508b67103a 0x1dc418d852704d2 0x6fc16c802c8023 0x193411c80111416) (w 0x206c550873b0c86 0x27d4293877104d2 0x4600080050636 0x298c01a800d1489)))) (q (q (q (w 0x1c49e81510022 0x64000800f12be 0x64000897f0012 0xc8404440078012) (w 0x256a004c1df0c9a 0xd1409c400d800e 0x3e402887aa801f 0xb1c735401181e2)) (q (w 0x5e0038a608027 0x380200dc22d0019 0x5a00ec47109c6 0x7e4b28001008e) (w 0x422010c0f70019 0x8e0be8039039e 0x1902013c60f140d 0x4543a3402b8136))) (q (q (w 0xce11b8016805b 0x24e201ac00713d9 0x1c4874039800e 0x281c02f80ce8077) (w 0x15c739802914a6 0x281a014c38b0006 0x22a4094403d800e 0x10637280b2807f)) (q (w 0x37a021c60d0791 0x138c56c40458c1e 0x12637f8016808f 0x5a025c727002d) (w 0x1a6400b404d8e52 0x1460a98016809f 0x5a029c23d002d 0x1d8c00b40558ec2)))))) (q (q (q (q (q (w 0x5e3af801680b3 0x3202dc3350019 0x8ac006405d8a96 0x18609f8082801b) (w 0x11c470780330249 0x1961258b0280c7 0x12401980470381 0x192023c4710492)) (q (w 0xac08e4065843a 0xae11380510096 0x1a636f82cf0e91 0x28f2035c00714bd) (w 0x7c591821d0172 0x1ac00180570022 0x38cc1c586e51b4e 0x15c00888bd0146))) (q (q (w 0x1a416482c70006 0x73401e4069800a 0x1a411281a9003e 0xb1409d800300ae) (w 0x1b4277815480db 0xb1c16480a30dca 0x294a036c00300ae 0x7bc3d8406f800e)) (q (w 0x14036806f0756 0x15c2a385350016 0xb1c16480a30006 0x1c1c25a406d80d2) (w 0x1b8c1d581ef0bca 0xc02b80110dca 0x1c616382c90146 0x1c00f80ab14bd)))) (q (q (q (w 0xb1409d807100de 0xa4402a407180da 0x1b7c36c823f050a 0x312039c2c7058a) (w 0x12d401b8031051e 0x90c0298229013e 0x1c00886e50482 0xc02b82c90146)) (q (w 0xb1c034800100e2 0xb4403381468063 0x18410e8ddb02aa 0x13c018805914ee) (w 0x1b8c039864100a2 0x4437286df0db2 0x92c00580070036 0x15c11982c90146))) (q (q (w 0x1a400080710006 0x12d2018c2c5058e 0x18cc1d580170452 0x2c00380310402) (w 0x1b64038824b0466 0x15c00886e50dbe 0xb1c16480a30006 0x14036800100d2)) (q (w 0x2e19d80548003 0x6c401183d704ad 0x11c0318033044a 0xb200bc78508e2) (w 0x16c3a440239b22 0x363c2800d005b 0x10c09983bd0055 0x2d1c25c838b0052))))) (q (q (q (q (w 0xe410e80651bb6 0x15c00d8021039e 0x34002820104be 0x1c03780190dd2) (w 0x3600f800d00d6 0x6e02b80030071 0xa0400740298032 0x954323851d06de)) (q (w 0x21ec004881d1512 0x1f8c5e8838f0fea 0xf402f8a93019e 0x87438481af0c12) (w 0x66c01d8035063e 0x1ba415181df17b6 0x19345ed82270c9a 0x1ba400281df0546))) (q (q (w 0x6403780290072 0x12c00a4009801a 0x5c520400d809a 0x383c10e870914be) (w 0x7c0148009000e 0x38dc31982768013 0x941ce400f8e8e 0x40c12d81051052)) (q (w 0x206c29287f510f6 0x2e43628d41006a 0x77c326831d04d2 0x1ba400288130546) (w 0x1dc40d4800300de 0x1ac01c80190012 0x1740144015803e 0xfa00bc785005a)))) (q (q (q (w 0x290422281ff022e 0xdba012c007031e 0xca440e800f0016 0x22ac5c4813b17a2) (w 0x240d48001004a 0x1e1400281df0546 0xc6c707800700de 0xc02b8017000a)) (q (w 0x7c01c80150032 0x3240764003819a 0x2e2e280028013 0xa007c6210005) (w 0x177c00140158756 0x961d48002802f 0xa014c1ef0005 0x23d4001402b8bca))) (q (q (w 0xbe0178002805b 0xa018c1490005 0x5bc00140338282 0xee0808002806f) (w 0xa021c2110005 0x1040014047837e 0x4e00980028083 0xa00ec01d0005)) (q (w 0x2c01140039b06 0x54014802a8017 0x5fc00981e0802b 0x3408d83bd08e2) (w 0xdc012827b0c66 0xec00a80070062 0x1400c80cd031e 0x6b2006cc510066))))))))) (q (q (q (q (w 0xcc01d800d007e 0x4c0b8400d98a2 0x3bc384803f0086 0xec0198c51001a) (w 0x102006c00704c6 0x138c6ac401388ea 0x11c4016801d0092 0x4c00b84b6802b)) (q (w 0x8402e82db0e96 0x112009c05b01de 0x9a45ee881d17a2 0xa8c18d81a90ee2) (w 0x3402f8019000a 0x2f740de8008802f 0xd401e805f1b72 0x6a43dc8ca7063a))) (q (q (w 0x9a440e8bd1174a 0x36d423f80050032 0x9c00280b10026 0x11c00c8001003e) (w 0x1ac00680070042 0x600c80010026 0x334017801501f5 0x9a441087710352)) (q (w 0x340028019003e 0x2400b803c8013 0x600f8001006a 0x11c00780030021) (w 0x22ac09d40038032 0x297c077800b0652 0x7c00380050032 0x400c81a9001a)))) (q (w 0x1374001803c8003 0x6400d80390002 0x3d40318a408003 0xc0038001019a) (w 0xc801b001a 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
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
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h43 h56 h90 h92 h124 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u124 (R u92 (R u90 Z1433 90) 92) 124)
  have u84 := (R u124 (R u92 (R u90 Z1435 90) 92) 124)
  have u76 := (R u124 (R u92 (R u90 Z1436 90) 92) 124)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462740 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3574,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z964 u84 84) u91 91),Z4107,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,(R u101 Z1892 101),Z2643⟩,⟨⟨(R Z296 u69 69),Z3782,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1143 7),Z2118,Z2817⟩,⟨⟨(R u27 Z499 27),(R Z3924 u43 43),(R u27 Z499 27),(R u27 Z499 27)⟩,Z1494,(R u101 Z2304 101),(R u121 Z3039 121)⟩,⟨⟨(R u71 Z740 71),Z4001,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u37 (R u1 Z1678 1) 37),Z2437,Z3327⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z996 u28 28),(R Z4124 u56 56),(R Z996 u28 28),(R Z996 u28 28)⟩,Z1931,(R u124 Z2687 124)⟩,⟨⟨Z334,Z3824,Z334,Z334⟩,Z1187,Z2144,Z2886⟩,⟨⟨Z602,(R Z3944 u76 76),Z602,Z602⟩,Z1520,Z2341,(R u121 Z3136 121)⟩,⟨⟨Z773,Z4051,Z773,Z773⟩,Z1749,(R Z2484 u128 128),Z3388⟩⟩,⟨⟨⟨Z88,Z3665,Z88,Z88⟩,⟨(R Z1072 u69 69),(R (R Z4143 u43 43) u56 56),(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u101 (R u71 Z1997 71) 101),Z2748⟩,⟨⟨(R u71 Z369 71),Z3877,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u57 Z1253 57),Z2203,(R u57 Z2921 57)⟩,⟨⟨Z659,Z3961,Z659,Z659⟩,Z1557,Z2369,Z3193⟩,⟨⟨(R u1 Z821 1),(R Z4068 u96 96),(R u1 Z821 1),(R u1 Z821 1)⟩,Z1817,(R u121 Z2532 121),Z3443⟩⟩,⟨⟨⟨Z164,Z3739,Z164,Z164⟩,⟨Z1106,(R Z4164 u56 56),Z1106,Z1106⟩,Z2056,Z2790⟩,⟨⟨Z447,Z3901,Z447,Z447⟩,(R u27 Z1358 27),Z2250,(R u121 Z2942 121)⟩,⟨⟨Z703,(R Z3980 u84 84),Z703,Z703⟩,Z1608,(R Z2404 u43 43),(R Z3259 u128 128)⟩,⟨⟨Z880,Z4089,Z880,Z880⟩,Z1867,(R Z2588 u122 122),Z3508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3579,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z974,Z4112,Z974,Z974⟩,(R u101 Z1901 101),Z2647⟩,⟨⟨(R u7 Z306 7),Z3787,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1161 71),Z2124,(R Z2829 u56 56)⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z3928,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,Z1498,(R u101 Z2313 101),(R (R u124 (R Z3099 u122 122) 124) u128 128)⟩,⟨⟨(R u71 Z748 71),Z4005,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u101 (R u65 Z1704 65) 101),Z2458,Z3337⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3635,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1027,Z4130,Z1027,Z1027⟩,(R u101 Z1936 101),(R u37 Z2706 37)⟩,⟨⟨(R u7 Z339 7),Z3835,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1199,Z2154,(R Z2907 u128 128)⟩,⟨⟨(R Z621 u5 5),(R Z3948 u76 76),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u90 Z1533 90),Z2346,(R u121 Z3143 121)⟩,⟨⟨Z777,Z4055,Z777,Z777⟩,Z1755,Z2488,Z3401⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3677,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1083,Z4148,Z1083,Z1083⟩,Z2022,Z2762⟩,⟨⟨(R u1 Z389 1),Z3881,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u121 (R u90 Z1271 90) 121),Z2217,(R u57 Z2925 57)⟩,⟨⟨Z678,Z3967,Z678,Z678⟩,Z1562,Z2373,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u65 Z840 65),(R Z4072 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1840,Z2562,Z3451⟩⟩,⟨⟨⟨Z247,Z3756,Z247,Z247⟩,Z1118,Z2060,Z2794⟩,⟨⟨Z458,(R Z3909 u96 96),Z458,Z458⟩,(R (R u27 Z1364 27) u28 28),(R u124 Z2255 124),(R u57 Z2951 57)⟩,⟨⟨(R u7 Z710 7),(R Z3986 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1615,Z2411,Z3263⟩,⟨⟨(R u90 Z899 90),Z4093,(R u90 Z899 90),(R u90 Z899 90)⟩,(R u37 Z1873 37),(R Z2593 u122 122),Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3596,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z982,(R Z4116 u43 43),Z982,Z982⟩,(R u37 Z1907 37),Z2663⟩,⟨⟨(R u71 Z319 71),Z3806,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1169 71),Z2135,Z2834⟩,⟨⟨Z553,(R Z3932 u56 56),Z553,Z553⟩,Z1503,Z2325,(R u57 Z3111 57)⟩,⟨⟨Z759,(R Z4009 u43 43),Z759,Z759⟩,Z1726,Z2462,Z3351⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1047 u5 5),Z4134,(R Z1047 u5 5),(R Z1047 u5 5)⟩,(R u101 Z1940 101),Z2722⟩,⟨⟨(R u7 Z344 7),Z3854,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1229 u84 84) u96 96),(R Z2164 u122 122),(R Z2911 u128 128)⟩,⟨⟨Z631,(R (R Z3952 u43 43) u76 76),Z631,Z631⟩,(R u90 Z1543 90),Z2358,Z3155⟩,⟨⟨Z799,Z4059,Z799,Z799⟩,Z1762,(R u57 Z2499 57),Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3707,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1092,Z4153,Z1092,Z1092⟩,(R Z2034 u56 56),(R Z2776 u56 56)⟩,⟨⟨(R u65 Z415 65),Z3885,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u92 (R u90 Z1316 90) 92),Z2221,(R u57 Z2929 57)⟩,⟨⟨Z685,Z3971,Z685,Z685⟩,(R u27 Z1566 27),Z2377,Z3230⟩,⟨⟨(R u65 Z851 65),(R Z4077 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1846,Z2566,Z3463⟩⟩,⟨⟨⟨Z266,Z3760,Z266,Z266⟩,Z1125,(R u121 Z2093 121),Z2798⟩,⟨⟨(R u90 Z476 90),Z3914,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1468,(R u124 Z2266 124),(R u57 Z3010 57)⟩,⟨⟨(R u7 Z720 7),(R Z3990 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1628 u28 28),Z2418,Z3280⟩,⟨⟨(R Z913 u84 84),Z4099,(R Z913 u84 84),(R Z913 u84 84)⟩,(R u37 Z1879 37),Z2619,Z3525⟩⟩⟩,⟨⟨⟨⟨Z35,Z3614,Z35,Z35⟩,⟨(R Z991 u28 28),Z4120,(R Z991 u28 28),(R Z991 u28 28)⟩,(R u37 Z1911 37),(R u124 Z2678 124)⟩,⟨⟨(R u71 Z330 71),Z3820,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1175 71),Z2140,Z2847⟩,⟨⟨(R Z570 u28 28),Z3938,(R Z570 u28 28),(R Z570 u28 28)⟩,Z1510,Z2335,(R u57 Z3118 57)⟩,⟨⟨Z769,(R Z4013 u56 56),Z769,Z769⟩,Z1730,Z2468,Z3382⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3656,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1058,Z4139,Z1058,Z1058⟩,(R u37 (R u7 Z1971 7) 37),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z365 71),Z3873,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1235,(R Z2169 u122 122),(R u57 Z2917 57)⟩,⟨⟨(R Z647 u69 69),(R (R Z3956 u56 56) u76 76),(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1550 u96 96),Z2365,Z3181⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4064,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,(R Z1791 u43 43),(R u121 Z2519 121),Z3434⟩⟩,⟨⟨⟨Z157,Z3713,Z157,Z157⟩,⟨Z1101,(R Z4158 u56 56),Z1101,Z1101⟩,Z2051,Z2783⟩,⟨⟨(R u65 Z431 65),Z3897,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u92 (R u90 Z1328 90) 92),Z2236,(R u121 Z2938 121)⟩,⟨⟨Z696,Z3975,Z696,Z696⟩,Z1594,Z2381,Z3235⟩,⟨⟨Z865,Z4085,Z865,Z865⟩,Z1855,Z2579,Z3481⟩⟩,⟨⟨⟨Z287,Z3775,Z287,Z287⟩,Z1129,(R u121 Z2106 121),Z2803⟩,⟨⟨(R u90 Z486 90),Z3920,(R u90 Z486 90),(R u90 Z486 90)⟩,Z1476,(R u37 Z2291 37),(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z728,(R Z3994 u84 84),Z728,Z728⟩,Z1659,Z2432,Z3321⟩,⟨⟨(R u27 Z926 27),Z4103,(R u27 Z926 27),(R u27 Z926 27)⟩,(R u37 (R Z1888 u5 5) 37),Z2626,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3575,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z968 u84 84) u91 91),Z4108,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,(R u101 Z1895 101),Z2644⟩,⟨⟨(R Z297 u69 69),Z3783,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u7 Z1145 7),Z2119,Z2819⟩,⟨⟨(R Z515 u43 43),Z3925,(R Z515 u43 43),(R Z515 u43 43)⟩,Z1495,(R u101 Z2307 101),(R u124 (R u92 Z3087 92) 124)⟩,⟨⟨(R u71 Z742 71),(R Z4002 u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u101 (R u65 Z1692 65) 101),Z2444,Z3328⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R Z4125 u56 56),Z1023,Z1023⟩,(R u101 Z1932 101),(R u124 Z2690 124)⟩,⟨⟨(R u7 Z335 7),Z3825,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1193,Z2145,Z2892⟩,⟨⟨Z605,(R (R Z3945 u76 76) u96 96),Z605,Z605⟩,(R Z1525 u26 26),Z2342,(R u121 Z3137 121)⟩,⟨⟨Z774,Z4052,Z774,Z774⟩,Z1752,(R Z2485 u128 128),Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3666,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1075 u69 69),(R Z4145 u43 43),(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u101 (R u71 Z1999 71) 101),Z2753⟩,⟨⟨(R u71 Z370 71),Z3878,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1254 57),Z2205,(R u57 Z2922 57)⟩,⟨⟨Z664,Z3964,Z664,Z664⟩,(R u27 Z1558 27),Z2370,Z3204⟩,⟨⟨(R u1 Z823 1),(R Z4069 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1818,Z2537,Z3445⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3752,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1108,Z4167,Z1108,Z1108⟩,Z2057,Z2791⟩,⟨⟨Z451,Z3902,Z451,Z451⟩,(R u27 Z1360 27),Z2251,(R u121 Z2943 121)⟩,⟨⟨Z704,(R Z3983 u84 84),Z704,Z704⟩,Z1609,(R Z2407 u43 43),(R Z3260 u128 128)⟩,⟨⟨Z883,Z4090,Z883,Z883⟩,Z1868,(R Z2589 u122 122),Z3509⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z976,Z4113,Z976,Z976⟩,(R u101 (R Z1904 u69 69) 101),Z2650⟩,⟨⟨(R u7 Z315 7),Z3789,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1163 71),Z2126,(R Z2830 u56 56)⟩,⟨⟨Z547,Z3929,Z547,Z547⟩,Z1499,(R u101 Z2317 101),Z3105⟩,⟨⟨(R u71 Z749 71),Z4006,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1712,Z2459,Z3338⟩⟩,⟨⟨⟨Z61,Z3641,Z61,Z61⟩,⟨Z1028,Z4131,Z1028,Z1028⟩,(R u101 Z1937 101),(R u37 Z2710 37)⟩,⟨⟨(R u7 Z340 7),Z3837,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1205 u56 56),Z2156,Z2908⟩,⟨⟨(R Z625 u5 5),(R Z3949 u76 76),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1534,Z2347,(R u121 Z3144 121)⟩,⟨⟨Z778,Z4056,Z778,Z778⟩,Z1758,(R u57 Z2490 57),Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3689,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1087,(R Z4149 u56 56),Z1087,Z1087⟩,Z2026,Z2770⟩,⟨⟨(R u1 Z392 1),Z3882,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u121 Z1279 121),Z2218,(R u57 Z2926 57)⟩,⟨⟨Z679,Z3968,Z679,Z679⟩,Z1563,Z2374,(R Z3209 u122 122)⟩,⟨⟨(R u65 Z843 65),(R Z4073 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1842,Z2563,Z3452⟩⟩,⟨⟨⟨Z259,Z3757,Z259,Z259⟩,Z1121,Z2064,Z2795⟩,⟨⟨(R Z461 u26 26),(R Z3910 u96 96),(R Z461 u26 26),(R Z461 u26 26)⟩,(R (R u27 Z1365 27) u28 28),(R u124 Z2257 124),(R u57 Z2952 57)⟩,⟨⟨(R u7 Z714 7),(R Z3987 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1616,Z2412,Z3267⟩,⟨⟨(R u90 Z907 90),Z4094,(R u90 Z907 90),(R u90 Z907 90)⟩,(R u37 Z1874 37),Z2594,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3599,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z983,(R Z4117 u43 43),Z983,Z983⟩,(R u37 Z1908 37),(R (R Z2668 u56 56) u60 60)⟩,⟨⟨(R u71 Z320 71),Z3813,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1171 71),Z2136,Z2837⟩,⟨⟨Z555,Z3935,Z555,Z555⟩,Z1504,Z2329,(R u57 Z3112 57)⟩,⟨⟨Z764,Z4010,Z764,Z764⟩,Z1727,Z2463,Z3359⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3652,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1051,Z4135,Z1051,Z1051⟩,(R u101 Z1941 101),(R u101 Z2729 101)⟩,⟨⟨Z360,Z3861,Z360,Z360⟩,(R (R Z1230 u84 84) u96 96),(R Z2166 u122 122),(R u57 Z2914 57)⟩,⟨⟨Z632,(R Z3953 u76 76),Z632,Z632⟩,(R u90 Z1544 90),Z2359,Z3158⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z4060,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,Z1763,(R u57 Z2503 57),Z3430⟩⟩,⟨⟨⟨Z141,Z3708,Z141,Z141⟩,⟨Z1097,(R Z4154 u56 56),Z1097,Z1097⟩,(R Z2035 u56 56),(R Z2777 u56 56)⟩,⟨⟨(R u65 Z418 65),Z3886,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u92 (R u90 Z1317 90) 92),Z2222,(R u121 Z2935 121)⟩,⟨⟨Z688,(R Z3972 u43 43),Z688,Z688⟩,Z1569,Z2378,Z3232⟩,⟨⟨(R u65 Z856 65),(R Z4078 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1847,Z2567,Z3469⟩⟩,⟨⟨⟨Z267,Z3762,Z267,Z267⟩,Z1126,(R u121 Z2096 121),Z2799⟩,⟨⟨(R u90 Z483 90),Z3915,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1469,(R Z2271 u76 76),(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u7 Z722 7),(R (R Z3991 u43 43) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1629 u28 28),Z2420,Z3317⟩,⟨⟨Z917,Z4100,Z917,Z917⟩,(R u37 Z1880 37),Z2620,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3615,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z992 u28 28),Z4121,(R Z992 u28 28),(R Z992 u28 28)⟩,(R u37 Z1912 37),Z2679⟩,⟨⟨(R u71 Z331 71),Z3821,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1182,Z2141,Z2850⟩,⟨⟨(R Z571 u28 28),(R Z3939 u76 76),(R Z571 u28 28),(R Z571 u28 28)⟩,Z1514,Z2336,(R u57 Z3123 57)⟩,⟨⟨Z770,Z4015,Z770,Z770⟩,Z1732,Z2472,Z3384⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3660,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1060,(R Z4140 u43 43),Z1060,Z1060⟩,(R u37 (R u7 Z1973 7) 37),(R u101 Z2738 101)⟩,⟨⟨(R u71 Z366 71),Z3874,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 (R u27 Z1248 27) 57),Z2197,(R u57 Z2918 57)⟩,⟨⟨(R Z649 u69 69),(R Z3958 u76 76),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1553,Z2366,Z3182⟩,⟨⟨Z811,(R Z4065 u96 96),Z811,Z811⟩,Z1799,(R u121 Z2523 121),Z3436⟩⟩,⟨⟨⟨Z158,Z3715,Z158,Z158⟩,⟨Z1102,Z4160,Z1102,Z1102⟩,Z2053,Z2784⟩,⟨⟨Z436,Z3898,Z436,Z436⟩,(R (R u90 Z1339 90) u122 122),Z2238,(R u121 Z2939 121)⟩,⟨⟨Z699,(R Z3976 u56 56),Z699,Z699⟩,Z1595,Z2382,Z3236⟩,⟨⟨Z868,Z4086,Z868,Z868⟩,Z1864,Z2580,Z3483⟩⟩,⟨⟨⟨Z289,Z3776,Z289,Z289⟩,(R u7 Z1135 7),(R u121 Z2109 121),Z2804⟩,⟨⟨(R Z488 u76 76),Z3921,(R Z488 u76 76),(R Z488 u76 76)⟩,Z1483,(R u37 Z2294 37),(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u71 Z733 71),(R (R Z3995 u56 56) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u37 (R u1 Z1666 1) 37),Z2434,Z3322⟩,⟨⟨(R u27 Z928 27),Z4104,(R u27 Z928 27),(R u27 Z928 27)⟩,(R u101 Z1889 101),Z2636,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3577,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z971,Z4109,Z971,Z971⟩,(R u101 Z1898 101),Z2645⟩,⟨⟨(R u7 Z303 7),Z3784,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u7 Z1148 7),Z2121,Z2821⟩,⟨⟨Z532,Z3926,Z532,Z532⟩,Z1496,(R u101 Z2310 101),(R u124 (R u92 Z3088 92) 124)⟩,⟨⟨(R u71 Z745 71),Z4003,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u101 (R u65 Z1698 65) 101),Z2455,Z3333⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1024,Z4128,Z1024,Z1024⟩,(R u101 Z1933 101),(R Z2696 u84 84)⟩,⟨⟨(R u7 Z337 7),Z3830,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1194,Z2150,Z2897⟩,⟨⟨Z609,(R Z3946 u76 76),Z609,Z609⟩,(R u90 Z1531 90),Z2343,(R u121 Z3138 121)⟩,⟨⟨Z775,Z4053,Z775,Z775⟩,Z1753,(R Z2486 u128 128),Z3395⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3668,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R Z4146 u43 43),Z1076,Z1076⟩,(R u101 (R u71 Z2000 71) 101),Z2758⟩,⟨⟨Z386,Z3879,Z386,Z386⟩,(R u121 (R u90 Z1268 90) 121),Z2207,(R u57 Z2923 57)⟩,⟨⟨Z671,(R Z3965 u96 96),Z671,Z671⟩,(R u27 Z1559 27),Z2371,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u1 Z830 1),(R Z4070 u96 96),(R u1 Z830 1),(R u1 Z830 1)⟩,Z1830,Z2541,Z3446⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3753,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,Z1109,Z2058,Z2792⟩,⟨⟨Z453,Z3907,Z453,Z453⟩,(R (R u27 Z1362 27) u28 28),(R u124 Z2252 124),(R u121 Z2944 121)⟩,⟨⟨Z705,(R (R Z3984 u84 84) u96 96),Z705,Z705⟩,Z1610,(R Z2408 u43 43),(R Z3261 u128 128)⟩,⟨⟨(R u90 Z895 90),Z4091,(R u90 Z895 90),(R u90 Z895 90)⟩,Z1869,(R Z2591 u122 122),Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z977,Z4114,Z977,Z977⟩,Z1905,Z2651⟩,⟨⟨(R u7 Z316 7),Z3792,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1165 71),Z2130,(R Z2831 u56 56)⟩,⟨⟨Z548,Z3930,Z548,Z548⟩,Z1500,(R u101 Z2320 101),(R u57 Z3106 57)⟩,⟨⟨(R u71 Z751 71),Z4007,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1723,Z2460,Z3339⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1032,(R Z4132 u43 43),Z1032,Z1032⟩,(R u101 Z1938 101),(R u37 Z2712 37)⟩,⟨⟨(R u7 Z341 7),Z3840,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1212,Z2158,(R Z2909 u128 128)⟩,⟨⟨Z626,(R Z3950 u76 76),Z626,Z626⟩,Z1535,Z2348,(R u121 Z3149 121)⟩,⟨⟨Z780,(R Z4057 u43 43),Z780,Z780⟩,Z1760,(R u57 Z2493 57),Z3417⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3690,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,Z4151,Z1088,Z1088⟩,Z2029,Z2771⟩,⟨⟨(R u1 Z398 1),Z3883,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u121 Z1280 121),Z2219,(R u57 Z2927 57)⟩,⟨⟨Z680,Z3969,Z680,Z680⟩,(R u27 Z1564 27),Z2375,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u65 Z847 65),(R Z4074 u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1843,Z2564,Z3454⟩⟩,⟨⟨⟨Z261,Z3758,Z261,Z261⟩,Z1123,(R u57 Z2070 57),Z2796⟩,⟨⟨(R Z465 u26 26),Z3912,(R Z465 u26 26),(R Z465 u26 26)⟩,(R (R u27 Z1366 27) u28 28),(R u124 Z2261 124),(R u57 Z2954 57)⟩,⟨⟨(R u7 Z716 7),(R Z3988 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1626,Z2414,Z3268⟩,⟨⟨(R u90 Z908 90),(R Z4095 u56 56),(R u90 Z908 90),(R u90 Z908 90)⟩,(R u37 Z1875 37),Z2616,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3602,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z986,Z4118,Z986,Z986⟩,(R u37 Z1909 37),Z2674⟩,⟨⟨(R u71 Z321 71),Z3816,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1172 71),Z2138,Z2841⟩,⟨⟨(R Z567 u28 28),Z3936,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1508,Z2330,(R u57 Z3116 57)⟩,⟨⟨Z765,Z4011,Z765,Z765⟩,Z1728,Z2465,Z3372⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3653,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1054,(R Z4136 u56 56),Z1054,Z1054⟩,Z1957,(R u101 Z2732 101)⟩,⟨⟨(R u71 Z362 71),Z3866,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1233 u84 84) u96 96),(R Z2167 u122 122),(R u57 Z2915 57)⟩,⟨⟨Z635,(R Z3954 u76 76),Z635,Z635⟩,(R u90 Z1545 90),Z2361,Z3179⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z4061 u56 56),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,Z1765,(R u57 Z2506 57),Z3432⟩⟩,⟨⟨⟨Z155,Z3710,Z155,Z155⟩,⟨Z1098,Z4156,Z1098,Z1098⟩,(R Z2036 u56 56),Z2780⟩,⟨⟨(R u65 Z422 65),(R Z3895 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u92 (R u90 Z1325 90) 92),Z2223,(R u121 Z2936 121)⟩,⟨⟨Z689,Z3973,Z689,Z689⟩,(R u27 Z1571 27),Z2379,Z3233⟩,⟨⟨Z859,Z4079,Z859,Z859⟩,Z1849,Z2568,Z3477⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3763,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1127,(R u121 Z2100 121),Z2801⟩,⟨⟨Z484,Z3916,Z484,Z484⟩,Z1470,(R u37 Z2278 37),(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u7 Z723 7),(R Z3992 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1631 u28 28),Z2427,Z3318⟩,⟨⟨(R u27 Z919 27),Z4101,(R u27 Z919 27),(R u27 Z919 27)⟩,(R u37 Z1882 37),Z2621,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3616,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z994 u28 28),Z4122,(R Z994 u28 28),(R Z994 u28 28)⟩,(R u37 Z1913 37),(R u124 Z2681 124)⟩,⟨⟨(R u71 Z332 71),Z3822,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1183,Z2142,Z2855⟩,⟨⟨(R Z572 u28 28),(R (R Z3940 u76 76) u84 84),(R Z572 u28 28),(R Z572 u28 28)⟩,Z1515,Z2339,(R u57 Z3124 57)⟩,⟨⟨Z771,Z4016,Z771,Z771⟩,Z1734,Z2479,Z3385⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1067,(R Z4141 u43 43),Z1067,Z1067⟩,(R u37 (R u7 Z1974 7) 37),(R u101 Z2740 101)⟩,⟨⟨(R u71 Z367 71),Z3875,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 (R u27 Z1250 27) 57),Z2198,(R u57 Z2919 57)⟩,⟨⟨(R Z651 u69 69),(R Z3959 u76 76),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u27 Z1554 27),Z2367,Z3183⟩,⟨⟨(R u1 Z814 1),(R Z4066 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1813,(R u121 Z2525 121),Z3437⟩⟩,⟨⟨⟨Z159,Z3726,Z159,Z159⟩,⟨Z1103,Z4161,Z1103,Z1103⟩,Z2054,Z2786⟩,⟨⟨Z440,(R Z3899 u84 84),Z440,Z440⟩,(R u27 Z1353 27),Z2241,(R u121 Z2940 121)⟩,⟨⟨Z701,Z3978,Z701,Z701⟩,(R (R Z1600 u91 91) u96 96),Z2385,Z3257⟩,⟨⟨Z876,(R Z4087 u43 43),Z876,Z876⟩,Z1865,Z2583,Z3485⟩⟩,⟨⟨⟨Z290,Z3778,Z290,Z290⟩,(R u7 Z1137 7),Z2112,Z2805⟩,⟨⟨Z493,Z3922,Z493,Z493⟩,Z1487,(R u37 Z2296 37),(R u121 Z3036 121)⟩,⟨⟨(R u71 Z736 71),(R Z3997 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u37 (R u1 Z1672 1) 37),Z2435,Z3323⟩,⟨⟨(R u27 Z932 27),Z4105,(R u27 Z932 27),(R u27 Z932 27)⟩,(R u101 Z1890 101),Z2641,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3578,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z973,(R Z4110 u56 56),Z973,Z973⟩,(R u101 Z1899 101),Z2646⟩,⟨⟨(R u7 Z304 7),Z3786,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1158 71),Z2122,Z2824⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z3927,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,Z1497,(R u101 Z2311 101),(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨(R u71 Z746 71),Z4004,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u101 (R u65 Z1703 65) 101),Z2456,Z3335⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1025,Z4129,Z1025,Z1025⟩,(R u101 Z1934 101),(R u37 Z2703 37)⟩,⟨⟨(R u7 Z338 7),Z3833,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1196,Z2152,(R Z2906 u128 128)⟩,⟨⟨(R Z620 u5 5),(R Z3947 u76 76),(R Z620 u5 5),(R Z620 u5 5)⟩,(R u90 Z1532 90),Z2345,(R u121 Z3142 121)⟩,⟨⟨Z776,Z4054,Z776,Z776⟩,Z1754,(R Z2487 u128 128),Z3397⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3670,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,Z4147,Z1079,Z1079⟩,Z2011,Z2760⟩,⟨⟨Z387,Z3880,Z387,Z387⟩,(R u121 (R u90 Z1270 90) 121),Z2214,(R u57 Z2924 57)⟩,⟨⟨Z675,Z3966,Z675,Z675⟩,(R u27 Z1560 27),Z2372,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z833,(R (R Z4071 u43 43) u96 96),Z833,Z833⟩,Z1831,Z2560,Z3449⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3754,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,Z1112,Z2059,Z2793⟩,⟨⟨Z455,Z3908,Z455,Z455⟩,(R (R u27 Z1363 27) u28 28),Z2254,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u7 Z707 7),(R Z3985 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1614,Z2409,(R Z3262 u128 128)⟩,⟨⟨Z897,Z4092,Z897,Z897⟩,Z1870,(R Z2592 u122 122),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z980,Z4115,Z980,Z980⟩,(R u37 Z1906 37),Z2657⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3794,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1167 71),Z2132,Z2833⟩,⟨⟨Z550,(R Z3931 u56 56),Z550,Z550⟩,Z1502,(R u101 Z2322 101),(R u57 Z3110 57)⟩,⟨⟨Z758,Z4008,Z758,Z758⟩,Z1724,Z2461,Z3341⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3645,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1046 u5 5),Z4133,(R Z1046 u5 5),(R Z1046 u5 5)⟩,(R u101 Z1939 101),(R u37 Z2716 37)⟩,⟨⟨(R u7 Z342 7),Z3841,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1224,Z2161,(R Z2910 u128 128)⟩,⟨⟨Z628,(R Z3951 u76 76),Z628,Z628⟩,Z1536,Z2356,(R u121 Z3150 121)⟩,⟨⟨Z788,Z4058,Z788,Z788⟩,Z1761,(R u57 Z2497 57),Z3424⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3696,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1089,Z4152,Z1089,Z1089⟩,(R Z2032 u56 56),Z2773⟩,⟨⟨Z410,Z3884,Z410,Z410⟩,(R u92 (R u90 Z1315 90) 92),Z2220,(R u57 Z2928 57)⟩,⟨⟨Z683,Z3970,Z683,Z683⟩,(R u27 Z1565 27),Z2376,Z3211⟩,⟨⟨(R u65 Z849 65),(R (R Z4075 u56 56) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1844,Z2565,Z3458⟩⟩,⟨⟨⟨Z264,Z3759,Z264,Z264⟩,Z1124,(R u57 Z2074 57),Z2797⟩,⟨⟨(R u90 Z472 90),Z3913,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1447,(R u124 Z2263 124),Z2999⟩,⟨⟨(R u7 Z719 7),(R Z3989 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1627 u28 28),Z2415,Z3274⟩,⟨⟨(R u90 Z910 90),(R Z4096 u56 56),(R u90 Z910 90),(R u90 Z910 90)⟩,(R u37 Z1876 37),Z2618,Z3524⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3613,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z989,Z4119,Z989,Z989⟩,(R u37 Z1910 37),(R u124 Z2675 124)⟩,⟨⟨(R u71 Z322 71),Z3817,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u71 Z1174 71),Z2139,Z2843⟩,⟨⟨(R Z569 u28 28),Z3937,(R Z569 u28 28),(R Z569 u28 28)⟩,Z1509,Z2332,(R u57 Z3117 57)⟩,⟨⟨Z768,Z4012,Z768,Z768⟩,Z1729,Z2466,Z3373⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3654,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1056,Z4138,Z1056,Z1056⟩,(R u37 (R u7 Z1962 7) 37),(R u101 Z2734 101)⟩,⟨⟨(R u71 Z364 71),Z3868,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1234 u84 84) u96 96),(R Z2168 u122 122),(R u57 Z2916 57)⟩,⟨⟨Z644,(R Z3955 u76 76),Z644,Z644⟩,Z1546,Z2362,Z3180⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z4063,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,(R Z1787 u43 43),(R u121 Z2516 121),Z3433⟩⟩,⟨⟨⟨Z156,Z3712,Z156,Z156⟩,⟨Z1100,Z4157,Z1100,Z1100⟩,Z2049,Z2781⟩,⟨⟨(R u65 Z424 65),(R Z3896 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u92 (R u90 Z1326 90) 92),Z2234,(R u121 Z2937 121)⟩,⟨⟨Z693,Z3974,Z693,Z693⟩,(R u27 Z1572 27),Z2380,Z3234⟩,⟨⟨Z864,Z4080,Z864,Z864⟩,Z1850,Z2570,Z3479⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3764,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1128,(R u121 Z2102 121),Z2802⟩,⟨⟨(R u90 Z485 90),Z3919,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1473,(R u37 Z2287 37),(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u7 Z725 7),(R Z3993 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1632 u28 28),Z2430,Z3319⟩,⟨⟨(R u27 Z922 27),Z4102,(R u27 Z922 27),(R u27 Z922 27)⟩,(R u37 Z1883 37),Z2623,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3617,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z995 u28 28),Z4123,(R Z995 u28 28),(R Z995 u28 28)⟩,(R u37 Z1915 37),(R u124 Z2684 124)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3823,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1184,Z2143,Z2858⟩,⟨⟨Z599,(R Z3941 u76 76),Z599,Z599⟩,Z1516,Z2340,(R u121 Z3132 121)⟩,⟨⟨Z772,(R Z4050 u96 96),Z772,Z772⟩,Z1735,(R Z2482 u128 128),Z3386⟩⟩,⟨⟨⟨Z87,Z3663,Z87,Z87⟩,⟨(R Z1070 u69 69),(R Z4142 u43 43),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u101 (R u71 Z1988 71) 101),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z368 71),Z3876,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u57 (R u27 Z1251 27) 57),Z2201,(R u57 Z2920 57)⟩,⟨⟨Z652,(R Z3960 u84 84),Z652,Z652⟩,Z1556,Z2368,Z3184⟩,⟨⟨(R u1 Z817 1),(R Z4067 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1814,(R u121 Z2529 121),Z3439⟩⟩,⟨⟨⟨Z161,Z3733,Z161,Z161⟩,⟨Z1105,(R Z4163 u56 56),Z1105,Z1105⟩,Z2055,Z2788⟩,⟨⟨Z444,(R Z3900 u84 84),Z444,Z444⟩,(R u27 Z1355 27),(R (R Z2244 u43 43) u60 60),(R u121 Z2941 121)⟩,⟨⟨Z702,Z3979,Z702,Z702⟩,(R (R Z1604 u91 91) u96 96),Z2392,(R Z3258 u128 128)⟩,⟨⟨Z877,(R Z4088 u43 43),Z877,Z877⟩,Z1866,Z2586,Z3486⟩⟩,⟨⟨⟨Z293,Z3780,Z293,Z293⟩,(R u7 Z1139 7),Z2117,Z2806⟩,⟨⟨(R u27 Z496 27),(R Z3923 u43 43),(R u27 Z496 27),(R u27 Z496 27)⟩,Z1488,Z2299,(R u121 Z3037 121)⟩,⟨⟨(R u71 Z739 71),(R Z3998 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u37 (R u1 Z1677 1) 37),Z2436,Z3324⟩,⟨⟨Z956,(R Z4106 u43 43),Z956,Z956⟩,(R u101 Z1891 101),Z2642,Z3572⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
