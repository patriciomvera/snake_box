import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 3440925) (lf 141839281831940) (lf 141839281831940)) (lf 88521223381137) (lf 68723839311925) (lf 6376054815)) (node (node (lf 918828892453707908) (lf 3539273) (lf 918828892453707908) (lf 918828892453707908)) (lf 10847144907794660253730) (lf 55530236715013) (lf 62129454227529)) (node (node (lf 7822230220957683957892) (lf 3187075) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 59926403964941) (lf 15906513101) (lf 7584211047)) (node (lf 981871590655615122) (lf 3959857203) (lf 53332287332425) (lf 139104060407996))) (node (node (node (lf 10000343173) (lf 3457321) (lf 10000343173) (lf 10000343173)) (lf 87650737709102135901454371) (lf 106115557073053) (lf 123709622460577)) (node (node (lf 9731940489) (lf 3359063) (lf 9731940489) (lf 9731940489)) (lf 57727112241189) (lf 56630687899719) (lf 1049465172316979368)) (node (node (lf 100615582834835) (lf 1245208) (lf 100615582834835) (lf 100615582834835)) (lf 8707709974640019669132) (lf 132506252353737) (lf 132507057856689)) (node (lf 121506572181645) (lf 11363464596172608667668) (lf 1008925627905638552) (lf 7584096321))) (node (node (node (lf 40133852274697) (lf 3424565) (lf 40133852274697) (lf 40133852274697)) (lf 55528088969221) (lf 4228309039) (lf 59930162274341)) (node (node (lf 10403094675) (lf 3228003) (lf 10403094675) (lf 10403094675)) (lf 128104447402149) (lf 99135754491495030974873608) (lf 68726792478765)) (node (node (lf 84628054252196339615170568) (lf 138551351017536) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12819226795) (lf 46734814781461) (lf 811059)) (node (lf 6375858207) (lf 104465886920854) (lf 51133398294557) (lf 3514795))) (node (node (node (lf 756688309946753156) (lf 3350935) (lf 756688309946753156) (lf 756688309946753156)) (lf 125905424130181) (lf 4362477601) (lf 131407277777095)) (node (node (lf 46731190509573) (lf 3359083) (lf 46731190509573) (lf 46731190509573)) (lf 10994736881380318601250) (lf 181426532859980) (lf 139104127639725)) (node (lf 17044376608787) (lf 106114751783085) (lf 103367511405016791359471638) (lf 1024123)) (node (lf 35736342749209) (lf 855787295844155546) (lf 123709890928845) (lf 3211543)))) (node (node (node (node (lf 10872832132) (lf 3440927) (lf 10872832132) (lf 10872832132)) (lf 123705863938193) (lf 68723570745373) (lf 123710025162911)) (node (node (lf 1433745) (lf 3260747) (lf 1433745) (lf 1433745)) (lf 127004935774371) (lf 11953868503918762827780) (lf 13282160193960349040712)) (node (node (lf 30238247673875) (lf 3416479) (lf 30238247673875) (lf 30238247673875)) (lf 90673421238057828838834188) (lf 13758931085) (lf 132507192090855)) (node (lf 15944730714125) (lf 3691405347) (lf 12691792317210438467608) (lf 974911))) (node (node (node (lf 11074117765) (lf 3244331) (lf 11074117765) (lf 11074117765)) (lf 93469629776035) (lf 7084401006900703232156) (lf 1013431976714698912)) (node (node (lf 10805715081) (lf 3490135) (lf 10805715081) (lf 10805715081)) (lf 57727112241161) (lf 127008023060679) (lf 7315742763)) (node (node (lf 118209782161559) (lf 1376296) (lf 118209782161559) (lf 118209782161559)) (lf 3288719399) (lf 1080987069898653896) (lf 8892402629997261095088)) (node (lf 8117414157133615939732) (lf 65424633159703) (lf 6376104027) (lf 3195139))) (node (node (node (lf 9740205143287027277828) (lf 3359031) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 55528894275589) (lf 106115691405471) (lf 13134568224772871192612)) (node (node (lf 29138736029715) (lf 3424613) (lf 29138736029715) (lf 29138736029715)) (lf 8560081976655523119240) (lf 119311039013063) (lf 62129722466349)) (node (node (lf 88520954929289) (lf 1753174) (lf 88520954929289) (lf 88520954929289)) (lf 16040583343) (lf 12544200349672429731860) (lf 2072789)) (node (lf 12819112095) (lf 31339772813337) (lf 53332555767837) (lf 3211529))) (node (node (node (lf 24740152582149) (lf 3178821) (lf 24740152582149) (lf 24740152582149)) (lf 8412526037914533249156) (lf 106115557105825) (lf 130857454854342)) (node (node (lf 99516071190675) (lf 3285391) (lf 99516071190675) (lf 99516071190675)) (lf 102815948431523) (lf 15705260236) (lf 139104396091597)) (node (lf 50029859659795) (lf 132504104607919) (lf 122060287959238) (lf 1007723)) (node (lf 35736342732817) (lf 103366643761306) (lf 123709890863261) (lf 3375385)))) (node (node (node (node (lf 2483101701) (lf 3457315) (lf 2483101701) (lf 2483101701)) (lf 123708011454617) (lf 139101174472891) (lf 1843297)) (node (node (lf 1140957193) (lf 3227987) (lf 1140957193) (lf 1140957193)) (lf 127005338427555) (lf 112713432342661) (lf 132506789404873)) (node (node (lf 47832447000599) (lf 3359103) (lf 47832447000599) (lf 47832447000599)) (lf 103915460010125) (lf 8707854109071898083468) (lf 131407344877742)) (node (lf 85837127663781805736280084) (lf 31339638579237) (lf 123709622509769) (lf 7449862207))) (node (node (node (lf 13221798021) (lf 3457325) (lf 13221798021) (lf 13221798021)) (lf 55528088969251) (lf 4362592311) (lf 7181475939)) (node (node (lf 14027071633) (lf 3539291) (lf 14027071633) (lf 14027071633)) (lf 89462576903014139050622984) (lf 1646665) (lf 16040960235)) (node (node (lf 118209782210711) (lf 100067638165556) (lf 118209782210711) (lf 118209782210711)) (lf 7449468971) (lf 6107603027) (lf 1007735)) (node (lf 2214846491) (lf 93696104703966975552176150) (lf 104576584825608357357961242) (lf 3285391))) (node (node (node (lf 110510650499205) (lf 3506487) (lf 110510650499205) (lf 110510650499205)) (lf 125905424130211) (lf 105015911309471) (lf 1892455)) (node (node (lf 46732801122323) (lf 3359079) (lf 46732801122323) (lf 46732801122323)) (lf 1400875) (lf 119310502109321) (lf 68726792233005)) (node (node (lf 119307280490633) (lf 1867876) (lf 119307280490633) (lf 119307280490633)) (lf 35737416622125) (lf 14832836821) (lf 1745077)) (node (lf 14966579355) (lf 35737953542169) (lf 68725718556701) (lf 3211535))) (node (node (node (lf 42334217805837) (lf 3211591) (lf 42334217805837) (lf 42334217805837)) (lf 30239321546787) (lf 869299194305052832) (lf 130857387475110)) (node (node (lf 99516339658901) (lf 3359091) (lf 99516339658901) (lf 99516339658901)) (lf 129205167055019) (lf 7315529805) (lf 130307497500845)) (node (lf 120407194837147) (lf 106114751766673) (lf 122060220711062) (lf 8255135803)) (node (lf 87046200935750735069642768) (lf 33539064504365) (lf 9298167940976811344028) (lf 3522841)))) (node (node (node (node (lf 4630683653) (lf 3309863) (lf 4630683653) (lf 4630683653)) (lf 1335331) (lf 139100906021021) (lf 123710025212113)) (node (node (lf 3288473609) (lf 3424597) (lf 3288473609) (lf 3288473609)) (lf 1035923583082487970) (lf 954875284611965060) (lf 132506789388457)) (node (node (lf 10256632915856673923090) (lf 3473791) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 6936768500368374268044) (lf 123709085556937) (lf 132507192107217)) (node (lf 121506572230797) (lf 11363464596172608782372) (lf 123709622493337) (lf 1024065))) (node (node (node (lf 22541666164741) (lf 3178801) (lf 22541666164741) (lf 22541666164741)) (lf 24741763391493) (lf 34638576148511) (lf 13060772241828668530722)) (node (node (lf 1812127763) (lf 3318163) (lf 1812127763) (lf 1812127763)) (lf 89464347826477860678582280) (lf 57729259970569) (lf 1941613)) (node (node (lf 1253401) (lf 117660227125306) (lf 1253401) (lf 1253401)) (lf 11879702695) (lf 12470404365078758055954) (lf 1007715)) (node (lf 4228112411) (lf 104465886920854) (lf 122060556427418) (lf 3449251))) (node (node (node (lf 92919001391241) (lf 3391803) (lf 92919001391241) (lf 92919001391241)) (lf 95119098552453) (lf 4362592317) (lf 108203214782563847118798886)) (node (node (lf 29138736029701) (lf 3506535) (lf 29138736029701) (lf 29138736029701)) (lf 58827831877675) (lf 8560262138234951729288) (lf 139104396091627)) (node (node (lf 972861642219094152) (lf 2064508) (lf 972861642219094152) (lf 972861642219094152)) (lf 35737416572945) (lf 1761367) (lf 974903)) (node (lf 8191210140627843104918) (lf 94905178124558541550665770) (lf 123709890978005) (lf 3326223))) (node (node (node (lf 112711552966797) (lf 3375433) (lf 112711552966797) (lf 112711552966797)) (lf 56628540153895) (lf 46734412161093) (lf 57731273498665)) (node (node (lf 99516339626117) (lf 3506547) (lf 99516339626117) (lf 99516339626117)) (lf 1053944579064422562) (lf 6241755149) (lf 8855504637150434525356)) (node (lf 102815008776339) (lf 132504104607913) (lf 48934106603545) (lf 14020088513050138345532)) (node (lf 123705863954589) (lf 68723570860077) (lf 6510338139) (lf 3277083))))) (node (node (node (node (node (lf 1204357) (lf 3490077) (lf 1204357) (lf 1204357)) (lf 106113677893785) (lf 33538661785629) (lf 12913153249393756520478)) (node (node (lf 385055) (lf 3162443) (lf 385055) (lf 385055)) (lf 10847144912193109418018) (lf 55531042086981) (lf 62129454227497)) (node (node (lf 7822230220957885309060) (lf 3219847) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 59927477755949) (lf 14027432077) (lf 7449960551)) (node (lf 981886983952629915) (lf 3557187619) (lf 53332287332377) (lf 1007727))) (node (node (node (lf 11074084997) (lf 3506473) (lf 11074084997) (lf 11074084997)) (lf 11208532131) (lf 139101174472877) (lf 1013431976714764496)) (node (node (lf 10805715085) (lf 3408215) (lf 10805715085) (lf 10805715085)) (lf 26940786663433) (lf 179226167279687) (lf 1080992018976014504)) (node (node (lf 118207768879251) (lf 1277980) (lf 118207768879251) (lf 118207768879251)) (lf 8707709976289488437388) (lf 123709085524113) (lf 132507057660081)) (node (lf 121508719730837) (lf 103366241058964) (lf 977398781112287384) (lf 1729450434148171840))) (node (node (node (lf 40134926016521) (lf 3473717) (lf 40134926016521) (lf 40134926016521)) (lf 29140078338053) (lf 4228309023) (lf 13134568226422340206660)) (node (node (lf 10403111059) (lf 3260771) (lf 10403111059) (lf 10403111059)) (lf 97318121824393) (lf 99135754527523827993837576) (lf 68727060930661)) (node (node (lf 84628054252200188107210760) (lf 1638472) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 16040452267) (lf 51133264076869) (lf 679987)) (node (lf 86441664369572614550798358) (lf 104465886920854) (lf 68725718605853) (lf 3522821))) (node (node (node (lf 900803498022609028) (lf 3408193) (lf 900803498022609028) (lf 900803498022609028)) (lf 99517413499013) (lf 96716463925156082222497824) (lf 131407277777063)) (node (node (lf 46732801187861) (lf 3244397) (lf 46732801187861) (lf 46732801187861)) (lf 96218878664867) (lf 1794253) (lf 139104396091621)) (node (lf 32437673631771) (lf 132503030849709) (lf 103367511432038939215052822) (lf 8389615723)) (node (lf 18143888220177) (lf 104466222637226) (lf 139103322218709) (lf 3227927)))) (node (node (node (node (lf 1089541) (lf 3178785) (lf 1089541) (lf 1089541)) (lf 123708011454621) (lf 106115557187765) (lf 123160269373598)) (node (node (lf 1433759) (lf 3293515) (lf 1433759) (lf 1433759)) (lf 100617059377319) (lf 11953940561512800755716) (lf 132506789404901)) (node (node (lf 47830433718291) (lf 3441021) (lf 47830433718291) (lf 47830433718291)) (lf 90673421238059478307602444) (lf 15906611405) (lf 132507192090799)) (node (lf 51129237069837) (lf 3691405331) (lf 123709622509781) (lf 909407))) (node (node (node (lf 13221601413) (lf 3309867) (lf 13221601413) (lf 13221601413)) (lf 1351717) (lf 9298010295745849426076) (lf 1013431976446263456)) (node (node (lf 11879456905) (lf 3539287) (lf 11879456905) (lf 11879456905)) (lf 57727112224777) (lf 14362935495) (lf 7449960491)) (node (node (lf 100615985488019) (lf 105564659515436) (lf 100615985488019) (lf 100615985488019)) (lf 4228259887) (lf 1008921229187940496) (lf 1085498367919390896)) (node (lf 8117414157133615939724) (lf 93694038668630720082395158) (lf 6241869907) (lf 3227907))) (node (node (node (lf 9740205152083120300036) (lf 3408183) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 88255274378863047984037892) (lf 106115691372719) (lf 13134568226422339960868)) (node (node (lf 46730922074131) (lf 3457381) (lf 46730922074131) (lf 46730922074131)) (lf 1044928033423917192) (lf 128107132035271) (lf 68726792429645)) (node (node (lf 119307817394327) (lf 131956428636256) (lf 119307817394327) (lf 119307817394327)) (lf 8781505959783715651750) (lf 12544182333624451366932) (lf 2072757)) (node (lf 14966595743) (lf 35737953558553) (lf 68725987057693) (lf 3227913))) (node (node (node (lf 24740957921293) (lf 3195205) (lf 24740957921293) (lf 24740957921293)) (lf 8412526040113556504708) (lf 869299194305052832) (lf 130857454854310)) (node (node (lf 117108257235091) (lf 3342703) (lf 117108257235091) (lf 117108257235091)) (lf 129204227498147) (lf 1679437) (lf 139104396091565)) (node (lf 50031738740763) (lf 106114751766697) (lf 999917878962077846) (lf 1007707)) (node (lf 35736342700049) (lf 104466155389082) (lf 139103322218653) (lf 3408153)))) (node (node (node (node (lf 4630585349) (lf 3178789) (lf 4630585349) (lf 4630585349)) (lf 123708011454609) (lf 103916399665325) (lf 53332690051105)) (node (node (lf 2214731789) (lf 3342675) (lf 2214731789) (lf 2214731789)) (lf 127005875298467) (lf 117111478853765) (lf 132506789404841)) (node (node (lf 30238650327059) (lf 3383707) (lf 30238650327059) (lf 30238650327059)) (lf 130304812884133) (lf 1712209) (lf 1974385)) (node (lf 85837127663781805736230924) (lf 31339638579221) (lf 123709622509721) (lf 14093861976347205419070))) (node (node (node (lf 7231862348606289805445) (lf 3522861) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 29140078338083) (lf 4362592303) (lf 6778806307)) (node (node (lf 14027202705) (lf 3277149) (lf 14027202705) (lf 14027202705)) (lf 89464347826477860678582308) (lf 40136939708425) (lf 15906726059)) (node (node (lf 819742003801809042) (lf 116560312827956) (lf 819742003801809042) (lf 819742003801809042)) (lf 4228243495) (lf 5704933395) (lf 974947)) (node (lf 2214846487) (lf 93696104730989123407757334) (lf 14967087323) (lf 3293443))) (node (node (node (lf 92919001325701) (lf 3522871) (lf 92919001325701) (lf 92919001325701)) (lf 99517413499043) (lf 864796144030826654) (lf 57731273482311)) (node (node (lf 15944596496389) (lf 3408231) (lf 15944596496389) (lf 15944596496389)) (lf 32438747504683) (lf 8560262142083443769540) (lf 110016382146554406048989228)) (node (node (lf 720660063086346376) (lf 1884262) (lf 720660063086346376) (lf 720660063086346376)) (lf 35737416605737) (lf 14564368533) (lf 138553767657652)) (node (lf 12819095703) (lf 31339638497305) (lf 68725718491165) (lf 3244303))) (node (node (node (lf 9887797112474236461060) (lf 3227975) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 56627600613411) (lf 106115624206496) (lf 1908841)) (node (node (lf 117108525703317) (lf 3391859) (lf 117108525703317) (lf 117108525703317)) (lf 837765199746654370) (lf 6241755205) (lf 139104127393965)) (node (lf 102814874558611) (lf 132504104607917) (lf 1777753) (lf 2072701)) (node (lf 87046201075363972919820304) (lf 33539064504349) (lf 9298154428528259072156) (lf 3162395)))) (node (node (node (node (lf 4630814725) (lf 3326247) (lf 4630814725) (lf 4630814725)) (lf 2617548835) (lf 106115557138605) (lf 123710025212065)) (node (node (lf 5435957257) (lf 3473749) (lf 5435957257) (lf 5435957257)) (lf 1035927981531652258) (lf 1026932878649892996) (lf 128108474212521)) (node (node (lf 10256777031044749778962) (lf 3211649) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 8707709976289488486564) (lf 132505178579145) (lf 132507192107185)) (node (lf 121508719730843) (lf 11363464596172608782356) (lf 119311307448473) (lf 925793))) (node (node (node (lf 40133852209157) (lf 3309873) (lf 40133852209157) (lf 40133852209157)) (lf 55528357437477) (lf 4228341815) (lf 1876069)) (node (node (lf 5570224147) (lf 3342687) (lf 5570224147) (lf 5570224147)) (lf 89464347826477860678565896) (lf 57730333745161) (lf 62129722712165)) (node (node (lf 84626873552489231146975240) (lf 1523770) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12819243183) (lf 1744981) (lf 1007699)) (node (lf 6375596059) (lf 12752183462) (lf 1810525) (lf 3457285))) (node (node (node (lf 110511187435657) (lf 3440955) (lf 110511187435657) (lf 110511187435657)) (lf 125905692598437) (lf 4362592305) (lf 108203214755541699262988326)) (node (node (lf 46730922074117) (lf 3539303) (lf 46730922074117) (lf 46730922074117)) (lf 32438747488291) (lf 8560262142083443769480) (lf 132507057873069)) (node (lf 972865490711134344) (lf 91882494582086001678942224) (lf 52232641470487) (lf 7986798679)) (node (lf 1318945) (lf 94905178124558541550665754) (lf 139103322218715) (lf 3358995))) (node (node (node (lf 774704907479523460) (lf 3408201) (lf 774704907479523460) (lf 774704907479523460)) (lf 56628540137507) (lf 55530505183301) (lf 62129454243913)) (node (node (lf 7822122132367603810436) (lf 3539315) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 1417261) (lf 7315496973) (lf 9298226494919463764140)) (node (lf 120407194820755) (lf 132503030800529) (lf 53332287348809) (lf 16980484317)) (node (lf 106113677910169) (lf 68723570860061) (lf 6510338135) (lf 3293467))))) (node (node (node (node (node (lf 1335429) (lf 3522845) (lf 1335429) (lf 1335429)) (lf 123705863938201) (lf 68723570810925) (lf 123710025195735)) (node (node (lf 148437157003280) (lf 3195211) (lf 148437157003280) (lf 148437157003280)) (lf 96218610196643) (lf 55530505150469) (lf 57731139051561)) (node (node (lf 1237015) (lf 3375485) (lf 1237015) (lf 1237015)) (lf 90671650296583557193433100) (lf 14832738501) (lf 7449927727)) (node (lf 981886983952621714) (lf 3557187603) (lf 48933972287513) (lf 1007711))) (node (node (node (lf 13221568645) (lf 3522857) (lf 13221568645) (lf 13221568645)) (lf 11476967587) (lf 139101174472861) (lf 8302034753247350751392)) (node (node (lf 11879456909) (lf 3424599) (lf 11879456909) (lf 11879456909)) (lf 57727649128487) (lf 179227241021511) (lf 1925227)) (node (node (lf 100615985504407) (lf 100066832859176) (lf 100615985504407) (lf 100615985504407)) (lf 1433647) (lf 132505178546321) (lf 1085498367919587536)) (node (lf 6936696433977169445004) (lf 1499191) (lf 1008925627771322520) (lf 3162371))) (node (node (node (lf 40134926082057) (lf 3506485) (lf 40134926082057) (lf 40134926082057)) (lf 55528894341157) (lf 106115691405495) (lf 13134568226422340206628)) (node (node (lf 84672462880915) (lf 3375461) (lf 84672462880915) (lf 84672462880915)) (lf 792726454291169416) (lf 99135754527527676485877768) (lf 62129722662989)) (node (node (lf 84628054252200188107194376) (lf 1736788) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12819226791) (lf 48933972254741) (lf 13651140118577370775602)) (node (lf 10805829787) (lf 35737953558581) (lf 53332555767885) (lf 3547567))) (node (node (node (lf 900812294115631236) (lf 3440961) (lf 900812294115631236) (lf 900812294115631236)) (lf 125905692565637) (lf 106115691421873) (lf 128108608413863)) (node (node (lf 46732801122309) (lf 3309933) (lf 46732801122309) (lf 46732801122309)) (lf 102816082665643) (lf 1925325) (lf 132507057823949)) (node (lf 32437539397651) (lf 106114751783081) (lf 122610110881991) (lf 8389615707)) (node (lf 35736342732825) (lf 104466222637210) (lf 123709890928797) (lf 3277079)))) (node (node (node (node (lf 872488965) (lf 3277089) (lf 872488965) (lf 872488965)) (lf 106113677861009) (lf 106115557187757) (lf 123160269340830)) (node (node (lf 11678236816) (lf 3342667) (lf 11678236816) (lf 11678236816)) (lf 127005338443943) (lf 117111747322053) (lf 128108608659657)) (node (node (lf 30238650343447) (lf 3473789) (lf 30238650343447) (lf 30238650343447)) (lf 97318390292645) (lf 14832738445) (lf 132507192058031)) (node (lf 51129505521677) (lf 3959840803) (lf 119311441764553) (lf 909375))) (node (node (node (lf 11074183301) (lf 3326251) (lf 11074183301) (lf 11074183301)) (lf 24741763391523) (lf 1564735) (lf 1013430876934635680)) (node (node (lf 14026940553) (lf 3342681) (lf 14026940553) (lf 14026940553)) (lf 57728186064937) (lf 15436677319) (lf 7181459499)) (node (node (lf 118208171532435) (lf 131952938975276) (lf 118208171532435) (lf 118208171532435)) (lf 7449485359) (lf 1080978823225868432) (lf 1085498367650955440)) (node (lf 8117414157133615890572) (lf 93696104730989123407855654) (lf 6241869851) (lf 3252619))) (node (node (node (lf 84122371432581) (lf 3424567) (lf 84122371432581) (lf 84122371432581)) (lf 95119098552483) (lf 106115691372703) (lf 15369543845)) (node (node (lf 29139004465171) (lf 3506533) (lf 29139004465171) (lf 29139004465171)) (lf 1044931881915957384) (lf 114912455614601) (lf 68726792429613)) (node (node (lf 119307280507017) (lf 1835104) (lf 119307280507017) (lf 119307280507017)) (lf 1450033) (lf 12544200348022960848916) (lf 1876181)) (node (lf 10671579287) (lf 31339772715033) (lf 68725718556749) (lf 3178765))) (node (node (node (lf 24740957888517) (lf 3227973) (lf 24740957888517) (lf 24740957888517)) (lf 8412526040113757855876) (lf 106115624304816) (lf 1071984270166769830)) (node (node (lf 99516339626131) (lf 3441009) (lf 99516339626131) (lf 99516339626131)) (lf 129205167038635) (lf 5436448837) (lf 132507057627309)) (node (lf 10404368998033204142098) (lf 97318390276241) (lf 122060287959190) (lf 1007675)) (node (lf 53328528744465) (lf 1548349) (lf 139103053652125) (lf 3473689)))) (node (node (node (node (lf 1409392645) (lf 3211559) (lf 1409392645) (lf 1409392645)) (lf 7084274890716363292816) (lf 103916399599773) (lf 6510338081)) (node (node (lf 3288473613) (lf 3375445) (lf 3288473613) (lf 3288473613)) (lf 127005875364007) (lf 125907571875973) (lf 128108608430249)) (node (node (lf 47832446984211) (lf 3408255) (lf 47832446984211) (lf 47832446984211)) (lf 130303739076749) (lf 62128917192777) (lf 111225344864161882050265136)) (node (lf 88521223397517) (lf 31339638464533) (lf 119311441666201) (lf 1024113))) (node (node (node (lf 1122313) (lf 3408175) (lf 1122313) (lf 1122313)) (lf 55528894275619) (lf 4362592287) (lf 7181492323)) (node (node (lf 7674638256168252833928) (lf 3244383) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 89464347790445215167578120) (lf 44535120453641) (lf 16040943787)) (node (node (lf 963857191877664914) (lf 1474612) (lf 963857191877664914) (lf 963857191877664914)) (lf 91277957943850287122169894) (lf 6107619411) (lf 974931)) (node (lf 4228128799) (lf 93696104730988573316399126) (lf 14832853147) (lf 3326211))) (node (node (node (lf 110511187370117) (lf 3309881) (lf 110511187370117) (lf 110511187370117)) (lf 125905692565667) (lf 860289795624386718) (lf 56631493189671)) (node (node (lf 29139004497941) (lf 3424615) (lf 29139004497941) (lf 29139004497941)) (lf 58827026571307) (lf 7969930299079227113608) (lf 110016824881924623630434348)) (node (node (lf 7969714099905612644488) (lf 1966192) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 26941055115281) (lf 121510330671253) (lf 974951)) (node (lf 14966579351) (lf 35737953443865) (lf 105180088500219139439820828) (lf 3260687))) (node (node (node (lf 95118293082253) (lf 3260743) (lf 95118293082253) (lf 95118293082253)) (lf 30239724216359) (lf 106115489988768) (lf 62129454243941)) (node (node (lf 99516071190661) (lf 3424627) (lf 99516071190661) (lf 99516071190661)) (lf 1053937981860438178) (lf 7315497029) (lf 9298240007368016167116)) (node (lf 120407060603027) (lf 132503030833297) (lf 53332287348821) (lf 8389501021)) (node (lf 87046201075363972919787536) (lf 68723570860085) (lf 9298167940976408625308) (lf 3195163)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3375401) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 2886000675) (lf 106115557138589) (lf 123709890961617)) (node (node (lf 3288604689) (lf 3490133) (lf 3288604689) (lf 3288604689)) (lf 1384489) (lf 1026937276964839556) (lf 132506789159081)) (node (node (lf 10256777044239291965458) (lf 3277185) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 8707655931444491223180) (lf 114912724066449) (lf 132507192074449)) (node (lf 121506840682637) (lf 11363446580124630417428) (lf 123709622395033) (lf 925761))) (node (node (node (lf 40134925950981) (lf 3375413) (lf 40134925950981) (lf 40134925950981)) (lf 29139809902597) (lf 4228341807) (lf 57731139264581)) (node (node (lf 82814444134824463330082835) (lf 3514795) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 97318121824421) (lf 99135754527527676485877828) (lf 68726792478821)) (node (node (lf 84628054144109948558278664) (lf 131954281152576) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 16040468655) (lf 48933972369477) (lf 1007667)) (node (lf 4228112407) (lf 12752183446) (lf 53332555817045) (lf 3482023))) (node (node (node (lf 110512261177481) (lf 3473723) (lf 110512261177481) (lf 110512261177481)) (lf 99517145063557) (lf 4362592289) (lf 108203214782563847118569510)) (node (node (lf 46732801155093) (lf 3178857) (lf 46732801155093) (lf 46732801155093)) (lf 58827831894059) (lf 8560262142083443753096) (lf 139104127639781)) (node (lf 972865490711117960) (lf 91882494649641645491191824) (lf 103367511432038939215151174) (lf 7986798647)) (node (lf 18144022470681) (lf 94905178115550791936065562) (lf 123709890977949) (lf 3391763))) (node (node (node (lf 918820095555379332) (lf 3457353) (lf 918820095555379332) (lf 918820095555379332)) (lf 56628540203047) (lf 55531042054213) (lf 62129454243881)) (node (node (lf 7822230220957885309074) (lf 3252619) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 59926672416811) (lf 14027432133) (lf 9298240007367613317292)) (node (lf 120409073901723) (lf 132504104607889) (lf 53332287348761) (lf 16980484285)) (node (lf 123705863954585) (lf 35738221977645) (lf 6510338079) (lf 3326235))))) (node (node (node (node (node (lf 1335443) (lf 3359007) (lf 1335443) (lf 1335443)) (lf 106113677893777) (lf 68723570810909) (lf 123710025195679)) (node (node (lf 1302673) (lf 3244363) (lf 1302673) (lf 1302673)) (lf 100616656707747) (lf 55531042021381) (lf 62129453998121)) (node (node (lf 17044108140563) (lf 3391869) (lf 17044108140563) (lf 17044108140563)) (lf 90673421238059478307651620) (lf 15906480325) (lf 13503521126143666995246)) (node (lf 1286173) (lf 3959873587) (lf 53332287234073) (lf 1007679))) (node (node (node (lf 10000375941) (lf 3195179) (lf 10000375941) (lf 10000375941)) (lf 11476983971) (lf 139100905906333) (lf 1013431976714764448)) (node (node (lf 14026940557) (lf 3473751) (lf 14026940557) (lf 14026940557)) (lf 57728185999399) (lf 179227241136199) (lf 7449976939)) (node (node (lf 118208171548823) (lf 125355600674856) (lf 118208171548823) (lf 118208171548823)) (lf 3288719403) (lf 132506252353681) (lf 1085498367919587504)) (node (lf 8117288054694580748428) (lf 34638307581975) (lf 1794139) (lf 3187075))) (node (node (node (lf 9740061028098951421956) (lf 3522869) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 55528357404677) (lf 106115691405487) (lf 13134550210374361710628)) (node (node (lf 1220629) (lf 3391845) (lf 1220629) (lf 1220629)) (lf 1044931881915957412) (lf 99135754527527676485861384) (lf 62129722662957)) (node (node (lf 84122774184073) (lf 138552693194836) (lf 84122774184073) (lf 84122774184073)) (lf 16040452263) (lf 12544200349672429731908) (lf 2072805)) (node (lf 10805829783) (lf 31339772813353) (lf 68725987057749) (lf 3178761))) (node (node (node (lf 1155085) (lf 3547567) (lf 1155085) (lf 1155085)) (lf 8412526040113757855906) (lf 106115691421857) (lf 131407143297191)) (node (node (lf 86321931657363) (lf 3211631) (lf 86321931657363) (lf 86321931657363)) (lf 129204361732267) (lf 1925339) (lf 132507057823917)) (node (lf 50031738724379) (lf 132503030849705) (lf 122609976533143) (lf 8389615675)) (node (lf 53328528777241) (lf 855787295844155546) (lf 139103322218701) (lf 3326231)))) (node (node (node (node (lf 1409359877) (lf 3359011) (lf 1409359877) (lf 1409359877)) (lf 123705863905425) (lf 106115557187741) (lf 122610177982622)) (node (node (lf 1187857) (lf 3178833) (lf 1187857) (lf 1187857)) (lf 127005875314855) (lf 125907840344261) (lf 128108608659625)) (node (node (lf 47830836387863) (lf 3539325) (lf 47830836387863) (lf 47830836387863)) (lf 97318390292621) (lf 15906480269) (lf 131957436268718)) (node (lf 85835946946058649289785356) (lf 1482805) (lf 119311441764505) (lf 778303))) (node (node (node (lf 13221666949) (lf 3440941) (lf 13221666949) (lf 13221666949)) (lf 29139809902627) (lf 4362592315) (lf 6913040483)) (node (node (lf 11879587985) (lf 3359067) (lf 11879587985) (lf 11879587985)) (lf 57727649128457) (lf 15436792007) (lf 109412288176133265261609002)) (node (node (lf 118209782145171) (lf 1409068) (lf 118209782145171) (lf 118209782145171)) (lf 3154468903) (lf 5839167571) (lf 1085497268139327664)) (node (lf 1302559) (lf 93696104730989123407855638) (lf 6376087579) (lf 3260675))) (node (node (node (lf 92918464454789) (lf 3473719) (lf 92918464454789) (lf 92918464454789)) (lf 99517145063587) (lf 105015911309487) (lf 1062977070777794724)) (node (node (lf 46731190509587) (lf 3539301) (lf 46731190509587) (lf 46731190509587)) (lf 1044931881915941000) (lf 114912455598217) (lf 59930162339885)) (node (node (lf 88520954912905) (lf 138553498501216) (lf 88520954912905) (lf 88520954912905)) (lf 26941189365801) (lf 12544200349672429617172) (lf 1876149)) (node (lf 12819095707) (lf 35737953542185) (lf 51132995575837) (lf 3162383))) (node (node (node (lf 42333143932933) (lf 3162439) (lf 42333143932933) (lf 42333143932933)) (lf 1368103) (lf 106115624304800) (lf 127558852591782)) (node (node (lf 86321931657349) (lf 3482023) (lf 86321931657349) (lf 86321931657349)) (lf 102816082649251) (lf 6241787981) (lf 139104127590573)) (node (lf 102815008792731) (lf 132503030833321) (lf 118761685827734) (lf 8255266875)) (node (lf 53330676293657) (lf 35738222026805) (lf 8265136760400524181660) (lf 3490073)))) (node (node (node (node (lf 2483200005) (lf 3227943) (lf 2483200005) (lf 2483200005)) (lf 8264866511433774596240) (lf 139100906021037) (lf 123710025212121)) (node (node (lf 2214731785) (lf 3391829) (lf 2214731785) (lf 2214731785)) (lf 819750800968704162) (lf 125908377182341) (lf 132506789388489)) (node (node (lf 47832447049751) (lf 3441023) (lf 47832447049751) (lf 47832447049751)) (lf 130304812884109) (lf 12396716473473078755344) (lf 132507192107241)) (node (lf 121506840682651) (lf 93089501971846011145191444) (lf 123709622493385) (lf 1024097))) (node (node (node (lf 22541129293829) (lf 3457327) (lf 22541129293829) (lf 22541129293829)) (lf 29140078370853) (lf 34638576148527) (lf 6913024035)) (node (node (lf 1543675923) (lf 3277151) (lf 1543675923) (lf 1543675923)) (lf 89464347826474012186542088) (lf 57730333745221) (lf 130857723322538)) (node (node (lf 963870386419851410) (lf 1490998) (lf 963870386419851410) (lf 963870386419851410)) (lf 11879702699) (lf 5839151123) (lf 974899)) (node (lf 2080595991) (lf 105015642742935) (lf 14967070875) (lf 3350935))) (node (node (node (lf 110512261111941) (lf 3359035) (lf 110512261111941) (lf 110512261111941)) (lf 99517413531813) (lf 1581121) (lf 108203214782563847118798918)) (node (node (lf 46731190542357) (lf 3457383) (lf 46731190542357) (lf 46731190542357)) (lf 32438613270563) (lf 8560226109437932765320) (lf 132507057873125)) (node (node (lf 972865490711134356) (lf 138554572243056) (lf 972865490711134356) (lf 972865490711134356)) (lf 62125695672361) (lf 990910679573102740) (lf 974935)) (node (lf 14966841503) (lf 11511056563710617616408) (lf 105181121531399715726917660) (lf 3293455))) (node (node (node (lf 95118293049477) (lf 3342663) (lf 95118293049477) (lf 95118293049477)) (lf 56628003282983) (lf 1613893) (lf 57731273498697)) (node (node (lf 117108257235077) (lf 3473779) (lf 117108257235077) (lf 117108257235077)) (lf 1053944578930204834) (lf 7315628109) (lf 9298240007368016167084)) (node (lf 120409073885339) (lf 106114751733905) (lf 48934106603593) (lf 68726792364093)) (node (lf 106113677910173) (lf 33539064438813) (lf 1826911) (lf 3244315)))) (node (node (node (node (lf 9463472261) (lf 3408169) (lf 9463472261) (lf 9463472261)) (lf 6644097059) (lf 139101174472885) (lf 123709890896033)) (node (node (lf 5436088337) (lf 3539285) (lf 5436088337) (lf 5436088337)) (lf 22542605918217) (lf 1630279) (lf 1080992019110461640)) (node (node (lf 87421443301523) (lf 102264782405656) (lf 87421443301523) (lf 87421443301523)) (lf 8707709976289488486540) (lf 132506252353741) (lf 132507191877809)) (node (lf 103914386137229) (lf 11363464594523139899412) (lf 1008925627905638600) (lf 794689))) (node (node (node (lf 22541666230281) (lf 3391797) (lf 22541666230281) (lf 22541666230281)) (lf 55528894308389) (lf 4228341791) (lf 59930162520101)) (node (node (lf 10134659219) (lf 3195235) (lf 10134659219) (lf 10134659219)) (lf 92919941079177) (lf 99135164195684672269221896) (lf 59930565189677)) (node (node (lf 84628054252200188107210772) (lf 1572928) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 11745452199) (lf 51132995624981) (lf 811091)) (node (lf 6375596055) (lf 12282282134) (lf 68725718605909) (lf 3490053))) (node (node (node (lf 110512261243017) (lf 3522875) (lf 110512261243017) (lf 110512261243017)) (lf 125906229469349) (lf 4362575921) (lf 108203214782563297027211302)) (node (node (lf 29139004465157) (lf 3211625) (lf 29139004465157) (lf 29139004465157)) (lf 10994736874783114616866) (lf 876621) (lf 130307900350637)) (node (lf 1269787) (lf 97318524526761) (lf 103367511432038939215151126) (lf 7986667575)) (node (lf 35736342749213) (lf 94905178124557991190806554) (lf 139103053766813) (lf 3490067))) (node (node (node (lf 918828891648401540) (lf 3490121) (lf 918828891648401540) (lf 918828891648401540)) (lf 10846928735012546469922) (lf 46734143692805) (lf 57731273269289)) (node (node (lf 7822230218758660702340) (lf 3449251) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 59926403964965) (lf 14832771277) (lf 1957999)) (node (lf 120409073868947) (lf 3691421747) (lf 48934106505241) (lf 16980353213)) (node (lf 123708011454623) (lf 35738221977629) (lf 6376087639) (lf 3375389))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x142c35884e88be3080c10885f095f300b40804a97881e2a5a57bc5b30ad12bd628284ff09a52bce237847503a6275a578c44d08960232577caaf0f720e62493c245046e249a576c37f131d2bae1bb89d695d304a40ad4ae780b202d24b1c4e512c52b86570864895cb103c1f245f58a5e15822f8c5f509c617c2571c7370e6a2b1a570c47709b92b7e35a82f495bb093414482e904512b6e146870d0cd52b661bd8ad780ba0b3256ac38107ea0e7a569c075040206b23d2c9010f4a0002436c8fd10d92b4602f82cc959f1a343344acd821205023e5c8fd0f95053e0548021029e0182565c36b08d92b260548021029e018a563c39b158b267c2a44ac38a1a01f2446c88d09c12b061cd883f02752afe11f868305752af6158826f07852aee317867914a62a0c3224ab9828a20fc1cd4ab787020fbc1cd4ab586fe0ec2559c3bf077a0d144ef4ab1883a0e8a557c73d0e821de43f88644955b18d431b89649557171c2a44aa98e761522553c37f14992a96086810912e12a8e11f8aa186fe0e724bfc3f512fd2a7e1e883a0938311f44e04a9d873a276e3a185489043276c4104a218ef228842a44a9b84de0ae24d7c287135d2a66088875f075d2a5e22483e182de0f82486c4a10cb5232e1b88361011920e641c80848fe3243446547c58f8a1fc23e8c7d101090e5e1c0823f07a60e5c54ac83f02892a4e2508a918c5e195a547c96d073d2a362168472951707440c247bd8f7a2082544c12301892a1e14783ba934304bc1df4887910e138244bc9a1112d2a163258a83918e207a4e0c62f0c8523c6317852f0eb6152c4e08895122623c2540c1290add184e309813e94ff11f4340864a94fb09bc1594a7b806a0aea0f7c58303de04fa420c0c3108129e60718a778b9229c253ac6470e7e152a538c58114e129ce23e89d094e311f42a74a6f82520ef2536c585008a0512535c0dd0a9529a621282030f02143c0d64a6786f21cba0a4c1490589299634e872e94c70a1c1dd488991661ec627087b11111298603c832294bf09d421b83ac908307340c247ef917a1fba3dcc84110861ee43de890b11961de439c864494bb0fc41c0898e933707f44cd4a5b82520efa52cc4a90d1a19ba52bc75d04f20eb252ac68f058d294e33c82790565294613c867f056d293e06e83a09143244c450426d888a0f92133c267000a09b2526c4050731292e106837708e52926057808c948f049c2b649878c4618b40e58986948b1b643924a438e1219a2520c6050ad128fe092808c92232444489883c947b25dc4824a3b86ce023251cc37d06d20232441c0af067a02323d3c7a71106138251bc12913d928d61c083ef073128ce48187a8946312bc34a84aa945f14bc2af409b8986026c25e4a2d81ba16141cd87430a9528ae3b683d8945301d42284a278e721cf43238a2592da0e62511c935047e2542510c90b113323fc44c4a1f8eb210ec1d74451900602340b7845107c9200e1728802943b0d141664a1b895215c250cc88509c1104e20983e49007113c1f147c18f82200a50bc847073d28561268228942709341624a1185d20fa24f2c44713c9283e0e283e507d227d60e489f486bf0d7c0464a0d8e962562400c9611001282e182830b0d520b82504c5190c59281e2f58205140b14842ce862c94070b3411182ce940311141de49ff851602324fec99f0a9527ee3cc895893f30d9c16649f7933e0e7a4fac341011927ce380865893e30dbc375872e842b188c31681cb042927be14782ca90eb23a443a49ed895215ba486c8ef121927ae23a81c908d927a614383be93cf25b432349e5889202324f1c8cb11de226a4eec28b13b9278619d89df839202324eec44b0771276e3de8842900b1f1440249d9921a20c6477883093af0d9404648c79212231a4eac2cf059a088c13549d389b6136427e849c93a314bc2a549cf880e17443bc49cd895219ba4e5c7e10feb240c3fa49c9908223fc417492d86d6095c162492b92560dac1b7893c925724ac1bc892c93870ffc4e1839710c7257c43149c78b3603ac0ac49c584b60b124e1c3ff08c5209e4818826938314bc3a249bf8a42136a4dec59d1299232647f88c893770de439349b98b2a25224dbc3790e5926d64bb881c936707440c048499092244c3f449b1810a13843e88903110926be1dd83bf03a604d246ac8ff11a9214e3e28852935b244c48849ab8d1e19aa4d4c917109b23fc42649a7851e19ba452c91711fe22924d2c1cf0b71211e3e288469347050441fc83f134324243f5499f913a21124cec22b059d266e107808c933323c43a2499786f207ec2394995810a012c3e789010f8d264e0b783e4932301d419147d990ee1ede04287b70fb1263e11b8398931b101412283989317089c14d498983fe261e109808c930b08fc1cc498387021de41cd898192c2242a44ec7c1113925fe1c0839a92fb0c8c18f822505f1241e484890692f71d74317823b04f2191432c8979918a234648988d092ef244c42449758d320dec16780ad0e5d25ce0c9819100da05940b18971800202143d489030fa11eb600087ab8f5a1eaa4b7c64512db210c4b5c8ef119525a61bf839a92cf242444b4965800213843d588fd110d258e27385f292c31ee4420495f921220fa41cc7cf120220e2104c20903f202324aec693051e0b324adc3c51269) (q (ReplayFast.packedGroup 6 0x10e421b87be8bf3059c2fc4be5921622642a74be3921622642a34be18a66152a5efc63116f9239e473870697bb0ca41ae4bdb836605025ecc32d11092f5e318864294bf0e1c52f4bc3870e04345e14bd5910e18cc3d64bd3904e1f425e8c691179f0a4c335483b918e259c243824114e90f7e21d83de86bb021441d835c8da71b4c472c4e111c92f363fa816c83730f741ec81b902d9222629885468bab22242ea4bcb836e0f6a45fc633117d2f260208144974311d45d0846e978f0eb451983ae978b128c32d40398072090415d4bc388720eba5d4cb9917521b144374bc186aa0aea5dfc03f03c605125dec5210c512eee1a6847097730e045a54bb7888611043e848bf84621912434c8b30bad1e9e44687a70f6a21a41c688bf091522ce2a484f30a95175e3d888b30bad2ed63d488148b6314c40b385c1176216c25d9c1e1037e04fa5d8c5310b52152255bc0dd156d17e629885bd0bf216c25d7c52f0a662eb63f0811c97572c5c0f94ba99732192c241886e923324644488656974f098c1d14ba58eda26625d1c42317192e862268a38973f04142b74b9d902e0a0a5cdc75512a52e6635d8b978c6219125cac5310b7a15225c9c75712912e4632388cf119a211c44e839d0e8629aa3e9c23707a6293c4218831108a2d44185830700e201b43e94b8f86160c1c03982d90f4e1f325c6c47508de113446547d381ba0e0416b82d305b2221c44687ad0f6e14cc0b281070fa52e2e527883f14d92dde5bb856e97131d54439c87311ae128c1ce8657170f22444214b85886610d43df4b838c5e19e43224b81919e191a5bfc96b0c892df611d864496f70eec1df81d3017e04d25bcc8a10fd12dde098860b0ad12dd62c180d70b9215225b9c3470e1d2dc606880e512c92dbe452855c96db11f43234613822214bc2c1883d108a22843f7889d10c2184c2a44b6b8d0a11f453a4b6992be29725b3c74712a12d960e781d70b712d8e2118b618dd61e025afc8f507392d761ce8b5b8e8e288a2fec5f90bfa26c20f6c03f03da05125acc6730d0e19a4254894296af0b5c31b822096ab00e415b4b538a66042405e4b5186aa01ac1854b4f8b5e05b25a6c95901f31d2c49a40ed81f203b40044b4b81ba0e6a5a4c6c714fd2ce63428b38968f1aac5a2c001168720ac16f4ae588761d641c383cd143e0eb4519c27514652a261698970946709c45524a198d8e25ea4c8c47f0a9d244e42888930ac12426138822d056d1f663ec84a692070b5c515490184760aea47fc105143d23f63ac83ac91f710544c848f9888a103423588cb024a0ef247bc37f117a0e6c47ac95f109523ce30285b891df016c29280b491d303ac54448e182ee2b9246bc383070a1eb2458c8b107c9013e02780b4918710341b0837107c123063188998917f18cc4cc43e193ca0f8404648bd86fe0eba45cc37f075922c60bf8008902700ac03e424b8f4a1eb440988870d96092a457c31f11531b6c2744451882a1142430c75f14651ed643087b4905b2184416481b90c2206a3fec8610ff91f9e43087e689c322e4270408591720212000c8b900011fee45c87fa901f23a440747af91d21eba31cc8fd0c7114e647e8538902f23f440b47e391fa1f8a439c8fd10e52026481880890df240c50c47a992061ea2435c90310d51f0e48087c28fe724043f94867920221ba00ec8670039209643388249067219c419483591fe20d2408c90910211f3e48487ce90b3242442c47d3917a1f4a3d9c8bd0f65224e45e88a890ff22f443f47dd91de1f723edc8ef0fb51eee47787ba912323bc46b487d91de21f2357c9130d5d16c648985b08443244c11047d792261f5a05ec91301791d1647b8744911723e43a2483791f61d1241ac8f50e89204647987448d5f23843574639918218e2407c8c30c71202645f86388b6322bc2d84807916216c229cc8910a711f7e449853889c3222c2704335906a0cd23eec8370669088640782208fb7204411041c39012070a3ebc807038502f63ed80bc8fa71f7c05e47cf8fba02f2042c7d701091f0e3e780848f7f1f4c042401d8f8600723ddc7bb00391ece3df801c80031ecc00047af8f5e00023dac7b5000125ce1fb897294531054514497b8cf225ea519c579146529a62f68a6895cb11145724ad98d3a2b62581c68f1605287e1c38a1e95b71a4c56d498b867e262a56fc34315bd2d063808b3f8c5e196259ec4a90cd128ce29781110abd1f563ea80848fc3000451987e09273044449c47a98f52000259dc04f05892ce623e84c2966f09e415b42eb85d60c6a42fc86710bd27861ed883d10af244c42b40af815e278259ac7410c892cce09783bc9333244c4cc436386ea0d8c0464b3185d20f8a08fc11f01891eae0b680010f561fda442c4e10e0e221448188e6965f0164573815d0a1a009c0404b2d82620ef24edc9db07352cae285850d063d2ca602f815c964f1054592c2ed07c52c8e27f850b0e552c86373864e963f0df4293872a963b06041f24b1b8c0217fc4d84b198a82151a58bc0850f9e24044054b158dce2c0a589c089010e11523eac8e90fa92c461bf8a56961f076c2384b0d830e17ca585c11f02ad2c261ce8b0790420aca582c1d30189150639f85410c8d2c0e12d864e960314bc2a44aff8a5e28824ffc3bd077604944ff4afd85160eea57dc72d0e5e) (ReplayFast.packedGroup 6 0xbb436d87090d6d34062e480e30a5e15d45634c938d660faa643c1770b7130ce02c815298130f1c60445158b0214525a9c3c918652c0e1b78b02930b0f1c4c24ab787a22ada37ec0cb16a51bde37b84e50df91f4e20187d298cf0f346334bc7879a2f1a60dc693190d30261bf8c088ac31d6c2b045158d02145260ac75d18291dc60728c1a8b631dc42d84b5f87922d7a5c5c3d3171531661ff8c5887c3103c1f04a378b2a28da549c3d3192519d633a8a9293470f244d14bfd8d1a2ff2551c3c7154517e63b885f896af0e345ab4b5387162d4a59dc36d1675270633b89c099671d646594a0f810e283a670cce1125131f63488c7c902714244094b5f86fe03745af83b099ff2a6441bc853106d33f617283e299f716cc3074cf990420e6267bc62f0a5e12842bb847d0cb6316e62d854a8ac315dc250852f0c5e19dc23e8647118a2334450887f113a1584261854b020a00d4063815899eb20941594ac581c61724562839e99e726644624cf18fe21de24b8c043007a25c2677c4810492191a65ec62f0cee1912458c5730b0e15ec4908a81129105fe0bf80070006139c4588cbd07d133b63a3895899c7254c1478ce28ddf1bbc1914ceb88fa152a674c4450775339e3a489589677096459d4ce5998a0b1c1268008939b0a3c34a89cc99c71a3c3374ce187a624d266fcaf1165a0232227c28b089e0eea5f6cbed0a8d337621285ed0f0132e612286c71971275e21289d69597108c5654cdb926a0f2449b4cd9851219aa4d7c007135d1abe16c86ae99af241c3bc4cd591421572669c12f0ae12db633b862f16d9243633b862f1219334623d848112c9333e1df81d3077533362b0888b9126222a665c52f0ba2035c510451588fa14545f68a709827224c46643b58eba304c1da4cc98d8e09145478cb897f31de4485889911922fe2663c405048a0e7a662c2c700460b32661c259059d32b614783be8187030c6564cc184c20b3a283c507093932fe2078c7708d532f61a082f4997711142364cb98c5e19d43224cb78d721cba5a0c755168104ae578812b011932d6358871099670e1c21d83b4825704ac1de4cb180be0b3a657c05d059d32b60e681349957036401d814485bb221c16e87be99531c243384ca785260efa652c06502b5328e0ab802102b53286012849c98af17445f5494f8b0a1a1462b494b929e1e544a542cb858e02ac1654c9f8b8e30e264ec26104a200224f0c3810ece27845264c9b838a292264cc6e90db213a264bc341068a08a264ac3f707b50bae36d82ea98cf319c1d84c93847e0e14064839c9923152c39f864297ab18c45ea4c8f86ee0d94578808d078304941e04c8d8242271a645c1290b1e15ba644c12502b5321e14782cd02ba05640e38a3a990b205c3df432d865a0ca432c4c83819a0e6a640c2350f5931fe11f864a98ef081c63b4c7d8e122cf263dc379058d31e6384866a98ef07dc0464c7583520694286807e97fb29645fe8b3c96071b9c12d8b03064600ac3a68509093131ce101847498e31ce43bc4c6f920e259c2a3873b0ef131b61b7872698d7082c23a49a38af204441bf80dd13462d2a634c27504e225c2633c29f0281319623f854a98c71d74088857f0942318c2b087430e7e0ec4609cc130cb5318e3ae88ab114e214c44883b10e82196a620c3cd188131862d98afa98bf1d0c2b042318d7a08c44b24c5d8196036c3d4438987120ec262dc891113531661e880d503ca2a5454f4b35966a0e6262bc47d17213156341823f0565314e4fe83a0886b10cc21a89b098a3008401682ca989f09bc32e4bed97da131a05bc0b702312a4633a87550e022a425a0c67516812a4e3ab8701152530d61e68c3491b323642b14641906e26644238895120a0e7c2a686410ef131362b7856903aa02fc09947cd8a0a1272039c7c30f9a01ca625c52f0ab926764ce864698931cfc3244c47918a18bc622c8d10cad2e2e06e8b8a98871cbc392833d0e212e0e11f8b8298831d0c39a8bc696e316f42e28b7097cf19dc3178be6930b0dfc4c24be79146229c463887d1122191c261829f0cb5040e4cf8a7081fb03f4001810293af30fc5f38af103ee275c2364c3f840e30f61bb847498770ec44248140987314bc2a4855d186f259c4514c3581ba184c5514c3381ba23da618c643185f278c2a34b9181ba2e42616c999107930ae2a6873f0c8d2de62af8b79027d30a60f3813e91b3224c46c4c27933e0e6a612c51b0a21308e23e868514e2278c3254c1f867e307a610c2490739306e008801318352fc654c8bf110c1307e11382f494770dec51d4c1d86fe10c41d74a2d92be259c5164b9187a608fc5c887410e7e306e4fe839c9833076c3134b91847e2e4260bc52109b9305613c8a570cba304e448884e9823178428f862c981f2bc41dd83bd052a28fa5efc6bf17bd303629a853712c9302e11d83570d8e2aea1c4c38907161ea2602c3cd180930264c7823710861ef45284c0786e610842384c05808a19fc3ae827914a224241d882b90472300e1aa8aa498030dcc20d847497ff1b345be4bfd868e0a5a44bc89702812fee23e868517f3190c39f854697ef0f6c05c8bf587b20f6c3548bf382da1ff44464bf1912621425f7c12f13d927462bc89d097db21f444d4beb8af22c025f4c16303ba06425f3caf108dd2aae2c18aaa8873))) (q (ReplayFast.packedGroup 6 0xcf44ac85bd0c362534504892f046e0e744228843113a25ac5ba8923084a1d1c4a8894f128629044aa8691167a1c3463b847494831ccc5204a09928a0cf44ac838f16b6082449f8945067a2564211861b129a160c06e83d30e6a1cdc1ce8845108622744b58d290b762d8c4aa87330f021d1c35c89510f131a0c322461b867a256406e8759126e1d5c4a4875512a6082449f83d3053a04e41c787330e6e1e2449784230e8e288c4a8839d129e210c4a1896b09521644504856912aa1a0c32286b90f02186c5d1478981ba0f4c39b8a9a8b7b251419e895901ba1d6449b875712921d544a98209127e0f4c39b85bd129a1e244978a9b846e0e7419e89590eae25243aa8953108625ac5b3829d02721ccc4a7894314122554520c6c70d062df23c4c74712a2253c4a1859113da04c446545bd928a082449f8789127616f4497837313971e6c4aa45bd8b060d3419e895901ba082449f83d30e6a08dc1f88a5d15c6211442185bb0b8a17242de87ef113a20c40f68a6b16ce248c2128487171e1ae43c04789928a160c19e895901ba1d6449b8209127e0f4c39a8737082211143c48b251a1224bc11b839d108a227469485bb0f011e263ac8937041224fc4a2833d12b203741e9838f0e6a1cdc3c4892316ea227c4238b5c8f13111420883e304da05bc4658c1f19d10cf606e8759126e1d5c4a4875512a6082449f83d3071e1cd439b878907da0fd420384051276248c497844511c22c9c27489cb069a0dcc19e8955153625345558a41113e01144238943073a12a45678a22953701e410585e9035605bc4654a4181ba0f4c39a85831556227c3e28825028204141e18b591535272e3ac893708a6111459388e109d201e4378820b0bd206b40d580c1001200b401083230a0202d4228478981ba1d6449b875712921d544a98209127e0f4c14e81390e6a1cc439b8b4b107a211442188570fde22743de8aab129a1e543c489551412250c022894f0b0a29b40a0895115c629ac0ed81b3020a16fc2e88477124629044e583db127611142078c0708e20f0c60f833906fa0f824e5c0b902da272c08e4a418d161b5c3848c790c9e1c9c137822b069a0ac2504c4a90b221a4463e8521148235c427484db092214145048d6d81520182104c799041225624a0c6b91a9e24ea104cd631ade1d6449b875712921d544a9879f129a35b44a083ed07fe0fbc1fe8747124624ec497895110061e844a78209128611445f784a90a4601d400481ad00a200bc26a49418eae25243aa89530f3e25341e9829d02721cd439b8b4b108a22746b9847714d616144a184a914821e744aa8c7d19321a4429084e909b61cbc24889409ae71d5c4a4875512a61e7c4a6874712a2253c4a184a91ae21e744aa4d718d2214842694d6f8eae25243cf894d0b1616444a28943129e2d9a6b6cd6912b216ec1e985e70bb6178c2f5879d0eae1d544a98949128a13a4491895501ba0ffc63e8ae31ad716144a14cf98e6e33e415d4d698f3e25323fcc7f902d9359e4a98949128629644a84d65877a24da6b1c7491289358623e8a6a9abf1ed443b4d5d819203643da4d5b82222d4a6acc4a10ab913be27789b09a5734ac1d04c85990a0a0a6abc7cb009120fe0a0883f1545355611382969aa710146a8c2370741353e2f584190f01353602487cb0f7d352e13c83aa9a93095c1d148fd870e23f26a3c58f0ad13516222846e9a8704142b84d39847e0f1c15b4c6b878e2c42576c69904be31ea508c3c715d9255e42c884a929708fc5128b82927b0dfc1e28398915f06f409f43b384f22c221d5c3b30e6e0eaa378c7a10f3222bc37889571279114e3cb894c8643105450882e9052608a412984530f421dcc69c83210ea5230e1e38936915f0ba420a88c318d60ba420a8453118628443d08773115e252a6a0c83f027d255e3ca87a18de228443d08d2d12b12506055806090e71d5431783cf057600e401f887317091f1e1e7843113691e863d0841508a60ba418f88c312821e744ab433d867a1c3a3d0c41505d2114c18f88c30f411e963d287c69a7f037449049b594a626d458847a18f0217ac4aa893f0f4225325cecb9d17091f8607280d10fc202da69ec79512a92cc61bf893688a710542298b3086bf0db41af4d3b863e0c6435c822b0c8934e63788d349a6f25444aa86c312b134d63a48d3392aa34c63ca89588997132c33584ae8643095436f83208de30ba420a83e307d2073c2298a1106c622ba36fc6df0de134be1bf8a9888a70ba4508841500f201d427489e507d2073c2288453192e0d2418a86b69a5b1bcc37084e8915f0c7c37688ae8de31bc4274494b8f2e252a47ec43b11f934ae06f88d6942310540bb8a109a5303742a4483b81b620ea693c7a9102a0a0a692c6b50e1d348e22383e69a430fe412289e09a3f05dc0d54d1d8702331a68dc1a91a2b34540e7846e9a331b643c042f1888e0bc41f14d178d9a11f45fc4a9d92ce2a7268aca3908e9344e20286cd048a3432688c6cd1a1f1d843bc4d0d8ece2b544c087789a1705dc1f24d098d660f8a683c7d50fca047258bc23d045e1eb20f8cb1703e1212642483ae92031a144804a7b8cf218bc11f87bd12d62e0c32386b908ee1cbc26e834d14f52e1e33c8b869a0b214c4674c1d8eb230725c3c62f0eba09e45518b870cb522a637688a89a07) (q (ReplayFast.packedGroup 6 0x105c5e94d75906a216a6b9c237056135c6317895086bf09341af82c498b714bc23e8c5b0ce909fe3d4881504fd35be3a58586985f18bc23e8c2f0c8d34ae3a78950991f30b451a4be788fa2f9a4edc95f12ce276a08cc7e502312f4e5e983c3044e0f8a629c5df03512f4e1e183e3067e0a62580c5c901c62c025b8cbd305bd077e0ef81e90f7d2c5e58b8b7097ef17ec6254b719a560e62305c60b0ae12c6623e88c712ce08fc3238b1916d618c43198b70963311f44638967163229c2011c0870392054c011806497bb03a407a800897971d444a24b9b8fe2192a39bc28f0d2619ba39ac23f08fa314a10fc21f05051996127825d0011124e5e58bf688a700d40a943218986026c02340ab81562e6a0f7c28f191d02ae249895903de24843ab89490156164c22940ab8926256419081ef12421d6449b8757129204a46b783bd02b62bc405580ad077e2a0433386650e5a34f2399c0e312451b2636480710615124e0f7892106421cd439b87590eae24dc4a4812916ee24ec6b78ba30e8e24bc4a883f1048a1ccc2b9858f0b2a25144a1847d17ba2bc424989fd073d1cce122832103de24843ac89370eae25245bb893b07e204a46b787330e6e0ef40ad8157085a2bc401a8059018e016c49483bf073e250c137883d10861a1442b87bd12d6191451582fd056935be1068cf995e20ef2636c37d0e5d124e06380e302a6248c055849298330a3c64782cc9823101c4914bdd83de24843ac89370eae29bc4a44b8f803e054a5bfc20d03f602325bbc12914012d763498c6c915322a44974b5b8dca1b5c2744b3b964e248a569c15702ba049c02c808c840308040a98a2981de284e073800891f728ec4ae436d96760db450980088f4302cc3934451852619ba026c04d02b90dd602d808c86430c843ac8936864307bc19089210eaa1d5c4a98949051e296a190c93f1252261c4fd81ef12421d5c4a4859302521d544a983cf071e1cdc190874712a2288c1cc884312d60dd2190c3ed07fe0ff41f78923125e24ec51482050bd60c840d581ad02e603bc00443758e6627b44a186850c8e11f46b142698ee60e3c1f683ff07fa0fbc491892f12761e84375845106ea01d447d831f05da2c9c3a38ad301de09a25accb33001128c63388a310cd52c9e2ef85ed09d12c7e4a4875b12a52b8e4b6864895bb10641f24acf884a248a555c37d0a4a2bea54dc51f09d129f62f38a558bb613a2520ca7d0771285e374851b0e49273625685689313267c3ed496f90861ae45bf48e1837a050a3edc5851ac11cc613987da8b7b25bc1cc420983ae074c2b641ef871e1ccc39b87550eb21d5c104892912a6252449b828f13420eec66781ef0b7a24fc674844b15e22bac49d8989139a25644708a0912a21d4c2c58731148224bc6638a170d9a091406380d51216248c46485e50c9211dc2ab4a418eaa254c3ac8937051e1d5c4a489a112b233943498d3c8e631d6449b875512a60a3c1dd842d0eae25244d087310e6e20f44b0885712160f6450b82d1142a24ba50bc75712921cc42c5874d12a21b343ca877912aa16ec293862c942b2cec50a8008939b16f449f81ef0eb224dc3aa8953041224a414783bb089626246678aeb0eae25244e689430e6a1cdc3a48747128a254423a8ba301ba16146b083ed125e227c1228a168b7b27ec10489290eaa254c3ac89370eae252414789a114820f444e689430e6a1cdc3a48747128a25442c285bd1695290614783fd07fe0fbc497892312762b742288b3b0011282664e8a5483df25340f7894d0b0f1e5c4ac41ef841224a43aa89530eae25243ac8937139a250c2c3828f077e041466783bb13421cd439b87490e8e25144a880dd1ac2227c42387c503de24fc6748af115d624ec3cd89550d263394165892f04560fc41cf41ef81ba0f440f749879ad224fa470c40107ea24fc674893a804b009424d461b8922134a2dec99f1ac1124e2128474867b02b405982cc84131d5c19e89490412162c520894c8413124c2dd861b141225542de8951071e288c3ab833d0eb224dc4a4875512a6082449f83d30e6e261c4708943008a29044a685e10bca176427489230e12101c1cc8cf90f72210c1a686b90d9a1ef43958b1f125e0adc30c826f0ada04c4578808d05ce0d2a520c7970c35238663e869111c1261e3398685128631f4470c4a90ad22bd42d984e88927186c3ab833d1292124c2c58452892716f44a8833d041224fc3aa89530eae25243ac89371412255424989430d0a01141c78a2307a61ccc39b88e1130e031c06a8557124611dc10586471822233c24d884700560e641f681ac930f0f4c3998737073a211442187ef0f7a25ac15d82b70c8a0d3413786b914822a6c338870d0e3a261a54dc661163e2bc41e181050ace306409d4a418cd61cbc386852715e2023409883c291c316f44a8833d041224fc3aa89530eae25243ac89371412255424989430d0a011430d838f14460f4c3998737129a161c52080c701aa155c49184770c8e233c466884710fe0e6426183f5093e24ec4708b7694831a1402283d30e661cdc1ce884510861fbc3de896b03da05040a282bb056e2ffc0d98bdc892716343488bef09522cf4337870d0526337c00485250926134a504c7950c37339c19e45bd8e9a0cf610483d30eae1d5439a8737127e254c4a4894501ba) (ReplayFast.packedGroup 6 0x1e0c1c9409b808e24840ef829d0ca226fc4a28935128612b4509847d150225242b08577094209a4124823510f222541908be10f49011e49081df053a18bc32889bf128a24d422b89870ae616742c989431292284c23e84a104d221e444a88c50986026c5f08cef0c8e011c11a87a484d3128431780ab1b8107a6323896d1469077e4df89351252077c49b843101ee117c3e341df924226fc49a80ab08ae261c4a28929047e13bc33c862f0ca21e744aa82630f3225641348a35107a210c4b088d10f7a25ac43282411706191c35c847708fa250c2908a7b1586281c49089bf126a02ac22b89870f3a25544a185210d72098c4918a81093e321c37f878d0e0a1cac1a682bb08c607a46ab81de958726fc49a80ab08ae24844c389450f3a25542908263129212bc29784d5006a015402d82bb069a0d4c49788d91276353c20b8781195e176c5618d9f09d123663b688d8946b28d41d0893b018e038c49182051a9e314c64c44ef8cf218bc2b9859d0b26250c4a484a108fa14bc5f38647167e307446288cd0bfe1804468887f121a195c25e809b04ee1c0c2774b719b460aec1a9835916e1368e01e8da281ef261447a8c6a809b03dc02648378c5e20dc52b4d71903623aa67fc6cb0c85321e33986971ae2195a622c1b70172341a424c3cb10921daa617c605190d23ee1c3876d188a23f2069c2c111f50076069801c967f19dc6174b018eba2cfa2bac57516012fde2ba8bf68a0313fc280878090e719e443940738ec201ca58cc68516311906055864098b71d7c67f48fb851e23ea00ec481003915161e3854490c70ff443148d98156236239bc57718b502462ce8736801b0244006457b8eb615ea011c1d300451f1e11f87c693c30fe44f048f7815623da613c385184d2cfe33c8b3e97ef1d5c5fb4d5b8ebe356a67bc75b19ed2d7e0558b5e8997132c2554d0d87ea34325a9c0ab16a520e620c8838953b105c54e4c1d8eb636ca486c75b12190f161e28c1c9867083461948bd815622f245cc0ab1171352620d8d489b1714246c54d55867e35525d9c73f0a99235e098808c843f205c3e588d70092266410f82b08ed7079406b813e8ed32ecc5d889b080e71da43b5873b00e529ce3a78934901715dc4b4899f14e51fce0b687f3101536b60f08dac96970dfc5a54db78aee29ca657c5e70de61e020f8c47d06a624043678463008606cc0f889b101c632ba6ccc5eb084e1e02657c5c10a99329e3f58140988b0f6410e82808573011415c4b818e7e19625acc26307a224d44dfc74b13f523ee14582bd048f1cb439786d90e2100760368247007600745c047858d3a28ec3a2828b058d1d1634e8a3b195e02321e7ca6316b1098e3cc895904c6366449b42638f3a25543cc8959124235a43a583cf04c60e543a2859d00be306a3a2c3cf051e0efc0948121024a12ac6dc47378b2612ac39b4395851e0efc667814711f5098e6b4879d0f3225643a583cf12aa248462283931286098c5b343938b3a017c4df8159025212ba131c9530c5e35a43cc89590e9624d449084b1142611f413184ad072a0e4c32388c512d622843a28db712911d162978db30f0a1d12622c79912b21d1c0638d690f3a1e644ac874b079e2554490895104c6250c2ce805f0d3a14843c1cdaf13e2329c4ea426392a618bc3cc89590e9624d449084b1142612b46e18a8112921284131857714e61e0c62288949b8718bc4908d690ae6164c4a484a114e622546e0c8a111a236cc3c586569b7f049c0ad4dbd921623244e04dbb80b205726dcc69311f6114402980089427254c478c67716cd0e46509892284c715dc23e8561072a0e44478425384c6094c004406580ca054a6dbc593150126fe34e89be9b6b19fc4944db38a5e15dc6ac4cf78cee33da1e7c929079e24d258ec4e7163936c6332892896fb18bc33c8b7c9b5f00840178c169b5b07ac3e84dab805612626d4c0ed1245369e373872e96570b44183486996561434591834312f901ce4348aa8801b00340394d8786861c42643c5df190d358646b853913312a7e299899890c70f441a9823708c6218c54f4d1f8a6214cc0b64a9d8dc20bb418d48398bbe347a1adc83906b51f26241854e8707257c54e404b8e860e0c1c28d610f521f2402544f7870a361a279c4f309ee192a613c0d1184e2f826d2c9e71279368e0218c689b431ed43ef4cb384de32ca6cfc2ed063d366e0ac81051965086e10d828093fb039424389fd1b35367607284871b36267c2a74d8781a2361a6cdc0e5184136663a5895a97c303445f04c538832314a6c7c3e31b1e0fa26cbc4f111c936563c188109b272a8c47a88b89b2314bc299811a96c3109c5b04d8f839e06025d3c0f5174d2c662c08b189b0f14cc5634b3f84f22cfa588c27911f9274e4e9803109b109061208d868a8b19e4588862f1096257c4638aa30a8a191a472c8e50da9363607189689b1700ac24d45a989ee16a45ea4d5f9abe12926c4c67f1285314e0bb8c529b0f121c3234d8584ea22126c1c87b0985360612283a09aff15d44a24d7d8cee250a653ca3b06f604945598c88938f271c64749ef8d1e32744f74c8f81ee002246cc381191d16f639e87390b7915ee486857b09422362641c1291aee329c5ee4b17962e0e146414d7b8c5e19e45ff4d798e9a25426bbc12902b2055c0548ab297a7)))) (q (q (ReplayFast.packedGroup 6 0x26fc49a8457130e27ec4a2879d12aa09a402183d1128607843a3895108fa28b43f5894f0b0a077c0f589230ed6012c082892f0dd61e0419084ad0ade185c2b841eb9a9e30bc64c41e193f61d241f68043137e24d41e8894313f6115c4a289870f3a161406e81e103d624ec217876d07022adc41e88451086258442b889d12d621941ed83d9078a24bc213892303ca058c55c846300820c9c1ad43c59276184449a894512861dcc17d82d90852061c5b380dd0b0a091423e87db0a9e1cfc29886490d9e175a0f5c1e113f626fc49a894507da250c0218417083224bc4918b670097079406e85850f3a0f44055824508fa31641d08a2d0076010442288430fd6245444e896b0fb6153c0258a750e761cfc29885cf0cee192435f843513860d445ec87690f2507864df89350086251406e89430b0a0fb41e880ab03be15644fd8045129e0f1449d842f0eda0e0455b8ab9107a211442181e503c207ac4bb88570fde1ef449183d907b6050421380b9125e0b6416982d71b5a341c60287f51012347c4cc43c5882e10644978923046e31620efc9fb0e8e35a44a889bf126a010c4a4894313f6077c49d8d630a5e262455b41df92a226fc49a83c5129227ec6b1804307a2250c4fd879d0a5e25543ed8269113e211c527822b048a24bc1b786eb082e32bc54e81de878b27ec3a4892912a2250c4fd8043128a253c07c439581aa0d9e54a83a084c71b94327421f8da21b04446412f8f3a255414e804307a22d6449a87551726254c656828f0d26087c09783671b620b1a10fc29d195a0a3c349812f11ae36c416541f18f86223c28b40eb822225dc45080ea83d3035447b41199b16155a075cc5f153102de0758c8e8087010c3a489fa81231c0433d86568087010c3cc8cec808f1ebc08c40438f3a255422b8921130e011c4a9804312521a4c05b80910b3a14840f487250e5a326451d85db03fa2812048c9bf126a02ac22b8921130e25143ce8955016e09a40238953008624a4349895104c6250c048893703e2091449786eb13e22d74293851f0e121c3404684e91336176c30387810c4e109c2c989231292038c40541f1924226fc49a80ab08ae261c4a2879d12aa011c0218929012224dc21880b704d2254c3498263146a20f44bb89ad117209bc10f81f10e7231e433586ff0e1a07a43c9899b0a3e17dc27485db0c4d07c610f89bf126a24840558457130e2514131879d12aa02dc1348a35107a25dc02380431252024449b83c5020a10c445c826f12a61a4c0f8894918f219ac2b681e90c0a2a6a0f8c921137e24d40558457130e25143ce8955008e010c4948091126e25444a1847d016e09a4131852f101607c4399421f937e24d4055894504c6248422b89870f3a255402380431252024449b8431016e09a451a883d12ee22e413789530d26164c255866e83e326fc49a89210156115c4c3894504c61e744aa80b704d228d4421896b12a2192446c89408123254c349839501220a3c60d83bf00a604a409084ab08a2002205bc9bf0ea5010e023895312a225143ce8955137e24d4055826308ae24844c3823f0f3225641348a35107a210c4b087bd1062219402189430b3a148434880b703d21c9435c8c990dd6176c4978a050c460c2c0ed8205133618142318923064a25243c38b5100da14bc5c28431043d07a6384870d133629f431640b7869a0d4c397809b8dd624ba021c9bf126a24840558457130e2514131879d12aa254411f879912b209a451a896110ca210c4b587bd108a227441e885712ee011c4a986110d0a11f4513864b03d21ae43a0873f0c6218cc0218937086222e41e2827503e224bc190893b07b60f6405c81b716e1010e4a889bf126a24840558457130e2514131879d12aa1a143cc8959047e09a423e81e90c6618c439f8741146a210c4b5864b0d72289c4b088650f7a211444e887f107a26b44508857008e254c1d2809b016e04a4021892f064224ec21783db1502127c1fe86310e7e11f411f86850c96038c0b381650a9a365c27984c1007a2f52190cd03082e32bc0efca550f01010e23e86850f3a0d4c48082b3006a010c0ef846303b60554063854d0b7618b431385270bee18240468793064a1c1c6b8828283bf10cc5ce40b78c6618c439f874108fa192c0558921129215dc6db8c270a8e27f407187ad0f5e16ec27985a91246221c3f28a2f040a169c05b8627035e183a04dc92112aa1a144ac823f04d211f40f486330c621cfc3a08a35108625ac325896110ca211444e883d114202ac2b98593184e152c2a389fd12921eb43d784f30b52238c3f28a2f0daa02dc1a981bd0366118a023c951128a1e744aa89bf126a02ac13184571242261c328862f03be1e644ac8047126e09a4190809b00be1a742908c1713e211dc4978245127a20f4421897712d60f1432481050d721c9462184e50e1612744cd8daf02a9026e4df8935124202ac4a282630f3a2554328862f0642115c4c38269128612b4509847d013636944a48245125e1bac1f7883d12d2038c1fecd9912450fbe4df893512ee2e7c1e24393882e1e02190c457130e09a44a2859d0b26250c4a48a13013509a61f783fd07fe24ec49789230dd6353a04dc47d1b4a202c12280e3125e248c3758d98808f1e744aa89bf08ae24844c3879912b225440ef8651008e026c02f869d0a42) (q (ReplayFast.packedGroup 6 0x10d2432c411197510560298cc0832b31dc20a82e5032a0c7a40cc38107b91bf60558d608be7059437e458f821a077409f445f8be62d2222ec36908d90c36186833705e90c8623a846f089a2baa0c0c3bd11ae2cb4575846b0426298c599826d07c62c740c0832105ea138c22e845f064514262af855d0216357a1cac1e707290cce34887090e4d056602f858f025227a44e38158843716dc545402b8056142424e4011822203741bf80ab112a227c4bb88a1108e1f1469783b10bea0e740a0813f07960ccc6338011012e265404284a11032086a431c0ab07022e92424c23706ae0e7c4e4830a9073048c2b747c38f8635ea410c47508da08344f2478d8f1a1e4c39f8b6e8f931db41ed8a2b02c6059454447c7994632923e1c6cd19e11ebe515893a8f4b231c4088cef0f3d12ce1e384b28f3f14dc29a8c0d19a233fa3cec90d12f232f23ccc797128d1e3648c87928f130914201875f073e11ec240883d181a335208dc3b1075a06f408d448d891a13a214fccd7109507a666d811103d1086e14f821a8f0f09dc32e478386821ada3b5c767133115962b284aa8ed3036c4c842b98cfe0ae232dc4a10cfe09e41bf80ab073220f4421897711a21ef452b83b10cb629442218441022a18dc4b844b39546210c4b587bd0d0a08fc3178b8714a212cc323475f93ce0e7a39dc5250e591ce62fd85628e6708dc1bf83c704f22c1c52646f5888e33f2372c381048a0fc41cc4415882a31dc1728d228dbf0e7c46487410f111b5627184e70df1190e27184e70df517ce4f18db68baf1a145ff45c58d32369a09ac1c7026916a611183ba8b3b06fc45e4561841e2dfc4c34543847e0aea0dac1b511c1145e372872e89e735044b444ef81aa25a2260c6cd08c7091465e435b86b625a2230c2491901117e3a286f488bb16944e6445b96ce256222cc0d718ad10d62928a648867064c27d87788863143c274442f848a29fa214c5c50f91109e2fb8bf081d71d7c075441980ba135a0f2c76703c90ffe41082b087fb192424387aa87df0e0456343d18a621522116c22d04e62d5a1e5c1b5115d0f166db8c3718390e4e06e8b4b0af20d6e0888d4086b320f4450886086a719e46bd823b19ea233a193c6df125d0c862db89b285470f2c49b428598921532134c5f710c1098e1c6890284630a14114421582622f5432382310c8507ae2848daa83cb0e04616897e83c3123c13141318b7e2222097c50b0be501ce1d683af04fa09ec552404b8e821922021c9fb0e9227ec3a389450f3a25544fd804b008601cc49b83cb086235a4290812f124617ac5b0892f0e9624d419082691ab624f44a489610b222194316862303b618142318c9903d504be3ce8955009624dc3ac8d690a4227ec2188043079625440c381e501ae26fc49a832106fe09a449e89c3025e20f41a6897711a20eb41378131125e1bac397872b0d3a1a4437f89291602254a098c5210272115c43181eb1252326456c85db042904be2b98591109204444a44073928a1e744aa89fb0096010c0978327026226fc49a80ab1ad2037413486110a420c84527883d108a25844d6889d10ca078449185eb16c218b4311892f03b617dc431846312520d340f5869d19321cb430286ff12921e4c2bc807283c3010c4a289bf126a04bc05589fb1ad21e744aa8269009614841908a4f12c22194421896b108a1f043f7883d11a203740988327074a25440f28463069a0d4c4a481e112a618bc1518c59027604141ad892f0dd61cbc339869d065a191c494854306b231140c8435b8a4207ac64c86050ad90a8e317834d015600d41ad892f0dd61cbc39586730d3a1bfc32c82a312510d6e43181eb12521ae434e8ae086a7010c2bc835a83d70d341a9872f0d3a24a2098c945025e1e744aa89fb0096010c4df89351ad21484190813104d2293a098c043009627ec4a2879d12aa0c9c216842f127626fc49a8d6901ba148419081eb12461e3422d81e5025e2544258884510861fbc3de896b072615e44a481e1077a254c08281310c5e21cc09d8929006a1a7451d84dd0e5e11dc35c8648872721143f789450ed604141de4351893e1352193c945025e25443ce895513f6012c25880430ae61e7c4a685210b2225245c9852f064e26fc49a832101ba09a4527883d108a210c4b0885711421fbc44e883110ca34a453588b30b76121c1ad892300e62d84497835103b611845de85f70abe042c1c9893b070223641ed85ad17a90e4e6a786b919320c2c033883886a30d9c09f8463021e0d421adc52f0086293c422889d14d6121c69485bb01ba22cc4b088650fde1e744aa89fb009612c40f28c590ed61704231810b021e2f5446c893b06a224bc375839286a30264431835113290c9e4a2804b0f3e25342c889490a5e2e4c3ce89550a4215cc09789fb008610b422c845d08b61e3c4df893506420374527836716f220f44228843006a0414450889d0f7a312c535849f08ee135c339869d148224a2190c93512a2288c1228929125e1a744f841eb8832353c6858c98825f010c1ea812f125107862548bef0d22114426984db0012124465041df812a064a025c9fb0e9207844df893503be250c4fd804308ae25144c3879d0b0a03744aa82690e8e254423e804b127610bc3b68381156e20f44228857113a0f6c2a7815f0b761e044798c988097) (ReplayFast.packedGroup 6 0x305c621862d09b62bd46504c17842607fc60b4ab789522adc3488c2a990f21d445b49bf8e1226fa641c21306fa11c2436c0a105891226244886d110d184e0558381073620f44bb8bc30c262a641c989a3086e320604b8baa98fb14bc2bb854898f7010c49f41bf837e1e4a63ccd3f1289159631485650c5931de28f862c98cf338c14789a109552c6e29788b31635317e1098af0927315cc3164047836e011a48fc8fd076224e448f4b1d963a2e8262cc52309a91896303862498af07fc0464c458a46084c315424f849e0a1c5318ccf15e22bac02e82c4988712a42c884d2985f14842694c2d8b2a182404683750a46136a615c5210b2e181425489f1091a134a614c6270162188a610c5e70f01306e290872e9833188c31681cb0426305e0468a390e1a1cb2607c9bd042218b232dc3c70cb51d761fb87c8865b19e419640738eba01ca47dc43b11f500461e4801083d30e3c0f448378eba20da19cc75b06710d6e1e4835a89e70f242794b9d880e2e724c8c67f1321079605581e48a8b08fc2a24b4b8eb6356239cc7570e7110be363842e87270f241c940918eaa0242568c69d15a12b761068adc962b0f24697494d87922d2a2b0c0890ac1184634c8b148b3f18442cf45a58c2216922d0c6110b41085e30882168bdf18442f7452b8c2214aa294c6110a511836308860c8c5718ac4a646258c4a2532314c6291299189e313894c8c47188c4a6462d8c5a2532107c20f1299084e109894c83f307e44a641fd83fa25320ffc1ff12991816302894c8bbb17744a645db8bb625322ecc5d912990846108894c8b17162c4a645938b2625322c8c5911299187e30f894c8c3b18744a646218c422532293c5271299148e291894c8a4314844a646198c322532304c6091299181e303894c8a3f147c4a645e18bc225322f4c5e91299179e2f3894c8a3314644a645e58bca2532102c205129917ae2f5894c8c2f185c4a645998b3225322f1c5e31299082e105894c8b2f165c4a64a458e122912605c41106f22082602c37908e12ff6254866e95a30de45684bf192061b4a177c40d05dd2fbe41e897711f92e165578b8482932dfc145814913b92576581895c97cf0dac20d846c8deb103437a4be18d3a32c20c7c067031d2f6612782890d2631ea5e9c005000e0e8c3a880fa8ed70e1c3b54bd1841a36ea5e7cc3319f1290634a805f14812ef63178cf319792ed61478ad915e229625d2c20308e52e7e28284ff09b92e7607185d1158d2e1e09287c6970b1ee41cf4b79879a2c425b8c45d12752dbe2e88d16969308ec5a44b1d963a2d860fd8a388b1b16344e1486588222194222826d08de0d9464d4b5d8e121ada5acc69306f21b6438487268f93098c3e44b3d828a05040f18aa4850323f450f828102122ed20acc159095a322a59bc38107e60e62099c133165b074c0e38470963f27941f24b1d974211b42258b7e960f10444104b0394b201645784ae995e211ca529c4031b0129261f9839e90ef0f1c605478d97c203945ea43398eda10f4382878c865711bc19c81c71491026613c83c706fe02ac1d88c6b037a294c69c832b01323532196c2790c5e0f1c1bf80ab01ba2d7c5508b8716120444086883d1086128c46887bd10ee0cb469c803f0f6d2b862bc85f485df0dc441081fb119508c6177823095bb0ddc57342e9800e0ba43788d8e8def0bec37b4adb86720a5a3e4c3f70f912b0e2018d50956f16342b44aa981aa30a254ec0350275182e54081290b26182a20cc69d0a4a106254dc693134d2a5606a8a8b880e25a2544c5f70f252a1e2e880e3080e25c41cf884512c222744858a7f95521de24b8c73d0e862882328c65112e121ce328887292a719446c341818ca20602199c33312a5290e5218952848f19441234a7d99b2254a53dc65117a527be4f7895294d7320c4a941ef83de254a4d5c9ab12a52966543895294ab2d744a94a518ca22c7a228c45112a5290660c8952946f32b44a94a319462254a504ca0912a528d668189529437286c4a94a2d946e254a513cca912a5284e3288c42940f2c0c4a94a05967a254a4fdcbfd12a527c663e895293db31e44a949e7981e254a4f1cbef12a5276e5e88952939b2f3c4a949c995b6254a4d3c9a712a5271e52c8952938727b44a942918522254a14ac29512a50a3614689528ccf199c4a942898512254a149c29312a512a625489528e1b1c344a946638cc6254a384c70912a50a3e14789528cc319844a946938d26254a347c68f12a51a5634a89528d431944350468d8d1a254a348c69112a5262e328898a8533194414c429b8ca20a6a338c67112a519b633689528cd719ac4a9466f8cde254a334c66912a512be32884ae8e231944388469f8ca21a7a256c651095925764ae89528d171a2c4a9483f879a20fa4dfc6d70e4926ce1bc86990e5d0f462df83d093370fcc6c645038a0614b24c8c045166d262606c8c208437030410d498788222084237837713c925e623e8c2a92e30d243884941880e17444ed493d80be04a447989dd16fd246604b84c482972dfc0a589dc9207118444348f38b2a2ba21b8c47508de0dc44f248e3888a0f8a470c38107ea0e6246cc99f15a9117620788af040e31dc4f2845c915f11bc4448474911f2794046816f15b922261be89e490f3109463948738a4a022434e872d196a))) (q (q (ReplayFast.packedGroup 6 0x20f44228857135a22741ed87930a9e058c381870508f226c2005c4b1003608ac02783a5053a067c0828121024a2bac1008573029a25245288db1094224d464e89510c5e19dc15e89450b32002c0048219049a280c497869f0bf61ce42bd88a3114e231c43e88910c8a130467784f10cae1afc4ac8705181a275c605827f124624ec1c280cd02ca1f3a005c01b04b224bc0058201009e08ac0cf81050ae629444a48121193a254415e89450b320a746d889350942052c0928aeb0f361ce44aa88ab1146217c46384c112b2275c6058473124624ec2168af10702023c3ae42bd894217d46098b6c84032104100820d0ea508061008af112b90806100815d009e294400d802d018e067c0928aeb0242041425884ad04560e9414e8949116236c400484a1126a08641268251140617ec39c892f12a219cc1e288a3114e18bc2bd8945118e2244079864519de195c49186a70e0a1e241c2827e840305740cf812515d604844ae83b7059a08041af852706da18b40d18b2e8403006c016819f024212c4027800904a21a7a0cfc9dd16fe0b0c0ad801b13ba2dfc0cf83b9057a11ca0cfc9490aa616644a2852f003627745bf82c302a615cc063822b009e10b45788445011e24ec0cf89550e6e254412f825b04a224d4497820107020fc4491839f107a211442b889d18ca1d720cfcaf106ee006c4ee8b7f0586054c016835f0c422b9c188819f0eb5154e4ee8b7f0586054c25885530b3d0b0e00d82bf00b22bc41dc41498bf630e200dc01b129228c40a482c302b619744e5859290e726e44a1465d8036052451882c302a6056c51f82870642013c1bc847317c20b3c22286730d32031c1f6852912862f7449d894912a224d42c9862f08fa0e043af8245125e1e5c21189588037052451882c302a6031c51f826f0642013c43989ef077a1194167801b0cba25544a1869919ee25423adc0810a1a36e232ec2c3029228c40ad88731b9d006e16181491462056c4398599128a0b0c0a48321009e28fc518815302b615cc43989ef077a11941678673088a2bc4216875b018e0a1c13783ed0a5e250c5ee820112761c04250893512461db432e838111b6234c423885f12ce20441cf83db0a9622cc31b8635003633d2161ca3f029201641618ae893df017c4de815a90e7013c0a483210f3627bc439847306f22552439caf108ca21cc4aa49ef8ab228c40a489ef14822bc402c859f02b5290651883bc93df27bc51f4a31947e0a2c5184a3f82920c846e68aeb08ca0f024f7c14905160a1c05b89ef00a6054c518c125076e292c04649ef8f3605244aa800902420de46198ae88293365c0a4495d88e63224575487996fe2f4451f8156908301643a9caf113fd1996500893a8a5302dc4a241ef87e23322027c28f03de013c58182c4809f2c0c02780e90cc9013e4f3820d13de08ac1478a5b009e0934294874903de25746b88321085603cc0ae89cb0b3114a60f7895d14821d4c4aa88791ba1013e1478a5b077e04844f3820d011227bc11581ef12ba35c45208009005a00a412c804f02ba28c438784e509ce14a442085990c3a069c4aa8dd192a224d44a18949128a24bc491845f81c6117a518c28f1461373e2cc89449b9b0b140a4805915d113c627a84f10979372e10781fd0119372610785230c55371e4bb8c6a9b8b18a431385210b45346e0788d1a9b87183c3144dc18b2e36ee290862c9b73138c28f86291b67075c3074097812e26526d7cc170c5136b61aa8baa965326f45944da782fa0f9a6d2c5210e49367e29b81150abd36661b48693051a0b1a6cbc36516fd363e0d480270355362e14480089b0f017c2cd815c9b0308442394c81864233f40ff8aeb08d90d7e1bc8cfd08d9051e20d8d4904ae2f4c14389e9028e04941af413f827e32040a04a83879a08ec6bd8a83132135c61478ce8976702d4397850f010126ae10981ff011a1c3414689aa82f32c7c0bc808c81c303842438bb304811ee63dc89849ad327942384ab581562ad26b0c521040a26f43164d59885a31aa6abc9c901192bf65788afd19bd311e397872b0d261bfc2508c471979350e2548d430b22310c30c85689a8717bc0f385b31a8604fa6a8c69d0a4213725e7c8f30252158455949f9851a27e2074c0e902422f3a51bc01b00320e822d7c03705750f7e21d876d070e2d143d683df14561fdc2d783f302d927be51b812113dd353e08289c29a9b27941f14d4183fe18243154d3f86f621ca697c69d06f22bea68fc08f00e5340e236846f141e2baa67ecaf104260c8267cc8570eb933d60b2816712c933ce255866894cb0dbc5324cf186460c6c05189f499b312a43514cd789522bda66ac5910c450d8e1b1872a911f07fc109808c85e3104468c85ef05e2223a660c52109b532ee293862a980709e402289910572242411c834f18052da65b4884a951304141d38a890ad932d6207820b08e125b64b684c08c43149c3108ae893071d9c4c14caf841617743144c1b8d3a306a656c05d059132a651d872c994b101c1ad4c9b881a0dc4236821313c930b6092815685230a444e3c9bd0252271c254856b052a30b25c3c087170d1896094821102b6016c5788a6e85231a444de852113e212a462189c713f6136c247829109d20dd457b81fd0c49323e2908c16991710741058ba09857148434885910952) (ReplayFast.packedGroup 6 0x108c37743c192aa24d407483c1125d04f6222893b07022bc409e8ad912a2275c4a1862f0cee11f4491833d07e624bc3af8ba308461bac1158cf0829b24d4222893b07022bc44ac83f508ce250c2c2814d12a218bc33b847d0ebe08ac16384630b7606e2233caf115b234ca231c9430ce6254434f862f08fa0cf44978b6312b206e42e385d106be0ee62108922867b0fc415ec2450ebd06e61fa8767128619cc4a8869f0c5e344c23e87130c822fe43af85310a661af43658bf081b303646734159842611ca09ec6990dc60cf4397401d81aa0e0431782450cee0e7c00e8cf9107903660108935125231ec1f1828f06da248406c892f07761134578844b088a023c49d81b90f2e084c67e84211246056431480d50c5a17dc2b9858b0b2e2524307894309ce128409e87110216043c15e82c70ce60ce43df814d0ce6254434f862f08c21cac4b78ad4857b0c4c1b18d3c82b30cf405689c502b106e649785510f2e2bc422685e10bb2084c274879512aa149c36d862b06c6183c35a89a1142904f63cb80d507ea0e0405584a10ac622ac45388470f8a21f41cf822b058e0b14339803506721314261813d013e13b40ee879503e1036606c8d78829b1e5c3ca8955028f1a6429381358e5a1cbc358865081b324d4202853b0156248431786cd026a33a449d83810ece051c46288cf1192215c4cc8847121634743bc80d501b203242d586fd0fbe1fdc6ae82d70371051e49a82450c5e18ec17d84630c8a250c33982c7198a0f142d4826a826b1e5c49a82450ab21b3431d82fb0ee602ac3ca895506be04d42268af1088a119c56c85270856250c2f286770c52311c321860e826b0ee423981350426071c001800704d60b143c28062804300845e540fb8af21b34665402186da24844948c7b004236c44d089490af2097c4a8822b051e1d541dd83bf15e2041415e894315b205344aa879501db256420f8c80804331ec49483e306da2484163874b058a19cc4ac8761028e1d444a280211a920e8c558892f07da34ac49183bb0aa62bc402e894280431d44076802101f626845bd424f8bee18aa0a3cc7b12520f8c1b68005058a1d2c4ac82c71242093c67480631276051c49783f909e21074491874f125e250c4ac87610ce625445e585538b0a2dba278cc3f17a5051e20d8c3f028d0f8e63d828f06da2484494837906d6255449783e30e9624d42788b66839b07342dc44f1871e32e412288cf10ca211c278893a87c725641bc8d3c8597181c314428f98f624a414782cb12850a3e147869514b20f162268af115d62b5a165c92906da06c425882cb12a20f8c3a883c5125e12c4165892112a224d41228a591ae224ec3b6842d12a21a04363893507020fc469884f1107a210c42b896b04c60f6c5cc864b13ae11ec2408cf5124513c649a83f107020e7c3cd80d5159e3202165c28f14b21a3c6338af1193a0b2a1f1c36d125206c41e2892f1ae224ec1f189350e9634c2227c845108622744b58c9087c725141c0824507e231e4547842e878b34c438983c18846272c64041b192520a3c4aa869303620dbc021893f176a33944d083c0836324a44aa8693051e06c46678a3b058e36c44d08c7b0d262ed41e0c4ab134d06c6497892912aa1a4c147836d0362010c49f8bb506f20b1c66283c507820f3e3a48586878b26bc2558ce304d50f062c58693051e0de41af89a1198a29642338009077e2bf4228833d0ace18aa0d8c93501562554349828f1242251463c8043127e35c45da83791276250c16682c7198a29641f883810b0a0efc01a822b00c610b4082839f011e20f4422876d10ae26b43f7889d07b60f6409e81b105a60b643db88bb11d61c1c3c98b1b1762185430143858aea038c4fb42598d3a09621b6c929001631ea188c4ab0ce1013e1078059016a057402781a10c59056629181588587206c446425980be26f46604223883200c43a2420182ce058c4d841ef80a6330a0cfc5270c590566293869e824311341e040e9870207ba027cb2f0c59006e108859902b9002e00589430242080c00d80f31b0d006e090829d003603a46d88935193a2544027862f0016250c49e8949128a14bc0ac8a2904460934568892f12aa32e4462819f088a218c49d419f824205645318a2882b30484101800b1286017c0ac8b29024a2bac5d2814d95e20edc56c89ca82430a7400d80e91b6224d464e8951009e18bc0058943127a25241158923024224ec0a689450a5e038c0a588631079053614e801b01d236c449a8381193a25440058943009e14ec0a680c70a52088c1268ad1125e07bc4aa414d8016250c2cd887917a2112c4ff412181d2002c4a1801b024200240a6802d0b36113c43c414d803603a42228923053a36c4005894300be2be40a6815993ba2dfc0a9414d8016250c49e8949128a14bc14e801b01d236c449a804f14a204140a68d7f0bf615d461b855e829b017c10889bd12b90486222801b0016250c112822307c62b442088d3281d3002c4a1893d1292017c00d822b01d232340908935128a27745bf89ef02a6031c07389230aea227c423866502970e04524400b803608ac02784b1095a002c0ac812916ee277416189e912762dfc0ad81530ae6164c063802d128a2f745148009079e24d44918afd19a610b422680ab07020fcc2e4808f0c1617dc1cf876d0b4e)) (q (ReplayFast.packedGroup 6 0x5dc20781aa802b1c4c3b085a70c761d6410f86c10da220b4443888510de18e43a7893506fe2934202883d108626b44188a0b0e9a251414787b500d200545db89b1037e23da1efcced05420a9c1ef890f108e1e221efc43b070e010c49f87530e2633b43b087390b4e09e431d875905520a9415082a70ce609c413a879d12ee215c4d68a1f09f224bc3a786e706e624d439383f511c21bfc51583db10861e4c05c81b70ab61de435486d305be0f7c27a84fb10561eec3fd80df02d9156e4d68761008624fc49786e706e61c9c37f87930bee057c2dd85b889f325dc50f885708760e1c38987610b4e18ec3ac83f90e9e28ac1ed893505b206dc47088431062156c368830b09f21de22adc9ad110e22143d886390f2622dc431855b0c051e7667682a1054e20f43c4c8e114e51e16482890f10ae20cc3adc0d906151ce639c87538f2e33b239cc63b05520a9415082a704f209c413a826f0e9a1ce43ca845a8e73251431d8043127e1d64339895516b627b4274851f0e5e0dcc49787390962359c3448d2b08b614bc46f89350ec20dfc5268405107a210c4cc883110121b0435683068e73147c3978373125e28e460b89450c76250c3a389591a5619bc49a84ab06fe29346a08609108a15cc2c986290fde22744908c790b7617a43b48b3d1245095612a892e8e6f100c680470787020fcc680425b84b624ba37eca03053519862828b9f0cc21352377c09f12311b8e6e5862a8d4f04a41de8bcf00b62bc233dc387087628aa332c11d175a1f9431b827310ea2f120c0c63703011976590892e8c432e8c49746158eda10ec58889a90f250e263ac8443176e31a41c4460b8d0a161423e8967118e20ec3054017808a1a142c2847d17da131c43d8967118e20ec00b460b802e151a2f1c373125d16ae2bf855e8b531034497459f926a248c4a2893b12920fcc1c2459b8a421a44621433b88de11d458981d3067602322bdcadf05e60cfc3354563884624ba2a9c0d514a5154635f86cf10dd14e6299853112c906c60d8893689e30fdc3b68c9504c633d226fc7a10a550c4614989db062113261c78ce11241119e1c7846399b624821f1c021126d0f16122864a87832e544b243b9932a1104039436d9b2e261a1afc71312561a74393432b8e7e1e7a190c5e305bb323c6e042c18b2e30ba00bc73f0a6633fc10a400f801e005c15b428f87162a7a145ca3908e10a1e5bf837511e5091e237824708d909fe10889bd0c4a11bc23a844d15e202cc6e48cfb0c590976195846c848f07fc51c41c7841617946e041b98d4633ca0c0c27313e5056613c8ab4829b00443ed4147869a2a32076c0bb022214e206cc06d00d6028e1c387c8804324a41f18c7b00420a2c00e814d111e028c12b82bf05820974076879508e60c844aa8af1083a149c5d940a398f624a4010828b029a223c00e828707c60a3c1b689210e9625640ac8949014624ec06c835f1a7903663a5895901b2223c0ac894915fa1d444a2841d1246106c49780870e9625643b0879508e625540a3878512a2250c2c2867716dd05663a589590ec21d444a2857902b20fb420d841d125e248c07d8ccb12a21e5435c847312aa25d457841598e960d7c699414d9ade007209ec7971699028e00e892918f62bf4010828b07c60a3c1b68445081632fc599874f0ea21d2c2358db10146060206cc3ed07f636a41d140ad829624ea00ec92906da0a3c1f18c7b004200744a2892101b21d344a2893512a204f46738945051605344a184ad0f2e0fb4137888f08e610b41db8af1088a023c293893b02b2248c06a81b9015a25220dcc3810cee1d8431780ab121a236c469884710be204456a83db145614d429b823508c2058c16e84df0f49056621085e5125e18b436682450b161e744a4414d829a1e5c041414d9a7e2bc209ec9450e9225643cb835e81b324a41b6828f07c631ec010801d1a6a2512056c58b0add007600e8d33003a2564490893505161e5c3b080dd06be0fb4447847315e211140a38d3f0a4e24ec4a88943070218bc2c2867708fa02b419e85d101a70ee449740ad92a2250c23e8677070206e465b8bf8803b24d41458921015a034c49780d9003a020a06cc0dd10ca24ec069892f01b2275c4918773051600741238473016202340e381cb08b617241f98381048a052c1c288451292227453885710ada13244a140d9870219cc34e869912862544317847d06790076432893b13ae248c1f98773085a2bc40478d3f1286007422d40d388462b2c3758ba315e233c405880d2815b02b4432893a815b24d43b9892101ba0f0422d408382b2315c239402198f60f8c147836d124224a4010893501b2251463c83bb088a24ec0a6813d0782254404189430d360f12041c92907c631ec1b6828f004203644a2893518f20eec5788921029a10b4222893b027a0f044a8827f125e023c04180ac84ff096c4368462815b24d41c083f113960e7c640883d108a109442b89230eba01b423f803b0f65020e494828f07c631ec010893501b225141b68c79077624840a6813d12aa19ec2c2842d088a24ec1e089510e021db41c08af1011e02ac1d2822b058a02a405080ad08c624bc12182331396320421289230eba216c42c8899122a1e4c2fb8629010616ec39f8d288107235441a86590a5e14c429987ad04fe22d4041860288c7) (ReplayFast.packedGroup 6 0xbb44974317862e24ba18ac315125d1b86370892e8df30bec37d46db85f61be203bc077125d0dae1b5892e80f70bec03d407f85f601fa17ac2fb05e90bce17d82f2885725f4497431d863a24ba18fc31f125d01e603c892e84cf0bec133426b85f609aa17bc2fb05ed0c6e18d892e86470c8c497442185f610aa20dc6db125d0c4e189892e882f105c497424d849a24ba132c265125d0dbe1b7892e84af095c49742b9884224ba11cc41b125d00fe01f8bc0836b09e4022899118060ae448482391a960d541a787ad036a1efa065c0cb15991e962168d1f13c91dc62c98626886f2f943bc435b8a5e035c1c383a507e60d6c0f489a303c6077421b8771132918fe3b385d10a9e227c44c8847121618fc0a547a181aa0f2447b463f8f4218fc4e747a19132242c44a8235049202ac3b38381139e266435e86cb0a711e7e467889f01c62daa172c2e5125d0db61b68b068b3b08d41248b44838307042ce4319863224ba3cec5311b221f9c44642ff87f21d9c1c3827914ae212c4278859120e1ef41ec877905fe0bf415940bf82b602fc0ae478984221e16600892e8de7148434b872e801f09e4580823f11b6211c4298825001e2a8a211c41107c9003e007809886e71bcc211837310d22d8a394c88b0ab91bb6578846c8dd712a433846e7870e2662371c6050c4d18e639f853d0a6614c4481875e8b3f14843488c16867b0e0419e42bd8c5e11f415e457d8dce24ba27dc52500b6137227cc5210dc507d63ea880d03e913d64a186a7129110362248da685bb1b64358867119b219aa154cc5d10e10a9e1b9840d08e10a8629089bd182e09a621885b30c55094e1be8728825f18ac3168d410c0a28e465a812f0e5d085e21d8792828724443c9401585520a84153867304f209bc021893f002a2544341868512aa250c134892f06e6050c49a837f042e248412989590f2e148410889bd08623184315425386e62d8c21186eb09f61d2419987270e5e2c9c386851b0a4a2dfc274808d08e216cc22481d31436167a10bc935008624fc1b9813904a60b744ac8b6308461bac23683330e5e072459385210162085a16ec043127e0dcc1718bfd05ba2522171c42d087611b4206893a85bb0dfc54c884b12be23843cb8c9b1275094e021893f06e60e9423a847307da108c210842d12b2248c3cb82dd03d2251455b8948828700544a8868312aa010c49f8269125e1a144a182a9054e19cc13c826f053a050c12984f512420b8c27c44f598022dfc386866a85c7000c49d876d08760e1c021893f08360dcc3ac83a502722a64426891705c619b437f87930bee17ec2908c170c5611c4314859716261f3403084d685c71d6424f855b1795094e13c8673054e0aa400a89510d062554342894304d2050c497826f04a624ec21d8387008624fc3ac84f5001208a45fe82e312921d443378945093e156c4908b7f1801156e2978111153215e448944f592760e1c20d8ba7124213e40888a9910a2224c3a8866f128a127c57042dd8a760b720a1c92f008624fc1778921146a0dcc0a185210e5e1bac376895909d206fc4918751128a0b7661585d101ae156c4a44143925e010c49f82ef1242106c1b9826f05ba11c45fe81db129217ec2be811102861fa44508861079e251216ec92f008624fc1b989e50a4a1cbc375858684d309bc13c8673054e00544a88685128613d434189550c7209a44918043127e2d3416e89210f2e10c62908c0e85bb254427c84090ec2010c49f80fb128a1e5c16e4269926a010c49f841d169a10c45fe82688863080c68d426992921dcc17d8043127e24840888785086224ec50f879710a2082c0e38dc5112609a44a24431883a2c7c1f4837d0a4a081c39781ab0c861acc2184785808624fc0af8b710ec20e1c21d83f9143e255c1ed463989ea24d400a89510d0a250c3418955054a0a8415382790c72248c5a68785085a10ec49d8043127e10741f2819702de0a2a3c2c9510b761e2449d83f90f0a276468847898086117449f478592a21b343b08043127e10741c383f91a220c2c482806712ee215c50f83db02be1e5c10581c7185606944a480f10222248239cc70909d118e62dd801512a20a941508639127610ec1fb873912b21b343c28d108e7313d407c4737914a1e4a31cc4f5002a254434289430d0625543398279126a010c49f840b027a148460b88ae8ab704442bc889717d513d600a89510d0a250c339827904de13d427ccbfd129113d613c8673054e00544a8868312aa1a144a184f512b2358c021893f002a2544341895504f219cc1538685128613d44ac837f055209c4137853b0a5e13e42ad89fd09f61cdc49182030bf618e445588470dca2a8c49d80c718a629a4369c9ed09d118e63ac8bf71b3e357a27dc521042226f427d455b8ae635fc290821109f7291431685db0bce13a227cc53b124231e40888579107d13d64a8837f008624fc3b086cd131a10143cb883d12c21484450890b182e1de42dd8dc10c5a18a44a28c2b137a0f7e2fb894910c2248200acced0ee6005469941bf881a082c2ee8177035601d458f401599da1ce413c8043127e0a9415082a704e209d4137875307be24ec00a892f06e6326a00ac93b0ec2010c49f8673002a1d3c49a837f149a101442189611062242c185877900ce16ec3a6866b128a1c344e7888f1246))))) (q (q (q (ReplayFast.packedGroup 6 0x254412289450596250c491847d0b0a294c4d0c44f108a210c44e896b0a9619221a5c70d0e4d0bde17b834a933f10446b4498d8e5e1cac350870c9267181466a46e381ae035449942cb98f6109410582ca815b31ec10880ad084a0b2a056c6e30b2600742ed8c7b08621d2c3a487e50e8e248c4a889351292250c4a2824501c636dc44f8783108e02b2478c60713490b2e63d801d0bb61e0423a8a390e460b2a3c1c98d18f51b8e00e85db18f610c4108874b0e921f943a384e30dc618b431385270c0e16dc51c87831246254449a89491286251412280e31b6e227c23a8847082202b23c1c4250356363c03f42cd87a62682061c0c30b710966349852104b2017c3968667059918e616b82d912c9007600e8c7a81b710fc3c940379b96164c569401d803a19cc64c803706f213c439789430a3e13a44788b58806f326400e8673125200dc3a389510d0a250c29083210b3e18e4615872f128a13a44a48a390bce308421886291b720fb420f89210bee075449a83591ac900de3b9867908b5007600e80db006e248a2e7c6d916ba3554513453d8b26182452342bd8e161e0a0c5c21108e9036e2f584251a3100de00e86d90e9624d43a4894501c6036c01b8021125224dc1bc8b5909e20dfc4a1858512420844605893b08ea0fcc2b18747057a254201bc77308b61b643a589350e92251407180ab0d4a08fc4c6893b0eda0e041f9814b107a21144218857113a25ac29e873f0c5e18cc5ae82d107b20f7421e843f02ce05944cf854d0b9e062c67a89b1006e1eea4cfc47d0906121c3d3453d90c614f432340db81b624ec4c6c411115d18e629086911489036e00e86d90e9624d43a489450d4a1dcc1f980db1242116c31c822b047e091401085630bc6119c49b831b17720b4448ec83d10ae19ea31cc3f30702038c22b87730e260e7c41e8845108622744b585b114ea120c3d8891d0f4513c61bc8c1a81b71dcc22d801d0e92084435280db0ac613ae2f1847481b718ec49a8381128a038c122839f131a20f44228843128622744b58521086216c453a85bb1a5e120c24388230a9224a444387ad17aa14bc16b8221129209cc615401d993213a42f38c2119ba1d1c3f283ed0822107c4918951127624d41228381003a08442188c77128615cc2cc894501c6263200ec5e70e8e2544610841f126a104449d83810fca091466e892307da13ac49080d5073e20f4422884310ae1fbc44e896b133e1d244a2863901b616c4278886f087610f421f89370fa200741e98bbe8c73179c3f2874712a209141c0839f108625ac4cf883d09d615cc2c2863918ee250c431862f0b3d26860108cda933f18c435f864484030f6464a82d3040125c606e85790a5e25c4563436586ca11aa498c0ab0eb224c24caca391b011f6e3b3885b12160f641ed877905a6059c0b187da8a971cfc31e854a9323104458e4897848a225a4c6c47d073e1d7c422873f113a33aa4c3c0e314a525f6423814a92eb1384415496f8d522d12007c3c7001d25761b589578ac611d249ec62d19f618aa079c0f312451b8e2ed86e28027004c69c46f18de2248a2f2c5e51245086e10d8628925f101c2e880e317091b261ab82370d9124b62cb859f1b7524ae1058922923324ec11f8b369183223c15348af915e091a07ac0f500a6057241dc76f118106d62b1862116fe112c1b0846c819701141e680cb0369085646389671076032c10a4915888a0a9a1acc3591299244e31686290c0a168a488c5911a81241e38489ba8a2f147c28b4903947232d22b4c58b0bb21814313888f0ad212b44e448f9887603da479c37d040e23ae5898470919703742e884070a9e267c4a648bb887624ea3edc7b7043d1e363c688628cff1b3423e80dd048a012c3ed87430e7e2b8c663404b848a1b3444f889b108e25ac0258cc683670e04022867f07a608dc52e8ab90cde2114421826f0fde1ef4158814106aa0d3c0d98baa8c2703741e48612915f279410988ae91631b9449d48a788162222452c0350a85224e36584830b9a31c432448899126222441048978d9a2a1a41bc43b0eda20da449c46f16c2208242ac3ed1639003e33c800e8f9b1bf4166414d8afe14bc0a646ad81c618fa196c23f0659106606a8ca485f3001417c831c8447021c21a84190446141a2aac3810156215c4cc86ad103104d609a80828003000442a402f8aaa00bc3e648238a66033c2a440db890e036c53a413188fa01142c2881f1046259c463860b10761fbc09888bf17ae173406589648af734145be437386e624ba153c2a7125d0b8e171892e837f06fc49741ef83de24ba17dc2fb0af51b5617d86d4809f0bec027486990d224ba1b1c363125d222e64d892e910b2994497487d99e224ba177c2ef125d0ba6174892e90f32f9c4974195832a24ba43aca35125d21b652a892e86e30dc44974865940e24ba37ac6f5125d190e17d864290a30bec63a45c58b8a24ba420cd2d125d1846308892e907f29ec49746f18de224ba41acd49125d20b669d892e82ff0bec0bf42eb85d624ba209c413125d206e565892e901b0bec60f4809971a24ba401cc07125d1fee465892e8fcb2d8c49747df91f224ba3eacb25125d1f3e530892e8f93200c49747b3925a24ba37dc2fb13a901d603a892e85cf0b9c497430f861e24ba1b0c361125d020617d808085db) (q (ReplayFast.packedGroup 6 0x8dc20289230ec21de43cb86d1196a240c1a68a9705620b440068304825f00541d28043127e1d4c49a88c3025e248c20782b9091624ea097c3a50ea624d446181c707da00544a281350d0e010c49f8d89128619cc071880b1b1a24ec41e88451086258420885a912ee22743de890b12b208dc55a88b90f2e1d842e881bd085a11044e78c7d0d721b043688949025e12ec158834d06aa1c9c4d887090b4e13a225dc04509761e742a4412f8ce6147c28b8c17069a04bc15885730972153a09ac13512c5202e47e88f513351d4e31d8d2a8d1317742f484e889172da447e4135891624dc00a8043127e04d433986890ea624dc290801d137a1d3c4df84310542256449a8afb16b613a4461863f069a178c3928661142208dc01a83fe8d1304d424589370eb2071c4a28043127e19cc490868912920aac5394689853a27ec3a3800512b21e5c14845619a5624d2245c1c7128a010c49f8135096218ec339829d0e9e116c49a876112c61c4c34488df11ba21ac43384a50ac2248463c84c90916252440588b11275122e0558579091617ec64f448b8962167c290848b0bee36bc2dd8beb113e211c4bf893b088a354c153448b8af202ac61c8c4b0b9a22ac451884712ce25fc4e8893b091611141538405146d158651689e7010e14942b08797107508a6692822892c71d1c699491d8a46137246cc945124231e446c89d085570dfc00a83d301ba04442bc8b5f055630ea09ac63b1a5604d248dc97716f120ee4de893c8ca31644302862a8abb1de451e8b1087c32e8462f8246841714946364135926a071c33e8955008624fc3398ced0ee604d43cb87550a4208444de84310c5617dc2d98b5b15562bec509872514720da44b186ff0d6a075c0ea83e112760ef449b88c30c2904d649a81c70cfa25544a28043127e1d54339829d1242132463c8135095e252429785790f2e194449d838107ea2ee40f28b9d158e20f432989230b7622842ae820b0bee3712328c579053a14843288a3906fa178c0ff8237080a293c422889d08b22fac4e889230b7611dc207816f09ae363c03046518a421bcc39686b90afa1b5c38882370ca2022c5438903124504d649a829d09921d84405893b0f2e16442908d41107628e42238134916311143cb883b8b2214846a089031472248c39785d1080e1ae42be877913022b0a405c29d099224843b083f51772258448587970b2214846a08a390e5e1ae45ad87790c0a16ec31143cf924213242c18aa8838f071c33c8d78838f202c1e781c70a4220ea0e3c80b079e165c021893f038e20ec55b859f127a18ac22681d50779154e49a8ce10aa5071e40583cf008624fc339893710761d344a88ab7038d20ee4aa86831af11d6e1e38bef13090c863a88934838f165c2cf8521038e0c846e0893d0c56248c4ac85bb0bb217840e881d70ec22bec274834d0bc61c24366823b08121c943bc8c93120a243c49d8857106610ec3ad468792861a1c4aa480b8e9a1e9a35bcd550d6d200e1fc893a8f4f250c342895084a7149412942918a42167c25485910522136c316806119ae2aaa2efc5df12451e8e20588ae8f1b2f7c4b247838c1202323b8c40514210b96172888f08dd1cd61ec83db05be059c4ba463f880e0fd42a6cb711245100611f8c7b003a2564384854d13ca24ec20084608a9b149c1be872a88c30fd448e88e088030b4435b420581c625120dfc24512da2a9a056c53b015a20f40df80c718f2038c49182050bba1004314852718f6118449d8177081e2c7a230c6e50572178c0c544018bba16dc0d48c7b0572103c45842cb8c0a1dc20dfc895107a250c23e801d12b225fc6db893b12920b2c490867f0086161449f854f037e174449142cb8c0a00744ac897f1276164c2b68129126e0dfc4b48cc7080230440df893e815b250c23e801d12b225dc0568921059616ec2ee85b31246038c2308c7b05de24ec31f85730aee25242b681050252287c49b446181c61b3412289870096210c2a6896b18910b2e056892111420b2c49d8c7b0422118422e892288c300744ac8713080e038c23085f70c0a25242978c1d0aee202c39a81b088c318a431385270ae6279444b82a6859731ec1c0801d12b20fd4056892105961b941cd85e301c6248c15c8c72859702b44908211003a25643b383f510ae25dc23e838f0c76258448584611446008449489370aa209141bc82ca8aa31734365877888c32584485884312d6211444e801d12b20fd423e85a7112611843138605129214bc6db85770f19118623e85730b262524297878d1b6d0b2e4b0890b108a227410883810ece0fd40c58473057210b449183db117a174407189cf02c6153435e879c815b215c4bb847d0b4e02ac00e89590cfe010c06e894f0b0a24fc010893706fe232c491820b037e200c2ee82b9127610b41fa876712fe2f0c1ed88b907b2309c421815f02da08740d587f70f5a019c230803b0f7500763898773003a169c2ed874718f6115c3f28951015a0b2c2a8891b0f4502b605689210e92251400e85db18f61d2c49a82cd0fca1e0c49d83f11772211444e883d0eda31e43a389510b4e14843d3859f0c5e218c297893312911e9e25888a1070202ac31686290ae616442fb89490a5e2744517810b116627f441d87a6859700742ed8c7b0e9602b44908935059a1d2463c87e50e8e) (ReplayFast.packedGroup 6 0x29c2814225844a0c32129c67d126e251449a80e304a50c461988b46860b174c21942c1926e25444da892885731cfc3a083ed0ac610941228ac512450ab61dd825d07790aae3178cbd0c8a19244a1867308ee0b02154c245080a2a9c152c9811a2109a64a889430f4e11f454282b284a70dfc461823706ae0eca110c0d703ce064a0fdc9bd0a42084413441ed8ab212c402f887319622bac0fd8dbe838f262c18e418b86f2062a0dec0d5158506ce49a893719b625a20d6c23906d60c620cac23b0c660b5c1c688bf04420a94183413589be1c9207dcd0b1245036e1c780f912b235bc63d87891a7903660d689228057230c494400d808624fc06d8921026a24d407d8923001a254434189550cf2071c4a287a70ce62d342e888a712760fec01584a90f2e167c2908785137a10c4150862b04761b34688893d15f6243c0d781d5069a20144198157060e2d4406382d305ae07d44b9402b808624fc00689510d06255406d8921026a24d4453893b0cf21e9c0e3867301b224dc4f38525041a016c1be88ef0056135a06cc01501f6248c0e38945001a010c49f89510d06255409a8b4d0ba224d41fd843b032a1e1411d86cd1a222414487897710ae20cc47e80d9055a0c2a0cac00d0f4e010c49f89510cf21a0c4aa8135169a1e5c2cf413d8e1a0d14336413581f6248c06d8921001a254434189550cf2071c4a28043127e1e9c2588673015608fc0718135126e230c00a837f1546202c41e884512c224ec4bb889d12160ec41d68105085a04f42ba894910e6270a09ec59f003a10c41538959182216ec68841358d4e252442a838f124604f4290801d08620a8413f895915f604d42f1413d8f2e0e144ac8381132224ea09ac7730842111450081250f2e265207dc0db124200344a8868312aa010c49f87a70962080c09a842512b203ec49b84f50ab21e5c29089bd1ac224f40d18c2c81f7010c49f8135083a24d41f680fb127600344a880150eb504d607d80db1242010c49f8203001a25443418955163a23cc49b801509d6345449d8203025e24d4078833b034a2e3c428412f87e21d6a07dc043127e00344a8868308ba255206dc043127e00344a8868312aa036c5a680fb126a102c3cb88ae81f7036c09e893b0eda036c49a800d12a21a0c4aa8679038e2514021893f0f4e12c42cf801d185625645c989490a5e03ec49b8015070e10ec1e6855b18b604bc2528633055104be2bc852f0272247c62d884b12ce152a07dcba119161e141f680fb1245036e09c829d001a254434189550cf2071c4a28043127e1e9c05584c918f208fc06d859f003a30ac4ac89490a5e0aac2bc8937025e24ec0f2863d11b104be22282a7080a1b3444b83a11246210c65a890310620d345958a9681b704e40e38c79053a1324055800d12a2010c49f80db025e10b42228937002a364a097c29d001a254434189550ce61e9c021893f038e04e463c879712b204bc06d8195193204d426481bd12462b0c0d98844837b104468541b38f8219cc00687a7008624fc4a8868312aa071c4a2813918f21e5c4ac80db026a10442e481e7080606440af83e4832b04d42088139053a1324105878113ca16ec59384231246057c0f38ac3080620040c841358822178c04d820b0dea0234507899e81b704bc14e800d12a21a0c4aa8043127e19cc3d381c7128a19e409c8c790f2e25642c1823f099202ac49d876d07020e7441e884512be1fbc44e81ed172a10a42a589990a5e25245028bfd0dfe1c3413780db0fca178c04d856306e62c9c215820b1246204c6a140db935a1db409a8195136217f406d4195869e0b4c21e8334826b1afc357412f801a25443418955008624fc33987a7038e251433c879712b202ac27284e713e21c2436c83331292094c5ae83690bc60aac178893706220bca006c74f126a18ec22d812f001a24dc09a8d89038e1a1c021893f0ce606f431d845b0f2e1d3c49a81350d0e15f411b8b5b0dae18ec22d812f1b12003449b81c7128a010c49f89430ce606cc49089e7032a084404385270d120b2c4ca8caf095616dc228866f14520edc05081a6836708dc35c83ed1b12071c4a28687008624fc4a186730272161406e8b8b150e076c491840f0d1224ec48981b30a4e1c64255866b0c0a0a542dc8171011906f64a28943053a06f449084c918f201142c2879704ca0ef41dd810504de0a540a080830fda0d342f187bd1ae50996578846504ab149c39741bd93ce0df439787970a4d065649189350ee61ae42be8a87084215dc5bb8948825f003449b81c7026a1a1c021893f025e1d1c4ac894512861d3c49a8b1d124231e42c28ba103b629b43f5895f128225fc2a6412f808624fc09a8687001a24dc14e874f126a2c7426440a18142054a006c1350d0e010c49f863b038e19cc1d28015025e06f4006874712b2065431d8d2b126a122c3cb88af127506564a283a50afa1d3c2f189351186202c3cb893b0e5e1bd429389e5118100361d28923057200342be85e3032a0c1412a826500110c1632787cf1b560c8a0cac5e30e9e15f43a389590006065432787cf0931065649a822b032a24ec5f788e0832b178c0ca8370857318ec0dec8c30ac1003631d8561124625143a38959080a2844245883d1086258449d89770f7a20c44858ab5117206f42168441001a171c4c98902801b))) (q (ReplayFast.packedGroup 6 0x1d1c00e84bd0f0203f42da85b3027603142b880090b42015c4e982ce82671c3427187470d22007414b8007000a12740bc820b0f0201842d984d909ae168438f8133143505e638d871908ea35b426b40a981621a44334870d0cde1d2c01985a709ce138c3a38749003a1dcc58e8a9b124233840bc87e50f02203435c871911c6088c2b985a1044e2e842b881db03960234054820709ae1b8c23b8b4d12a22514494893b0806249c1b38b91055e1f4a113c3b704b9088e2698ca109b505e63a58a9b163a248467080b10d2219a438680330e9200742ef85b50ef616cc136820b00aa235c50d413b86f2088c596808c80ab25144a4893b0e0e24d2019c0b10d2204ec019800300aa290c274851b0dd2285c1058781082e1c3428284d700c22c7414b866e80ab04ec3a480b10d2201543338a1709d21b64186820b06660bc417d85e280ab04ec01980b10d2227b427480b10a361a4437487250e5e0da42f1841704160fdc3a48747003a1dcc0bc80550e7a0ab209dc74901621d1c348801d0ee6099c254822713da13a428d86e907ee082c3c084170e5e1d2c28285e302760ab45988b4c855b12a45a689451292100c4938384844f1a441138667061a285c274426781621a4433480b10d2211443a387730e1213a428d86e90416105c39785e30cde09bc1138d4d040b2d344a88929127604bc49b414992a224a449d8937025e24d202ac6ff0e9202c400e849f09520152019c74901621a44004820505e627b401984e880ab015457882ac80ab25144a4893b126e1d5c2fd8bf708761cda019c0b10a361a44374872f0bc61e0428685bb0e4a105c105849107ee1d1c3a4801d0e96099c337849f027624c419f8055084a00cc2b980c7128a05244dc433f926a25444a289291242252461a8936827702c43a387490d22007458e8af112420f0c2d081e719c21b8c08284dd006a04ec3f5895f0aa62542179c6910a56149428d84e90e121b6418682f10e4e0cfc17985e28a571a4400e8a4509d21ba424884170e5e1c9456d8667163a1684269420581621d1c3a48691003a27c425484e90a361ba41fb84910e4a135c26984170e5e1c3401a80550ae6178c5fe82970e9600844908ce10dc624d451181e708060d9a058c749016104d621d876d10ae26b433d82630f260b6416987a911cd03e61bc82b2816304d44a1820501f2138c3a3801d0e2625444a2892903620de41bf85cf082e12f429582b90162255a2e7c37f06f200744a2858108fa026c15c8acf09160acc63c448b8136091435c89a1089f0dfc550839f07e2185215cc24501c629dc20189f6840b250c09a87470f4e03e400e838f089e12f410289450b022544511894f14f211f424582b9124108162278205097b2b3c2ef8780889f1ae404d844f018e25444a28c7908fa038c1018c7f159e177c4678b1d0352211c461817714ba24ea227c29d0136249c35c801d12a2251423e8581129e113c61189211546172449b8acf16390dce0bb826c8567080c23a413592860dcc36c801d09ca1c2409a86730e962d643a3893512a22514494894f08fa184c2c08a231632248440f887b056629c444f82b99136211c4b58aa30c8e24dc15c8b1c856700742c0847d0db21c245ac80e301a22b3c58e88c3126e173c24f8b39097a144c395834d14720acc0d78da286e71d2c1b944178d26299a1b9c943126a25143a3895109d211f400e86e907ee29e4071889f1136211c4b5862506e6105c3f285e30a02143439783230ce61a4c11586470e820e7417784c88c4b007437483f714f2227c42380e3048a052c4c386159276104444482cd12410fde56783f70f01184e2dd85c90bfb2b3c3c045ef8d221cea2f6c6911b490c3e0d5830f07cd17ae11f8a2518fd17a611f87b88bbb12842bf84c28b8b09f45d5459f81e617942ab459d8b0a01145ed8a6c8ac3110409f41f98c4e30a40fc808c830f061c2f74421830e1082080c187020102060c3808080fb061c03e407b830e01ea0c1c187030503f60c380fc834b069449141ab8356248a0d3c1a7124506a60d4892283f307e4491455b8bd6248a2aac5e9124510762ee892283ef07dc491407580ea248a0cec19d124506860d0892280ef01dc49140ef81de248a0d1c1a31245081e10389228407080c491440f881e248a1fcc41d1245039e073892281e303c4491407980f2248a1fbc5ed124505de0bb8922832f065c491419b8336248a0ccc199124505c60b8892282df05bc491417582ea248a0b9c1731245032e2c280ca84030fdc10043a987f21f6a098c3cd02610d6e2bc835a813308fc04c40a387ee028a1bdc3a915110bc6178801c84470dec111454d8e3a24f22a4c387106d140e021861289ff09142ce44f989ca21a227ac40916dd07a61d281e889bf1dbc2aa44bb8eaa185216ec6dd05b9122e11f879e88bb0fd44c1445b8af2332a008c57900210f261e48a9484431724110443d956e30aa21ac4030d910cb64a7832c886726f427c41818eaa0602212c4ff0cc1108e20387a088171a344e340478172011a1ddc0e3128106f61e981bc835b095c0d64159878e05621b9c4e506e50ece2058d02875b26f4312438d8d1626fa1b8c69313f10cee057887c866b16a41b843318b0a1da218ec36f0b890c661bd843483c31a5c0f042cd871e0b32186c6d916b90a8e151893e814f) (q (ReplayFast.packedGroup 6 0x60c0678463003a142c05886b90b7625642748943126a176420e894501c61d844e7890b113231f44a4859315ed071649b895b127d033e00e850b0162033c63d80c50f1104ee12f86f904ad033e058808303060004285801d03920de4067888f0c3e1cb434c813b0df20d1443c40cf80a60de400e84730f0a1be434c825f15da07141a28005053502c60c180010a16007427380b108c607241bc80cf02a724ac1fc84748163142c00084e70dae060c05880830836054c63d81d9803a07640c54153800216ec00e8c7b03160fb409bc9591286254449a8d110fe21302058c69d00a60724058802e80a71a7429089b6805f26f402f8b29005e3542001c00300a60b14016815d02a6164c09b41c985462482058c1fd0c3e32a2041c0830836139c05880010d26060c285801d03921c8c30f85270c3a29f463d847508e62794102800903b2118c13584211b32039c585808c840b3314146808d03a6328c23181d9819e0fe20e4c69303921cb2041c0010162007428586f906de1a4c0c181d9058e0a341448c7b1116223c041872d08aa11d43c286190c3a14840e980d308c607340ab856b12b214a44a1893b129224d44a8847d0aee1ab20ecc18300020c4c12b8463031631ea058c0010d26142c00e857d0dae02c412f8c7b06f226ac23a84730e5a149c4f284210397107427440b18002072c34982c7051a1cb463d86190c3e149c30e852108e602c404641cd8ada12aa0e5c00103930de463d41c58e5a0b3c29380628307000414e8020809b2c74108801d15e21134293862b0b66183c6bb81a3161a16641088af1089a1114293804d030618ac30783ad1502296c47484ad052600220bcc07b1619000663d892902f200041e3893500330064011c21107f2091c23a8369004628e200cc50b003a0064067c7511619006600e807b01b500061088457003a256409c86b90b7624dc58e83ed033610b4578844508961d84293893b038a10cc31589430ae616642c98945129214bc3bc8a21120a242c42b889911922fec2a38951003215f45ad8263083a038c067800107ad071600e895903361d84222844d163a0fb42dd85b30c2e22a45ad860f12a235dc3e181a314d610820cdcb1d07da084400e89590a1616ec6c089950bc60df43918125033616cc5ad876112a21f0c4f3419b8c5607642cc819b0b6a2c320bcc01d02f22484670892907aa0f3449f893707c201ec11c41798a1600740bc8b0d12420696670892907aa0f3449f893702f70fe41f0417989920c82099c7a30a16007429d8b0d026628e423a85f1025d04ee34e8aed0df220d456487b28267091c00e81c900f61e12078c24707c21e8c07e89450a161ae42dd801d125611d43c2837906d228e40e7802301e2049c0638959129201543b08afe81e30e8c0d2802900fd008e0eb843301e2008c1d1412f8d7204ae4ac893b07f6030a093c9490af2248208fc95912760bfc49440fd8112021c22a8c82818b1d3c37c40c392b22524490876108b502c60e9856d19e501ee3a78642802f25444a18929002e248202ac80312b100c649d83f11269007e0588691006210442b18acf083e007c50b8055018632644dd807a81871a444ed84e905f60c3203dc01d09d227c43a480c480ab007c3a38031083e2b3c2b1841101621a442738055147217bc396808d00f61d2434880c3051a19b4266837081871a4400e80c5095219b4137814880f70a544ed844b05ed0156045807b01162d943a4801f01621a443348031016212a402a801d0822107c56783bd01890156018841f159e1044058801d176a265c2318054803f022c00f870d01621494046871f0a361c242748b650186072c23940c381161c34058801f0a4a023428d870909d22d9438f85b9038a11ca03dc1d503990186274817b023d007e018877d0e1a1d1c018841f159e158c20880b10d2200743b9820b082e02343a4801f0186088c337826f00c2168466f820480c3279c2ca80c4803f02c434880310ac62b3c045820b082e1d2439784690e1a02343a3841f0822007406180fd19be007c03d8c2508ee018426d85730b2a25444a2893b126a24a449b892117220054097406189a2018441c81270202055a00fc4910a22007c26b40fd818a279c09584510b42186c00440c38952199c07e40a986d20d2a045c77f006100ce273808b05ea1032018c0b1006212a401987490d220074054820b097a1e043a585b5163e030c1bc8a39018a2e845598227199d030e393847508da1c340e48af108a902a601880b101860de405440c38ef61d2c04d80b1006212a401984e70e921a44061866b101a04cc23a846d0bde07241a28af113ca1152099c01d06fa28e46a68b6504ba11bc1de80c503ed030e3bd874b016200c42548033003a1c34333871b08ea11b45bf81c90c1a02340618207077e04ca054c47508da0724348813b0e5a13341b880a882771c343338ad9011904ce058803109521d1c3a4801d018a208419f40fd999e031602a8929118624d2054c5250e4627ac046403181621a44334870d00622dfc054866f04de1d1c3b9888908ea178c1bc8204806302a405886910cd21c3433780330e9204cc1bc8031057e27ac3a240318e9202c43488747006619a406287190cde02a4099837909ae141c01882ce818b02c4348866f0e9200cc3a58669015204cc14483790e1a) (ReplayFast.packedGroup 6 0x100c122862f07c62564010846312420c5c36681bf0b96079c06a8845108625843e0889d12d6242c0c983130c921de403680710a760b9a199c93507c6250c4ac802108c606fa18bc93507c625640108463154d0c4e63c89450b06171c53f4103926a1d244a189370b9e0c3463c89450c26040a186c93507c6118c63c8aa0857309142e482b90e860c320c4c30903120f72187ca1d0f9903be0778390861b160459f421b8ab6036410d81aa829b252449a8937128a05341ad42ff9276252449a8937128a00c42814011929224d449b801112890bee00e855b040218a428086da85ef109c4a441f986d60b1201bc593006e068c0fc42f58a4e24f2179c0d70ba2161423e843685e311bc23681ff11050bae495840f08e10b9e3b2876309110b3e290893c858b24ac0698470857f178463b42af8a46303a156c955054b08fc34186c3125d006e2f2892b0b3203cc2cf862d003613f42678024854725444a187a708fa17aa14fc0db12410a5e5f18778841f083c65d425d8a42097460d428b848a117a135c3ab0e8200545ff426792a21e9c4bc894284cb2544341895484c30d14046425f970e11144ca402f805e10c2027c599009d0976000862284b32c744ca8421024a2802123c5210d2217b40008c18844f103c6a241c981a60722111c0c7035108160b7830e83431ac450240dd8b22183a008c0dd002106762ed8211059500460088bea8333178c175831b06460b9c0ce81a1033201d403b808d08e22c1400442018ab617f20fec80918be066a0fbc62900021caa0ecc16f12560a2a0e5cb1f02de02320e4c80903ee081c3fd86ec8363143c03e419b88da11bc1b0888e8307084c61e4029863e0c6c014807c82f30844315413380021bda097c58b129104ae4aa89510d02250a05ac0510a3a02d2090c05913c904662f2858b1256046406c411f842200040058b1d0252296c5c387c7023e29bc1a28a390a4e0134132872b09ca1c44345411f842200045c38a39132a01341328b230d42198c52d854c81e3099423940cf82422652062c0010e4d028e21d80a3090a0802027cd8108422794293804e815b25844648b348103108404089e50a4e2b7200cc24515dd000600e8959015a2d6c4a888a900021ae42dd871318f601ec4a18019126a101412282a9026e2bbc34281b0815b000463d807b018a00644a880ad1269031603d801d12b2000435c85bb0afa2d6c2ec841d128a031400c8934818b1024071808312c2242c687408392d22b0c1f1407b803a256400086b90b76148403d8935010615f45ad86970e9a10142d985b503f6251463c892108ba25c449d89490b2219446228d41111e279451c872d06860faa041c01d12b201ec49a80010d7216ec04185d90c8607ec63c85e308ba222c49d408392a200744ac807b126a000428586b90b7622a42748245080a1ac45778053125219e421e8949010624844b889450bca0a942a940838a42142c27486b10b761ae4000801d12b201ec49a88a9080a091457786730e5a28e41b48053125210cc0eb82a9033624da03dc01d12b200042858083019e047c03d805301e224a44a8812f126e09e406288a9161a0d4c49583f91775031635c85bb0b6a107432184130ec20312056c5d9015a2512078c01901061b5c28586b9003a148408f8697128a1cb41b4888f03962c342d9865108661e8c095407b823e2514290808300f61a5c3968a39015e11940eb862b0b2204cc078407b823e020c02980cf025e01ec494867912a104be285801d01620f843218b0d07f101ee2dd86b90106014c49487a3085a033c00e807b0f12178c0a989590ec2248449b893b16f20fec14f407b8f46020c02980cf000200742dd807a823f020c02980cf0b7600742ec85e50e9a24a44ac88a908121d843e1895080f7047c49b4019825e00643c4850b03b2007403d412f97961d3c067812f1afa2542097c1c5019e000435c85bb003a2564490895112861d8431789c108fa30c446288cd17f21d0c4bb889d07da0cc42a783e101ae24dc20e88a91506015449487a50765033e285801d0ea205e40678721025e139c5868152825f142c2748751128a05e4067868b003a142c37c8789038a16ec00086930ce616cc20e812f12b2060c24f8921125225444a1857101ae182c0228105194d07166b5892083072564490892912a2250c305847d008a360a097c179019e1a2c00e850b0df21e243a889450f4604ba0bcc7510106142c00e85210d221cb42f1874f087a190c58683f901e1033e0678751128a020c28585bb003a1e8c0bc872d182e178c51c874f0c862c341fc824703ae18ac2b989590ec224a44a8894300aa1e9c68b41798ea2142c00e87230c3e054c0bc8784819f1d44041850b003a0de40a9872d161a187c27380ce8277176427440c592760fec2ae4083803a020c28586b1018902c611c83e08107020c0c18c7a81070d2463d8239048d000604180010a1604ec0584183911e1e1209dc6b10e2e1c6c00e813b058e0d1c38c871118f6305c067c0c50f0902c604187190e361ac438b81830002142c00e8463038a062c6c08349016213a420e8943019e2b7402c8317059e1be41308080819f24d400e89590692084438c89e5011a075c31585730b3210842be893b128a254423e86ac81632b4402f86fd04b1020e0c18001019e07140298083095a)))) (q (q (ReplayFast.packedGroup 6 0x32432240ed8d26100c05580f7183203b428f888f051a02a44f686f881ef02ac2b9858b129207a4088878f0abd03b63498627183217dc29380ed129204442d540ed8c12355a064c0d506fe100c12280ab1332192425c84b70b1e0d9c0a081e3031a03b43df830905aa221a027c951126a0064012876107c60dfc05e8945008624fc4aa804f125101c64a88935003200943b083e306fe02f44a28021125225543668773048a02ac021893f0c5e03240388921062e0ccc23180d5107a2114421859700a613c446889ad0fde25ac37f86b10002190c155848d1b82127c2578d5103b6197c1bd8a9c8193254449a876106fe02f44a2804f86f21dcc3cb804f031502f636680e3139e26046634025804a358c4ac406b92a209145c1806b12fa233a035c0cd01be0e043b6840312a209145c188c5119e215c116883303121eb45a882d30eba10fc3df404b91f22542012c959126a00642018951048a010c49f8955003a007c2e4862f004a19e4025893b0c2a261c42288430f8222744b5857516fa03845ef89490d9e01ac490858304422dd40f383010e861cc2035c13916ee0d2c49b404b92a219e431780e3048a052c19e883d1086120c243822d10c617e44b585330f1900964a88955003a24d400c8043127e007c15c89430b92038c201824512520f8c010837f089e0e1441e8845129225dc3f787c1004a248466d85830b1e08846ce839500d60ee2012c69d06f20db4439805f15a207b449d86fb04de00b46cd401981ee24d40258951004a0a74021893f12aa25143cb892b0bca37044a187a7003624842648045025e0e9409a80190e820e042eb893b119e111441282eb069a240200cc4050d9a006402282450bd6263c240847b107a210c3de896b007e0adc48085d717be22fc1a7873f0baa321469385ad020e032405e4135880a1b346bd894b119e0e04412893b120211141a682ea825f2484022829d126a132420286cd048a02ac49b8b310ee217ac41e8843090225dc3de803f1202051c5e3405b80b6279a07bc935009610143b089510d9a009414e8043127e255407b89370f2e24ac09a812f09922e84207893b026e250c3d3847d18fe231446788c9108e242c68e85510ef20344072853f0b7e2f54431413792562e8421889bd087a14840fd81a302ae18ac092860e825f010c49f895501ee24dc3cb892b080a1d844a886cd048a04bc41e88451086258444e883112d6242c3bc85bb026e24ec222840f05d607641a68312826f2284021893f12aa14ec4a880ab0702065415184b1086210f44908c791292049c6e289d10a5e17dc2438508826b010c49f8955126a009402580f7126e1e5c49584050ec225443668773053a35ec3e188cf0b76211c09784c9174210c4207894312760e0409b412f8dca089c49d40f792aa14ec20289510d9a010c49f83c70ee20dfc3cb82a9054620f44a5892b0b7610c421e88a107be3712025c9591ac625644aa801d01ee24dc021893f12b22b3c012829d126a25444aa801f163a19e449084c90b062e442418487025e11141f2804b032d04be4a8862f126a24ec0188a5d0702252c41e86bf045a14e443140f799ce25144ac8025126a0f1c1d28043127e2b3c14e8951048a255400f835b04f2080c0a480f3085a03dc63582c1060615ea079c47107ca012e0b78a38804b254449a8245008624fc4aa892907c600841bc837f056625641b8892b009625142f28dc1128600945268135107a24ec4bb82eb081e208421689e51242149c58a812f0c5900962f28dc108c6166407982bf0aae00940ae4135887610141bf8951048a293415481bf08c2348441e85ad05a625dc42b88fb143e205405c81b71799012e021893f06e224ac4aa893505662564202876112a21b341f1837f12520de4010839108c611d4239840f085a24ec1448b29128604dc02588c5119e232442b8847121628ac1318cc70aa21de416c80d101ca16fc4b2404b92a2010c49f892b1652250c23e837908ea103c49d8473085a10143b086cd06fe091405586490c6218cc02580d101ca1eb43fb8135120a15443bc85bf110d04d642b813507b606ec5a7404b848a11f43668649078a1a4c686804b0a9616ec6db85731292189c0ab8ad30ace04f209bc95108fa24d412280ab0c5e04dc33b8bbd0a7e0cf2144c92b06f211d42318935018e068c0778cc7086221144218943113a25ac2608db70d260a244a489ed0b260b2c63b84e88723010c49f892b06fe0de44a88245149a0aa441e85bb0b7e17344bb839112760bac2078821085a279449085270cfe2c5431689430b2225221c8c951048a0dfc526883d12ee10ec50f84611a420b6405c81b717e50dc62c382b3926a0f8c1bf8043127e2554494837900422544122801d159e007c15987490c5e24842318103128a31e41868583107a21144218977113a25ac2148b9506e2065c4f287a50632121c2454197959e11c41f2819702ee32643c0437190ae25dc49a837f12a20914055893b00621db421d8a1f07b6124c147826317860ff21b0c3f3047e02ac1e388b914be005413885eb0c8a16f424186310e690d6e49b832d12410d4e2e4834b81c619e455184b3107a21144218977113a1ef44b580e101310d1e069836b05650d0e5c48886867f10b4587431396560f9a173c387087201ca0f3c5c901ae208c1e04071926a) (q (ReplayFast.packedGroup 6 0x1b1c4e088cf104a0d5c31788c511a20244389812b119223b43808715096a240450c8937053a19d44a48b4104de24d452d84c880932564506800d12a2251436380251286270446288d116820f8c13d80211252010c49f88cf108e26b442b87550c5e1c0449a824506fe0c341b6893b00621db4074843b10c60f6c14780e301ca1e4c29881bb0f550096006879512b21d2c6738025126a100c006804f06ae254411d89590962010c49f86c7128a038c051882f060e0b44011806b009224dc05684b1004a038c0248951001a1b1c11d840306ae028c417830b00da0c1c5a8843510b61db41c0814b05a60b6416b875d107a2114421884719ea10fc44e87bd190a26c43db8c550a6217042d88807115a0f4c2ff85888093254400686c70476100c1ab80a3105e0c2c036830716a210d442d8683078e28441bf8b090b7a17ac41e884304ea09c44bb87bd12d62afc5ef807105c220a441588270f961eb404284e1176e0124089816903ba07040e1406b801a0d5c4a8823b0d8e24d4201894501c6028c417830705a2010c49f825300d602b649d841111c5028e4b086de809f339c4ac874b009d025e4a8862f0e020e1c3b6875910ae23444d680a307b62a443c9853102c6128c6438602809f251401083e3125225640128043127e00344a88935048a100c1bf80e3073e20f4421897712d632e434a8023009e118c10889bd00be0db459489ef017e24ec080810519663142027c043127e24a434a802508060f8c25880971242013c4a4859100a624ec2088183140a27941784097808624fc108836d13de23fc49d40539a9e287a027c37f12a214bc1ac8d5b13460e4c2bc89fd0c02110404b4025801a1e54012403f8f2a0032012cce700462564012874b001a2544341835704760a743898043127e080436a855b159e24ac3638935009e014c4908c790992030c49b80cb127600c41c08a5d015a21245848843105e019c3de896b060e03640d5803f117e0b4c0608185035e3212065cacf001a1c4c10086d51256111413688e305d634240b7833705f6203438786eb0c1d030e14e84c904760dfc5508b09107a210c23789770f7a10b445e803f007228ca029c00d0e26010c49f827f055e303c28c86db0d661ac46a6814904de19c416e84ca809f00344a8868306ae08ec14e8043127e1b1c3808b8310ee231446788c9126e2344423882511da09fc0c08b410e2a248426482770a262a4c01f80390c5a18a43d485910c1e06bc3e84025808624fc4ac80230402156c5678945125600343898951125228341f18021126a0914012892118f20c34231883d108a210c4bb87ef12d632e434a804f129215e458a811107961582027ca0503422dcc5fe4025927e0abc57989ee80471e6c006c00d12a900662e9847b17361de2006c0191796014c4a1800d004a1d844a886cd00461024179402392a2006402780250ec2003463d8053128604e429d81c5018611f4366817b1256008c0d28937125208ec3d380450c9604c44808909118a233c466803f069e22843e2887f098e2ce428980cb0ab221842d1824e8197129c3ec887118ba1672061c6cd0cee270427a88c5119e05ec01189770f8a209449b80cb1251014e02989450ea2006202ac92b0bca3702029c04f0a4231ec0068139004a1d844a886cd0ee6006402a84090ba2030c3bc843d0b22350448287550f8628e44d6892907c6097402985f70f461bfc10b893a80ab013c2908c7b001a04e4012801912a205ec49583f9126e1d640118929034a0154348843d1292049c08880dd1b5e17dc43088ab11461f1442988c7143e24ec076826b075d03b64958457085a110422181d9044604fa06ec04f004a1dcc0998555083a1ce42f6405592a208ec027852118f60094366877312f62aec37f834d0e5611c40fb80010c86075c06e862c80470de40a9400d98f600644908bcb009e00640768023004a24a4006895104761dcc453805512761d8436685d11a221f0c5578905121e242c42b883311922d445ef864b08ee11f40388943126e26f434884fb13cd03b600c8bcb009e041c4a1801903160fe40128773114e0154108876112a21b3423e85d11a22242c46489c117b203d44a4857701d903d65ee859302ae03d40918008820f10c403d84f081db14bc14b40bd833e1f1a051c76d0dcd01c60518950809f1e5c012ca0d003300943b089510d9a24d400c8403048a010c49f8955009e0a740388797017a24842648553107a210c4b089770f7a20c44b5890b16a21de44e785bb0b86174c4a2892d12861e9c02288bf17be0f1415b890119a2221c1a7881713620a0c0ee8443038204340b087d6817b010c49f8955126a0064012804f0f2e01c43b0877312a2084407b893711860dfc15480bd0b76251449685990f4e03b207bcb1d04b2111421040ed8ec225443668403048a02ac1e387710bd202b441e88430b76170c2e9882f122e25dc4b5862716a22f7c2fb886f176e22e46c287928193166410882bf03f61ce41234071853a25543b089510d9a100c021893f1af61f0c03588cf0b76172c2e8893b108e25140de8771124224dc21882110b32097a027c955004a1d844a886cd0ee6006449a8245008624fc49483e300420dfc05e894500e2013c490831708c620f442288430f2e0aa445087ef106225ac2dd85c30ba624b44a180ed0e7e) (ReplayFast.packedGroup 6 0x19ba001c03f003600fc1088599001a339c3ca89550bc60afc012803f0006339c3ca89550ea2288c49a813912a224dc02a883d108625dc3de896b003212c4064862f0cf209e404c80130c8d00664a88003001a00fc67385990ea224d41088795126e015441e885712ee0dfc4618955057e1d8420380ab14461e9c4a1801900da16ec2ec8aef09d21af4038893b0876118447e8a5f010b087439a4071854e356443a406d92a2015441e89ad10ae25dc1bf8761080e02ac00686270c5a17dc293805f127610ec23088fd14be1e4c10e86ab0e690066365801880bf27941534055880e261201fc05f007e015469a403f807e2554006805f00da1d4449a803f00e224ec6738407000624841e98951047e03541d0884312d61ef442287c1107a2344055859708ae178c29080850b7617640008afb0e5619cc34886ff0c5e195c32c8647093e09dc23b84d500d62292042c521047e02ac2cb829d125a370431786791706191c35c84770e56155c37f814f06a2195a038c5a903f901b602f8ce70006248449b806d12760c8421d83fb0096108c08281110b1a2522036c00d0b5200fc026405f8642003402f81c9000600fc4908943008a0f4c02f892b001a034c2f28951047e02ac3d38ce70ec2115c49b8b3100da24ec1fa88e1087611843ad883d10860cbc4bb88570f7a2f0c1ed854306ba057c047809d035606a403c80c709d614b449c839680db00fc02f800d01a6013202fc951000608fc3d38ce70ec2115c0068407007e24844a183d301aa01141d0883d108a210c42b87c10f7a25ac2a182b704de0ca402f83a519d224ec03585d30b8601b43178cbd04e633bc35e8cf509c22d0c40c406d8b86174c4a8823f0eea191445f863105860a0a035cbe906ba078c0ef405f800625443d38ce7080e00fc4908943008a0f4c06a823f0742210c3de8543056e0ca44b0890b12d621143e0883d10ae25dc055876108ae003449b837f04e2017c49d843b17860d740f18095060a064c39a8775172d017e00685a9009b22bc4aa404987620eac1c58388807f1e5467340038006339a017c07909d1000e3ca8003125100966c08af1009a067a001cc7b001a25541b78049004a1664108800b05de11cc15f802f07c6250c01f804f0276000a01fc951001a0d1c3c482ef12760e1c017893506de0844239842d03160fb400589310b320afc3b0862f0cee12b401f89490942017c462890519de000c2dd87790d7a1b2c035890d076a234c082881102ae0cac10c80b680d70e1c13e827b0e6a30346ba40038b32003431381d708aa0d14001849b0aae02dc1268c9680bf12844a886770c5e0e1c3b0800d10ae23444cc8a2b121a195c29b85350d5609f413d831109fe334406f875e807f00bc2cc8211057e00341b7847305de002c2b488a909d200fc6a3800d03ae186422a834906c500be108802e809f106c035403f8c4e075c15e8454804b2554006836f00920f8c01089210ea224d466d837f004a148402a85970d3a13c412e840701aa0004454892d1b8218140ed8949095e044426d80351581009649a892119b600341b78943004a013c01f89490afe017c4958474807f1a4c006858b007e15a445484e900d71c24436404f8d2600342d48031009e24ec41e8949087625dc2c588b9007e09bc2b486d2804b24d41bf892119b61d64006836f0ec2254429d862f0cee12b4035894900e200941e4840701aa20f4422884312ee215c4cc87c112d633bc036893b0f4a301417281db07ce20b40af818e80db10ec50f88fd00da0f6a038c9510cee18bc1bf8761001a0fb406985a90062035449d883d1086079421d897710ae25ac21188b907b633bc036c10904f6059c6d0406b92a219dc317837f0eb21d84006857f022212846318ccd04f6013c02f81f9085a2c54075884f107a231444889890cae1c0c195405f880e106419f81e8809f00341f680d30b5222ec0f440258b160092024c955003a256201fc5e10a3e3062018c3ed09de034a012cc4d0231007e4948043127e256400f895913960034021893f0ac600944908021128a0dac4a8809b0fca184c3a58011006212b42d2810315ee08ac191850d030e06642744031808624fc00687e50136158c1b5835f0632221428d803116761c2c40d89df12b900c600681870052139c4a940258f2e24a40128043127e256400fc01f139500960118951004a11f433b862f008624fc006836b0962036c49a83e312b200c44aa869f068e038c2e48a790a2a226c01a896b133900c60068043127e158c1b580db126a25442e787e5181613e41a3881b12ba08344fa8028804b010c49f800d0f3625544948959128600842f1869d0ac6007c02f830f08d9008e6b18946801b00fc673800d0f2a2d340128943001a25444a280231692233c423823b00922564021893f129e248401880e3130e0a2c0a588c312922ddc49d4031801a1e6c021893f04222b3c01889371a8a11bc23a8af10166029410d403192a200944a1800d0f36156c021893f159e2d2446788470e260a74351835704761b1c55183c7018e09a406c826f014e1594337402392b2008c5068043127e00841f18929128a00944a1800d12a224d4122842f06fe23144678857108e0c34108836d127600c43b6843b073e0f6c06380e302be2b3c2ad81a880932564024874b004a250c4a88945001a))) (q (q (ReplayFast.packedGroup 6 0x24fc1b581528057005c4908013008624fc006829d079a338401f8936802f004c021893f001a084406d8935002e2564310895d0055005e00680db126a2544021893f0ec2005c1f1892900420dfc02580e30ba2101c017893b0f2a2554083894308fa1ab42b985771292014c31786770c821d7c2988533046a092402a86bd049501566de89ce80a70034021893f042201541b5805308e5015600082cb1151014e34980a904121152017c00d008600bc49f404b801a005c4948043068e24fa00bc00d01b624d4021893f0422004c4a88a2311861f7c49d81c901c60ab42e8814b0bc63604422884315e2113444e896b0a4e099c4de83ad1279004e0068017008624fc009802f84220cd2009c00d008624fc0298055001a010c49f805301a6005c06d893b00d6288c49a83810eda08444a8843b002625641fa88e108c2012c41e884312c20b444bb885712d6242c50f88930f2a25542f1847100ba1de435c849308020c7c2d3802e80bb254449d800d002e036c49a801312b20fd40358a2311c22584485879512aa210c4b58893107a25dc50f88570876014c1c0876d008624fc2dd85bf086201741514013801a010c49f805301a624ec035829d002e08444a8801d0ab6080442086e1033a25242978549002626f415786270b6e181c0d481ab0ff602340778315192e11c2009c6a3037212ac0094053801a005c06d893b00d6288c49a8043127e08444a880e3123220f4422884312ee215c44e896b00a624dc3108959055a17442f18d8104ce112c22689bd050e0b3a029c06b001a005c06d89350702254421d805306c22564042801d12a901ae006801701b624d4021893f04220f8c494895d12b20d1c029c95101c6266c2e8883d08ba215c35e86cb00d900a606982050ff5005e00b89370052010c49f800d01a607f201fc0b11a79005e021893f005224ac0068335002d009606c81a900ee05cc0bb82e90011005e4908043127e00a4495800d127610ec1c3806b004a000445480170a4218a432882f6802f01ac006802511520004029803f0006010c49f8029125607144898513002d01ae69e803e804b24ec0298043127e00344a885e300d61484012872f11b61a444298b1080d7010c49f80291256003406985e308e2014c14e83a5007e071400b85130e561cbc03586a10aaa107439c406b8006244c314806b1b65005e4908943008a254423e87a7053a005c26385cd110221ec3e2821480d7010c49f800d0bc618a44c6860908a901763bb849280a7010c49f8029125600340698053125101560e4893680a70dac23a403f801a010c49f80291256034c4ac855b040211bc4208b650ff611d201cc043127e00e449a87a31a7900e649089290ec22544021893f0f2a0f244aa89611216273c35c84f1038a250c23e88ca80530034021893f005216a4445819b015e0cd2014c951127600fc02985d1005224d407182a512321174490883d108a210c35c86bd0d96253c44e896b08b2250c021893f12a208fc00689551292178c21e85210c5e19e4395824110c61bfc2988342805324ec02983fb0ba200fc3b68951008624fc006829f047200a422d877905e62524482894300aa25dc006829f0006010c49f8b79185634f2014c00d053e035c021893f047224ec02983fb0ba21dcc01f89510d721b0c35e86cb1a6e178c1f080fd126e1d6402e87e90ffe2074014885b109a235452f8a1f11fa0094035801504e2071401c8bbf154900a6006829f07f6010c49f823907c224dc02e889508b225242e880d70ffe2fa446283870876178c3b6867b07b60b440b3831b00521ec4115851f116e099c3958603087a1bfc25d405d870e10ec3ac876d001a25dc42b8a5f11fa09c439a4053927600fc4a88043127e00344908b4d047e24641f98381107a21144218857113a25ac02989590ac6007413285eb0c8a120c318806d00b9014e0068043127e2d344a886b912b2158c00e878104ca16ec070805300bb010c49f800d00ab07f449b40538156215c4bb83f3001a202c2f98a5f0cf609c44b7403f92a200fc2e88053126a038c4bf845d107a1af4365885700da0f8a029c3fb0ba21db44a88043127e003414f892904ae08e41f1836b00361de41798905128625dc42b88fd0cf609bc16887b3035a0c6c02b805d0361006e021893f001a1ae400d403f92a2010c49f800d1242035c5a683f3177220f4422884312ee215c44e896b00a6256400e895500aa16ec5f58071101619ec197821d010a00fc1408249090e0a12042c9510d8a1aec03640718ac620244ae892480db0e041f9876d001a10ec405867b065e021202ac01d12aa0034021893f0ac60fcc5dc884312d6254441e885712ee1e041f186b90876202c33d8d5b007e0cbc10e88fb050220541248487104e192431882de80a70034021893f03fe223c10987fb12b2158c02985e700aa1dec0144055808624fc00685630682066a029c9510006010c49f800d169a256400e89550ac60c941f98bb9108625ac41e8977071e1e0435c83e3074a10ec6ad8055007e1a044a1814d0b22014a02ac3f31772210c4b583810eda254441e885712ee10ec405867b1ab60f6c10e8167007e23ec140881504922ea201fc43b12a2270404b40258a421cac39786ff16021a4200dc25706d608e443c833b08e900662b18c808007000c63d401396e6) (ReplayFast.packedGroup 6 0x30c02e806d0aaa0184274406d98f6030c4aa8071014e02a44948761126e1d6402784ab0cd21bfc38484e90a3e02bc6d785e30bee050c3b8405d818625542908431012a15542744011926e10ec1fa83c706fe1d843ac8013128a248463c8bb916a6356c41e8845021a04244bb88570fde21fc44e8a5f11fa0f6c1378015001e161453683d10022129c3ec8871177e2f32008c585001a1bbc57240038f2a015449489350026251463d89370186255403880a70152223c0088003128601343b88845113a01b4274851f015e28e402e85d101c631f44a485931a8101b603880618e121adc4f6404f911e164c05b404d8bc6095402f400380e2029c05480c30a42028c1058433012a28e44f281d109d2000c11283ea8023255449a893712520f1c1bf8c7b002625140618921009a013c20785c30a6200445ce80770389015649a806d0f2a24dc49d843b07ea24a41e38013128a31ec061895500e2021c150894300aa17440718d8d101623dc422826f020a227463e866f1292164c30281cc80ab030c63d8211126e24ec21d85a7078e004c4a28759083a0b2c4a4852f00c21dc411b883d08c227844bb876b05ae0b6450f8055022e04543fc4061883a01c42f1802701a611c40548060810f24dc21d8929078e31ec00989450186248463c8bb91ab62d4c41e884512920414086810912ee1fbc43f80770c0a15c447e8943038a127c6d1801514da0034262809f15c901b63ca85a7126a24dc49483c70ec2004c4a28c7b01862554038863f009e0a844a1805d0ba2038c6c6884512c222744858c7d139e252435c85930c0a02a4107853d011901762078888809f255449a8c7b018618fc49b8929078e0dfc3b08013128a248463c804d129a16a4207883d108a25842e889770fde22744858011139e01dc36086d1128607144378331173a2efc5db8c40806f25643ca808b126a256463d80c312aa0de404c80af0166013c06b806d00ba118c23a84730102024401b841d095604f422a80870c0e05c403f8627034e03bc0a88a0281af022c061895506f202bc27480a7120d017649a8959018631ec4aa80b3009e10140458013128a24dc036893b087601742dd841d000216cc0718081082e23dc490861d020a15b4008406191e2115202ecc7b00da24ec273893512b2030c4aa80b3009e10140458379015e026414e89c901ae02046c0805d08aa039c03040d7926e10ec4a18013128a030c49081c5122625346ad8b530a2620f44228949020a25dc42b887f0c0a15c433d8263093e0b4c140847f007612fa036c013128a24dc49a895901862554059804f080a022c06b8921129a211444e81c518f2272403685bb000216cc008854f082e11dc293861d005602342b6812d013501b64aa89c90186022c4ac89350166013c06b80990026244c293806c81af0204207818a80db0de44f2808d05d6181c03640b392aa0de4061808b126e004c4a280cb0a42028c08384050002029c4908daf126617dc1ac894880a7009c0294077810a01da036c5b916ca05f42108c04809f0dac056808b002602bc0138067009e01b44e481eb093216a417c408186f202bc0c58d8101220202006c47f001901de03b80050165032e29085e3004e1cba01bc9c908aa075c01b40c9888e0d92061c01b0b0d01761bc808b0122362c02e405380a607ac19140c1810e0bd2011c02312a902de0388c190c4e149c3c140b5881e05fa001c1e1000502ce1488002816326cc00140af8a2e000a056c25b0005029e5ad8002814b0c9c00140a38de6000a04dcc9d000502664d58002812f102c0014095871a000a048c4150005022e3478002810b1a34001407793f6000a038c68b000501b6432800280d70c7400140678c22000a007c00f1acd0176504800280ab003c40740538cba000a025c2510005010e3268002807f1a5c0014039892a000a017c497000500ae3278002804f15f400140238d32000a00fc74f0005006e3a380028033123c00140178d36000a009c74d0005003e31d8002801b00f42614003801e000c0098ce6800700343cc8002801f1d243b98023001b000c29d8013003e0a74021893f001a25444ac800f0272160c00b85c901ae1e6c4aa87e501161d2c3aa8679126a288c670894f06b60cb45c88383090e234c3f583cf020a006449d891907e61c1c42284f70f822fa43324019888a20fa00bc003001e160c09c800d0a76010c49f801312b2007c14e89510f3625543f2808b0e962cec31787550cf22d345118ce10d4a2e4463c894f06b6120c4a1801712761db41c0839d107a210c4cc896b0a6223945c140178ac61f24378826d088a0dcc0b9816f03961f5400487fb00ea081c05a84e8801f004c4ac80030a76007c021893f001a2544490829f126a003c3cd81b512aa24dc3f283530115003e006829f126a02ac001853b0026007c5118921008624fc4ac856312a2080c3cd81c912aa2cc449b88c30bc61f9404584710b7618bc33c842d18d615144258383118e2c642a08d95001d004e3cb8003800625140098043127e003400b801b169a2564264801908cd006e00b8013008624fc006876100560f8c494802106d6118c11c801b106a095c063802f0072174449d83fb0ef224144878857100a19ec16881ad0636019c2878027032601f40ed88ea805f00ac494800d002e004c01084630086)) (q (ReplayFast.packedGroup 6 0xf4c05580270bc6245449d838112fe2ae441e884503ba078c468887f0bba131428984ed0e5607c437f87868023000c490800912860084022893507a6362406184570026251463c81c50022101411b8367149e211442187ef0f7a167401282ba8023255406180270bc6034c01b801108961134578852700ea0d8c18f86b50855003e007801580362562007c7950006030c49a8009128624dc490800f12520064022837f08c6255400a863f03fe30241cd87fb107a0b8c6e34019802631e200ac003124200244a1800f125201142318937126a255431f8c0909d60cd4018893b123620f2007c79500061d8449a893706fe118c49080091286255400783c901aa20f4422896112ee1fbc44e890b002625140e288cb139e0f442c7802d08ee11fc23c806700e61b0422089b0801f0a744aa83790ec224d449b837f08c6248405580091286030c22b800f080a004c4a28c79038a253441e8845108625dc42b889d10620f4401c893b0876287c00a8bc307b6098c084816d00321eac3fe8069013a090c10f830a8073000c4a688450fde20f44bb837f08ae0bac21689e50f4a2d4c45c808f195604342e240378bc60b12019c2110012164c094811f017900be00185e3004e008c035800f001602b40f780af0a4e0b1c03e81c6805b078c5e44017803a008c040400f80d6149c011834703f2034c578800e802b000c49a83e306fe00842318921002a13cc55c883d0212010401d897705ce01cc3d683a704662d5a007c00f002d00a60018203081e032423581210f99005e004895506f202b44aa802300a5003e00183790012034c0138067015a0c8c017831b00ea262c03182c88013006c4ac800f00261e54001858712aa002400b84ae8013161c4de80090862148401f8af502f216cc586400f803e003a00bc03f0a4216446a08a390e5e01ec49980a6801f1e543b080130b0e00244908955126a2514371800f0a42101c1668083108a258444e890b08b2273c4a486b90b22350451c80a2802b248401081b28013007c2c3800912b224d400189bd12560054014879512aa10c40fd8521007e05e457d834d147235040ea84af09b600d400b8003046e24dc461827907fe1dc2014c929020e34f200bc27f0346055a004c01f0b0e256469e8015126a2484004823707a61014055892b002614844a28c79149e20f4422884312ee22743de802900ba24ec1c08767005a16ec0008beb002e028a016c003114218b431485730b2217dc1e88949189628bc297810b133222cc55686530caa2d52014c0030a4224d4490893718d60564216811108e6005e4a489111471002669e8021125224ac009852109e201ec05386290c0a002417f4011888a004200acd3d001f00fc0654009816a026c0018177016a139c00b840f001e00cc0048aeb00ae0b2414d880d1a45003e0bb84e7002e103c11881cb06ee32b440683e88007007c00d8c7b0b0e256449a80150006003c014802d01ee34f2016c93512b2003c00a8587005200dc69e800315e20844038837d0a4e1cbc00080a7005a36bc25585b708a219bc07783b70142069a01bc587126a256400780150052000c69e80371b0100a622b84050006008411b8943053a004c4a283a5124231e42648585008a2e2c527883d108a210c42b87ef113a1ef4418859d02820f4408287610086009401c82b1085a1114014893b0da20e042494043880a293c422889d0ba22a1c22c84f7043e1f9c08e4039800600840128abc80530c1c185832f01262eaa012c34f1b59005663d858712b20054001804f1a7900560018021001e250c4908045002625142c28935053a132463c84570b0e25641d28761002a10b42228af11276023c1c083f517722ae441e884510ae1fbc44e83d907b616740a083d1017200642e88b9d08b20cc468382db175d00663f981f2802b000c010800f128624840228013128a161449a829d099231e42c38959002a101c2e883bb0f2a1fac4aa8a6d028201c401385e301521c9c0ed8105009a1cbc05787091276149c27483c307de0234333852f0c0e15c44a4401592b2161c3ca82c50bc62552008c92b01a600443ea80a509d2155403c81ab00520054012400f98f6003c4ac87970006016c4de821102b6049405f8097010a279c0448019008600e40048293139a03041144019937a0dd448e808c801f25643cb89350006008414e84c9124212c4009894500aa08dc2028a4f108a227400c84591292003c254859113c615bc14a82930012235c01c805118b1006649a84051242004c4a2800300420a742648237149e211444e883d0f2a1e5c49a8c7b125622840098c79124212c4055894500062554290805d127600644a4812717d60f442dd86290bee312c51784a5021e042c43887f502da14bc45984df10dd006629080950ca2166c00c84e880bb111420780f280ab1e5c0428c7b019634f2027c21100e2009c2f180f1163900de1be89e6805b002c0948593009e02243e34015864600b40b980fe8023111420780fa8007006c00f8959126a00dc02a800312761e544948011126e10ec1fa83c706fe1d84009894518f6030c4aa807100ba17440718d8d1016117441e884312c209d4138801510ae1ef433d83db0d5205940b3806101961cd45a2894308f201bc01e823d0f75018611b83a90da20bf42d7863880bb2554053807118f6) (ReplayFast.packedGroup 5 0x31ec00f80110006003c000800b0186084449a800912aa007458e800d002610842228d81019e26541b4837d053204945c38007000a166408080648027000c0058033003a084401385e31b02112c2268af10a4e03041b185990e2213942738b0d1b85003600180091286002c4aa80331292128400e89590ec22c741f680211b120e9409c80ab002607242078945046e24ec2bb8381002a2b5441e884510ae2284468822d10fe30742fa800d008e0f6c2168791189e033a00ac003070215dc29781c9046e12843b08b1d07da0e9410881390156031c07280d1002a207444a8905002e10b42258af108ca023c293801916960ce439488ab114618dc42f87a90f6a0f6c3e8816b155a087c2e6847918dd006600185770a5e1d842fb86010bfe1e2c31481f70b761c442a387790d4a11e45fa89b10c7221741a782770fb9005e1088d81019e26541a6826f024a114c15a4015800615dc25080ab114208b460e85f50c021f82000c0010023006c69840018006030c49a800f000224dc1bf8211027202ac004894308ae255400e89590ec2101c0088017125236d446182790e661dc411b8c0906aa0d3c41e884512c2196c01a803d12ee1f044858949009231ac2c98105088605543df81f50f6e031c3f18305023602e405d81911332170c31a888c8023000c0008955003a2564203893706fe08440048943005e009c2f189291b6a230c008893b054e017c2d4842d088e11242938c6b06c6212c388895f05da0e64115831a8023000c203876106fe2c4421d884b12be21645458b17166e19ec1ed80df019a22d4117831102c6059c25d8c150942180a000c01b12b21e540018013042200244aa8011002a24a401180f906f2360404880af061e126402c807f000203bc0d181510096189c16381d704c1000600183791b020c3c02c80af0052084400c809b004a069c000841d018a02c4274870b0c3a11540e98156804b073c0ba808d014e0d244dd401980560b1c00080a7068a069c0b88454802b000c00d8959126e00246c487330ee20d3441e897718d610b417588c3162224ea008c00312aa006c4ac893706fe084401780270bc6034c01b89290c7e10b44618c6b1096257c42c839904560c8c18d807505a2017c3d7400f802a1e5400189210012250c0078021008a24d41e98d89074a030c4aa801101aa101c0098945038a0eec3f5859d0282006411b80830086211444e83d08033000c02283d301aa0eec3f5814503b600b40a0859d11a6101c2e884f7074a02ac48a80191276341c1f7870504ee2e0200cc0030afe128420380d5008a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h60 h63 h64 h92 h122 h124
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3454,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z795,Z1513,(R u63 Z2401 63)⟩,⟨⟨(R Z298 u69 69),Z3660,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z940 u3 3),Z1728,Z2659⟩,⟨⟨Z491,Z3866,Z491,Z491⟩,Z1086,(R u101 Z1934 101),(R u63 Z2811 63)⟩,⟨(R Z647 u69 69),(R u57 Z1242 57),Z2234,(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3512,(R u65 Z63 65),(R u65 Z63 65)⟩,Z833,Z1540,Z2479⟩,⟨⟨(R u71 Z361 71),Z3716,(R u71 Z361 71),(R u71 Z361 71)⟩,Z974,Z1773,(R Z2697 u124 124)⟩,⟨⟨Z522,(R (R Z3957 u60 60) u124 124),Z522,Z522⟩,Z1127,Z2054,Z2898⟩,⟨Z696,(R Z1314 u58 58),(R Z2272 u124 124),(R u64 Z3284 64)⟩⟩,⟨⟨⟨Z159,Z3566,Z159,Z159⟩,Z880,(R u63 Z1571 63),Z2560⟩,⟨⟨(R u65 Z418 65),Z3769,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1000,Z1841,Z2762⟩,⟨⟨Z570,Z4077,Z570,Z570⟩,(R u71 Z1169 71),Z2126,(R u57 Z2927 57)⟩,⟨(R u7 Z725 7),(R (R Z1392 u92 92) u123 123),Z2336,Z3337⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3613,(R Z188 u67 67),(R Z188 u67 67)⟩,Z906,(R u64 Z1626 64),Z2626⟩,⟨⟨Z458,Z3801,Z458,Z458⟩,(R Z1049 u5 5),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2788⟩,⟨Z600,Z1210,Z2194,(R u63 (R u57 Z3106 57) 63)⟩,⟨Z764,(R Z1494 u89 89),Z2366,Z3424⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3463,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z799,Z1520,Z2415⟩,⟨⟨(R u71 Z321 71),Z3666,(R u71 Z321 71),(R u71 Z321 71)⟩,Z947,(R Z1734 u33 33),(R Z2668 u60 60)⟩,⟨⟨Z496,Z3875,Z496,Z496⟩,Z1101,(R u101 Z1938 101),Z2833⟩,⟨Z657,(R u57 Z1250 57),(R Z2248 u60 60),(R u64 (R u63 Z3218 63) 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3521,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z859 u89 89) u113 113),Z1547,(R Z2485 u128 128)⟩,⟨⟨(R u71 Z365 71),Z3722,(R u71 Z365 71),(R u71 Z365 71)⟩,Z980,Z1799,(R u37 Z2710 37)⟩,⟨⟨Z529,(R (R Z3996 u60 60) u124 124),Z529,Z529⟩,(R u7 Z1135 7),(R Z2058 u103 103),Z2908⟩,⟨Z701,Z1361,(R u37 Z2278 37),Z3319⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3572,(R Z163 u3 3),(R Z163 u3 3)⟩,Z884,Z1582,(R Z2566 u58 58)⟩,⟨⟨Z443,Z3778,Z443,Z443⟩,Z1019,Z1849,Z2769⟩,⟨⟨Z577,(R (R Z4144 u60 60) u124 124),Z577,Z577⟩,(R u71 Z1175 71),(R Z2140 u58 58),(R u122 (R u121 Z2978 121) 122)⟩,⟨(R u71 Z739 71),Z1397,Z2342,Z3352⟩⟩,⟨⟨⟨Z259,Z3632,Z259,Z259⟩,Z914,Z1646,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z469,Z3823,Z469,Z469⟩,Z1054,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2793⟩,⟨Z612,Z1217,(R (R Z2217 u105 105) u123 123),(R u63 (R u57 Z3116 57) 63)⟩,⟨Z772,(R (R Z1498 u89 89) u125 125),Z2370,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3483,(R u1 Z38 1),(R u1 Z38 1)⟩,Z803,Z1530,Z2435⟩,⟨⟨(R u7 Z335 7),Z3701,(R u7 Z335 7),(R u7 Z335 7)⟩,Z956,Z1751,Z2679⟩,⟨⟨Z503,Z3880,Z503,Z503⟩,Z1119,Z1957,(R (R Z2858 u103 103) u127 127)⟩,⟨Z675,Z1290,Z2254,(R u63 Z3231 63)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3531,(R u65 Z71 65),(R u65 Z71 65)⟩,Z868,(R u63 Z1560 63),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z369 71),Z3741,(R u71 Z369 71),(R u71 Z369 71)⟩,Z991,Z1818,(R u101 Z2729 101)⟩,⟨⟨Z538,Z4017,Z538,Z538⟩,(R u7 Z1145 7),(R u57 Z2070 57),(R u57 Z2919 57)⟩,⟨(R u7 Z707 7),Z1365,Z2299,Z3324⟩⟩,⟨⟨⟨Z180,Z3578,Z180,Z180⟩,Z894,Z1591,Z2594⟩,⟨⟨Z450,Z3784,Z450,Z450⟩,Z1023,Z1859,Z2773⟩,⟨⟨Z587,(R (R Z4155 u60 60) u124 124),Z587,Z587⟩,Z1184,(R u122 Z2155 122),(R u122 (R u121 Z2982 121) 122)⟩,⟨(R u71 Z746 71),Z1406,Z2348,Z3384⟩⟩,⟨⟨⟨Z267,Z3644,Z267,Z267⟩,Z919,(R Z1656 u128 128),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z478,Z3833,Z478,Z478⟩,Z1064,(R u37 Z1908 37),Z2798⟩,⟨Z629,Z1222,(R (R Z2222 u105 105) u123 123),(R u57 Z3124 57)⟩,⟨Z780,Z1505,Z2378,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3505,(R u1 Z44 1),(R u1 Z44 1)⟩,Z811,Z1536,Z2463⟩,⟨⟨(R u7 Z340 7),Z3710,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z966 u67 67),(R Z1760 u97 97),Z2686⟩,⟨⟨(R Z514 u3 3),Z3884,(R Z514 u3 3),(R Z514 u3 3)⟩,Z1123,Z2048,Z2888⟩,⟨Z687,(R Z1310 u58 58),Z2262,(R u64 (R u63 Z3268 63) 64)⟩⟩,⟨⟨⟨Z155,Z3545,Z155,Z155⟩,Z876,Z1565,(R Z2511 u33 33)⟩,⟨⟨(R u1 Z398 1),Z3756,(R u1 Z398 1),(R u1 Z398 1)⟩,Z995,Z1834,Z2753⟩,⟨⟨Z546,Z4057,Z546,Z546⟩,(R u71 Z1161 71),(R Z2086 u33 33),(R u57 Z2923 57)⟩,⟨(R u7 Z719 7),(R (R Z1388 u89 89) u92 92),(R (R Z2325 u105 105) u125 125),Z3333⟩⟩,⟨⟨⟨Z184,Z3591,Z184,Z184⟩,Z902,(R u64 Z1610 64),Z2616⟩,⟨⟨Z454,Z3791,Z454,Z454⟩,Z1032,Z1868,Z2781⟩,⟨⟨(R Z596 u92 92),(R (R Z4165 u60 60) u124 124),(R Z596 u92 92),(R Z596 u92 92)⟩,Z1199,Z2170,(R u63 (R u57 Z3012 57) 63)⟩,⟨Z754,Z1469,Z2356,Z3390⟩⟩,⟨⟨⟨Z293,Z3652,Z293,Z293⟩,Z926,Z1723,Z2651⟩,⟨⟨Z483,Z3840,Z483,Z483⟩,(R Z1075 u69 69),(R u37 Z1914 37),Z2802⟩,⟨Z637,Z1226,Z2227,(R Z3183 u58 58)⟩,⟨Z788,Z1509,(R u63 Z2385 63),Z3446⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3456,(R u65 Z21 65),(R u65 Z21 65)⟩,Z796,Z1517,(R Z2404 u39 39)⟩,⟨⟨(R u7 Z314 7),Z3661,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z943 u3 3),Z1729,Z2660⟩,⟨⟨Z492,Z3868,Z492,Z492⟩,Z1091,(R u101 Z1935 101),(R u63 Z2817 63)⟩,⟨(R Z649 u69 69),(R u57 Z1244 57),Z2236,(R u64 (R u63 Z3213 63) 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3514,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u65 Z840 65),Z1541,(R Z2482 u128 128)⟩,⟨⟨(R u71 Z362 71),Z3718,(R u71 Z362 71),(R u71 Z362 71)⟩,Z976,(R (R (R Z1787 u3 3) u33 33) u39 39),(R Z2699 u124 124)⟩,⟨⟨Z523,(R (R Z3977 u60 60) u124 124),Z523,Z523⟩,Z1128,Z2055,Z2901⟩,⟨Z697,(R (R Z1335 u89 89) u92 92),(R Z2273 u124 124),(R u64 (R Z3290 u60 60) 64)⟩⟩,⟨⟨⟨Z160,Z3568,Z160,Z160⟩,Z881,(R u63 Z1572 63),(R Z2562 u58 58)⟩,⟨⟨(R u65 Z424 65),Z3771,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1002,Z1842,Z2764⟩,⟨⟨Z571,(R (R Z4111 u60 60) u124 124),Z571,Z571⟩,(R u71 Z1171 71),Z2128,(R u57 Z2928 57)⟩,⟨Z728,(R (R Z1393 u89 89) u123 123),Z2339,Z3338⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3615,(R Z189 u67 67),(R Z189 u67 67)⟩,Z907,Z1627,Z2627⟩,⟨⟨Z459,Z3813,Z459,Z459⟩,Z1050,(R u101 Z1891 101),Z2790⟩,⟨Z602,Z1212,Z2195,(R u57 Z3110 57)⟩,⟨Z769,(R (R Z1495 u89 89) u125 125),Z2367,Z3425⟩⟩⟩,⟨⟨⟨⟨Z35,Z3469,Z35,Z35⟩,Z800,Z1527,(R (R Z2432 u103 103) u127 127)⟩,⟨⟨(R u71 Z330 71),Z3668,(R u71 Z330 71),(R u71 Z330 71)⟩,Z948,(R Z1735 u33 33),Z2674⟩,⟨⟨Z497,Z3876,Z497,Z497⟩,Z1102,(R u101 Z1939 101),Z2836⟩,⟨Z661,(R u57 Z1251 57),Z2250,(R u64 (R u63 Z3219 63) 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3524,(R u65 Z68 65),(R u65 Z68 65)⟩,Z864,Z1551,(R Z2486 u128 128)⟩,⟨⟨(R u71 Z366 71),Z3724,(R u71 Z366 71),(R u71 Z366 71)⟩,Z986,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u37 Z2716 37)⟩,⟨⟨Z531,Z4002,Z531,Z531⟩,(R u7 Z1137 7),(R Z2059 u103 103),(R Z2909 u128 128)⟩,⟨Z702,Z1362,(R u37 Z2281 37),Z3321⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3574,(R Z164 u3 3),(R Z164 u3 3)⟩,Z887,Z1584,(R Z2567 u58 58)⟩,⟨⟨Z444,Z3780,Z444,Z444⟩,(R Z1020 u92 92),Z1850,Z2770⟩,⟨⟨Z579,Z4149,Z579,Z579⟩,Z1177,(R Z2141 u58 58),(R u122 (R u121 Z2979 121) 122)⟩,⟨(R u71 Z740 71),Z1400,Z2345,Z3353⟩⟩,⟨⟨⟨Z261,Z3633,Z261,Z261⟩,Z915,(R Z1653 u92 92),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z470,Z3825,Z470,Z470⟩,Z1056,Z1905,Z2794⟩,⟨Z615,Z1219,(R Z2218 u105 105),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z775,(R (R Z1499 u89 89) u125 125),Z2371,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3488,(R u1 Z39 1),(R u1 Z39 1)⟩,Z804,Z1531,Z2439⟩,⟨⟨(R u7 Z336 7),Z3706,(R u7 Z336 7),(R u7 Z336 7)⟩,Z958,Z1753,Z2680⟩,⟨⟨Z505,Z3881,Z505,Z505⟩,Z1120,Z2011,Z2859⟩,⟨Z678,Z1291,Z2256,(R u63 Z3237 63)⟩⟩,⟨⟨⟨Z87,Z3534,Z87,Z87⟩,Z869,(R u63 Z1562 63),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z370 71),Z3746,(R u71 Z370 71),(R u71 Z370 71)⟩,Z992,Z1822,(R u101 Z2736 101)⟩,⟨⟨(R Z540 u67 67),Z4025,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u7 Z1146 7),(R u57 Z2074 57),(R u57 Z2920 57)⟩,⟨(R u7 Z710 7),Z1366,(R u101 Z2304 101),Z3325⟩⟩,⟨⟨⟨Z181,Z3579,Z181,Z181⟩,Z895,(R Z1604 u127 127),Z2597⟩,⟨⟨Z451,Z3786,Z451,Z451⟩,Z1025,Z1865,Z2776⟩,⟨⟨(R Z593 u92 92),(R (R Z4159 u60 60) u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1193,(R u122 Z2159 122),(R (R u122 Z2998 122) u124 124)⟩,⟨(R u71 Z748 71),Z1408,Z2349,Z3385⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3645,(R Z269 u5 5),(R Z269 u5 5)⟩,Z921,(R (R Z1657 u92 92) u128 128),Z2647⟩,⟨⟨Z479,Z3835,Z479,Z479⟩,(R Z1070 u69 69),(R u37 Z1910 37),Z2799⟩,⟨Z631,Z1223,Z2223,Z3158⟩,⟨Z782,Z1506,Z2380,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3506,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u1 Z814 1),Z1537,Z2465⟩,⟨⟨(R u7 Z341 7),Z3712,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z969 u67 67),(R Z1761 u97 97),Z2689⟩,⟨⟨(R Z515 u3 3),Z3888,(R Z515 u3 3),(R Z515 u3 3)⟩,Z1124,Z2049,Z2889⟩,⟨Z688,(R Z1311 u58 58),Z2264,(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨⟨Z156,Z3550,Z156,Z156⟩,Z877,(R u63 Z1566 63),Z2541⟩,⟨⟨(R u1 Z402 1),Z3757,(R u1 Z402 1),(R u1 Z402 1)⟩,Z996,Z1838,Z2754⟩,⟨⟨Z567,(R (R Z4062 u60 60) u124 124),Z567,Z567⟩,(R u71 Z1163 71),Z2117,(R u57 Z2924 57)⟩,⟨(R u7 Z720 7),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2329,Z3334⟩⟩,⟨⟨⟨Z185,Z3593,Z185,Z185⟩,Z903,(R u64 Z1615 64),Z2618⟩,⟨⟨Z455,Z3792,Z455,Z455⟩,Z1034,Z1869,Z2783⟩,⟨(R Z597 u92 92),Z1205,Z2183,(R u57 Z3013 57)⟩,⟨Z758,Z1470,Z2358,Z3401⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3653,(R Z294 u69 69),(R Z294 u69 69)⟩,Z932,Z1724,Z2653⟩,⟨⟨Z488,Z3841,Z488,Z488⟩,Z1076,(R u37 Z1915 37),Z2804⟩,⟨Z638,Z1227,Z2228,(R u122 Z3201 122)⟩,⟨Z790,Z1510,(R u63 Z2388 63),Z3447⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3458,(R u65 Z22 65),(R u65 Z22 65)⟩,Z797,Z1518,Z2409⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3663,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z944,Z1731,Z2663⟩,⟨⟨Z493,Z3873,Z493,Z493⟩,Z1097,(R u101 Z1936 101),(R u63 Z2824 63)⟩,⟨(R Z651 u69 69),(R u57 Z1245 57),Z2238,(R u64 (R u63 Z3214 63) 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3515,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u65 Z843 65),Z1542,Z2483⟩,⟨⟨(R u71 Z363 71),Z3719,(R u71 Z363 71),(R u71 Z363 71)⟩,Z977,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2700⟩,⟨⟨Z525,Z3982,Z525,Z525⟩,Z1129,Z2056,(R Z2906 u128 128)⟩,⟨Z699,Z1341,(R Z2275 u124 124),Z3317⟩⟩,⟨⟨⟨Z161,Z3569,Z161,Z161⟩,Z882,Z1580,(R Z2563 u58 58)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3775,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R Z1017 u92 92),Z1843,Z2765⟩,⟨⟨Z572,(R (R Z4137 u60 60) u124 124),Z572,Z572⟩,(R u71 Z1172 71),Z2132,(R (R u57 Z2929 57) u58 58)⟩,⟨(R u71 Z733 71),Z1395,Z2340,Z3339⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3616,(R Z190 u67 67),(R Z190 u67 67)⟩,Z909,Z1634,Z2630⟩,⟨⟨Z460,Z3816,Z460,Z460⟩,Z1051,(R u101 Z1892 101),Z2791⟩,⟨Z605,Z1213,Z2201,(R u57 Z3111 57)⟩,⟨Z770,(R (R Z1496 u89 89) u125 125),Z2368,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3472,(R u1 Z36 1),(R u1 Z36 1)⟩,Z801,Z1528,(R (R Z2433 u103 103) u127 127)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3670,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z950,Z1749,Z2676⟩,⟨⟨Z499,Z3877,Z499,Z499⟩,Z1103,(R u101 Z1940 101),Z2839⟩,⟨Z667,(R u57 Z1253 57),Z2251,(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3525,(R u65 Z69 65),(R u65 Z69 65)⟩,Z865,Z1553,(R Z2487 u128 128)⟩,⟨⟨(R u71 Z367 71),Z3732,(R u71 Z367 71),(R u71 Z367 71)⟩,Z988,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u37 Z2719 37)⟩,⟨⟨Z532,Z4013,Z532,Z532⟩,(R u7 Z1139 7),(R Z2060 u103 103),(R Z2910 u128 128)⟩,⟨Z704,Z1363,(R u37 Z2285 37),Z3322⟩⟩,⟨⟨⟨Z178,Z3575,Z178,Z178⟩,Z891,Z1585,(R u122 Z2587 122)⟩,⟨⟨Z446,Z3782,Z446,Z446⟩,(R Z1021 u92 92),Z1851,Z2771⟩,⟨⟨Z581,(R (R Z4150 u60 60) u124 124),Z581,Z581⟩,Z1182,(R Z2142 u58 58),(R u122 (R u121 Z2980 121) 122)⟩,⟨(R u71 Z742 71),Z1402,Z2346,Z3372⟩⟩,⟨⟨⟨Z264,Z3635,Z264,Z264⟩,Z916,(R (R Z1654 u92 92) u128 128),(R Z2643 u113 113)⟩,⟨⟨Z472,Z3828,Z472,Z472⟩,Z1058,(R u37 Z1906 37),Z2795⟩,⟨(R Z621 u5 5),Z1220,(R (R Z2219 u105 105) u123 123),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z776,Z1500,Z2375,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3500,(R u1 Z40 1),(R u1 Z40 1)⟩,Z805,Z1534,(R u64 Z2445 64)⟩,⟨⟨(R u7 Z337 7),Z3707,(R u7 Z337 7),(R u7 Z337 7)⟩,Z961,Z1754,Z2683⟩,⟨⟨Z509,Z3882,Z509,Z509⟩,Z1121,Z2028,Z2882⟩,⟨Z680,Z1302,Z2258,(R u64 (R u63 Z3266 63) 64)⟩⟩,⟨⟨⟨Z141,Z3538,Z141,Z141⟩,Z873,(R u63 Z1563 63),(R u57 Z2499 57)⟩,⟨⟨Z386,Z3753,Z386,Z386⟩,Z993,Z1825,(R u101 Z2742 101)⟩,⟨⟨(R Z541 u67 67),(R (R Z4031 u60 60) u124 124),(R Z541 u67 67),(R Z541 u67 67)⟩,Z1151,(R u57 Z2076 57),(R u57 Z2921 57)⟩,⟨(R u7 Z713 7),Z1367,(R u101 Z2311 101),Z3327⟩⟩,⟨⟨⟨Z182,Z3586,Z182,Z182⟩,Z897,(R Z1605 u127 127),Z2610⟩,⟨⟨Z452,Z3787,Z452,Z452⟩,Z1027,Z1866,Z2777⟩,⟨⟨Z594,(R (R Z4162 u60 60) u124 124),Z594,Z594⟩,Z1194,Z2161,(R u63 (R u57 Z3010 57) 63)⟩,⟨(R u71 Z749 71),Z1411,Z2351,Z3386⟩⟩,⟨⟨⟨Z287,Z3647,Z287,Z287⟩,Z922,(R (R Z1658 u92 92) u128 128),Z2648⟩,⟨⟨Z480,Z3837,Z480,Z480⟩,(R Z1072 u69 69),(R u37 Z1911 37),Z2800⟩,⟨Z632,Z1224,Z2224,(R u64 Z3172 64)⟩,⟨Z783,Z1507,Z2381,Z3443⟩⟩⟩,⟨⟨⟨⟨Z61,Z3508,Z61,Z61⟩,(R u1 Z823 1),Z1538,Z2472⟩,⟨⟨(R u7 Z342 7),Z3713,(R u7 Z342 7),(R u7 Z342 7)⟩,Z970,(R Z1763 u97 97),Z2692⟩,⟨⟨(R Z519 u3 3),Z3890,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1125,Z2050,Z2891⟩,⟨Z693,(R Z1312 u58 58),Z2267,(R u64 (R u63 Z3273 63) 64)⟩⟩,⟨⟨⟨Z157,Z3563,Z157,Z157⟩,Z878,(R u63 Z1568 63),Z2544⟩,⟨⟨Z410,Z3763,Z410,Z410⟩,Z997,Z1839,Z2758⟩,⟨⟨Z568,Z4075,Z568,Z568⟩,(R u71 Z1165 71),Z2119,(R u57 Z2925 57)⟩,⟨(R u7 Z722 7),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2330,Z3335⟩⟩,⟨⟨⟨Z186,Z3594,Z186,Z186⟩,Z904,(R u64 Z1616 64),Z2619⟩,⟨⟨Z456,Z3793,Z456,Z456⟩,Z1038,Z1870,Z2784⟩,⟨(R Z598 u92 92),Z1206,Z2191,(R u57 Z3014 57)⟩,⟨Z759,Z1472,Z2359,Z3403⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3656,(R Z295 u69 69),(R Z295 u69 69)⟩,Z935,Z1726,Z2654⟩,⟨⟨Z489,Z3854,Z489,Z489⟩,Z1080,(R u101 Z1932 101),Z2805⟩,⟨Z641,Z1228,Z2230,(R u122 Z3202 122)⟩,⟨Z791,Z1511,(R u63 Z2392 63),Z3449⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3460,(R u65 Z31 65),(R u65 Z31 65)⟩,Z798,Z1519,Z2412⟩,⟨⟨(R u71 Z320 71),Z3665,(R u71 Z320 71),(R u71 Z320 71)⟩,Z945,Z1732,Z2666⟩,⟨⟨Z494,Z3874,Z494,Z494⟩,Z1098,(R u101 Z1937 101),(R Z2829 u39 39)⟩,⟨Z652,(R u57 Z1248 57),Z2241,(R u64 (R u63 Z3215 63) 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3519,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u65 Z849 65),Z1546,(R Z2484 u128 128)⟩,⟨⟨(R u71 Z364 71),Z3721,(R u71 Z364 71),(R u71 Z364 71)⟩,Z979,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u37 Z2703 37)⟩,⟨⟨Z526,Z3993,Z526,Z526⟩,(R u7 Z1132 7),Z2057,(R Z2907 u128 128)⟩,⟨Z700,Z1358,Z2276,Z3318⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3570,(R Z162 u3 3),(R Z162 u3 3)⟩,Z883,Z1581,(R Z2565 u58 58)⟩,⟨⟨Z440,Z3776,Z440,Z440⟩,(R Z1018 u92 92),Z1844,Z2766⟩,⟨⟨Z574,Z4138,Z574,Z574⟩,(R u71 Z1174 71),(R Z2138 u58 58),(R u122 (R u121 Z2977 121) 122)⟩,⟨(R u71 Z736 71),Z1396,Z2341,Z3351⟩⟩,⟨⟨⟨Z247,Z3620,Z247,Z247⟩,Z912,Z1635,Z2639⟩,⟨⟨Z467,Z3820,Z467,Z467⟩,Z1053,(R u101 Z1901 101),Z2792⟩,⟨Z609,Z1215,Z2214,(R u57 Z3112 57)⟩,⟨Z771,(R Z1497 u125 125),Z2369,Z3430⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3477,(R u1 Z37 1),(R u1 Z37 1)⟩,Z802,Z1529,(R (R Z2434 u103 103) u127 127)⟩,⟨⟨Z334,Z3689,Z334,Z334⟩,Z952,Z1750,Z2677⟩,⟨⟨Z500,Z3879,Z500,Z500⟩,Z1105,(R u101 Z1941 101),(R (R Z2856 u103 103) u127 127)⟩,⟨Z673,Z1288,Z2253,(R u64 (R u63 Z3221 63) 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3530,(R u65 Z70 65),(R u65 Z70 65)⟩,Z866,(R u63 Z1557 63),(R u57 Z2490 57)⟩,⟨⟨(R u71 Z368 71),Z3733,(R u71 Z368 71),(R u71 Z368 71)⟩,Z989,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2722⟩,⟨⟨Z535,(R (R Z4014 u60 60) u124 124),Z535,Z535⟩,(R u7 Z1141 7),(R u57 Z2067 57),(R Z2911 u128 128)⟩,⟨Z705,Z1364,(R u37 Z2291 37),Z3323⟩⟩,⟨⟨⟨Z179,Z3577,Z179,Z179⟩,Z892,Z1590,(R Z2590 u113 113)⟩,⟨⟨Z447,Z3783,Z447,Z447⟩,(R Z1022 u92 92),Z1857,Z2772⟩,⟨⟨Z583,Z4151,Z583,Z583⟩,Z1183,(R Z2143 u58 58),(R u122 (R u121 Z2981 121) 122)⟩,⟨(R u71 Z745 71),Z1405,Z2347,Z3382⟩⟩,⟨⟨⟨Z265,Z3642,Z265,Z265⟩,Z917,(R (R Z1655 u92 92) u128 128),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z477,Z3830,Z477,Z477⟩,Z1060,(R u37 Z1907 37),Z2797⟩,⟨Z628,Z1221,(R (R Z2220 u105 105) u123 123),(R u57 Z3123 57)⟩,⟨Z777,Z1501,Z2377,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3501,(R u1 Z43 1),(R u1 Z43 1)⟩,Z806,Z1535,Z2462⟩,⟨⟨(R u7 Z339 7),Z3708,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z964 u67 67),Z1758,Z2685⟩,⟨⟨Z512,Z3883,Z512,Z512⟩,Z1122,(R Z2035 u39 39),Z2886⟩,⟨Z682,Z1309,Z2260,(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨⟨Z153,Z3540,Z153,Z153⟩,Z875,Z1564,(R u57 Z2503 57)⟩,⟨⟨(R u1 Z389 1),Z3754,(R u1 Z389 1),(R u1 Z389 1)⟩,Z994,Z1832,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z545 u67 67),(R (R Z4047 u60 60) u124 124),(R Z545 u67 67),(R Z545 u67 67)⟩,(R u71 Z1158 71),(R u57 Z2080 57),(R u57 Z2922 57)⟩,⟨(R u7 Z716 7),Z1384,(R u101 Z2317 101),Z3328⟩⟩,⟨⟨⟨Z183,Z3589,Z183,Z183⟩,Z901,Z1606,Z2615⟩,⟨⟨Z453,Z3789,Z453,Z453⟩,Z1028,Z1867,Z2780⟩,⟨⟨(R Z595 u92 92),Z4163,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1195,(R Z2165 u105 105),(R u63 (R u57 Z3011 57) 63)⟩,⟨(R u71 Z751 71),(R Z1417 u60 60),Z2353,Z3388⟩⟩,⟨⟨⟨Z290,Z3651,Z290,Z290⟩,Z924,Z1712,Z2650⟩,⟨⟨Z481,Z3839,Z481,Z481⟩,(R Z1074 u69 69),(R u37 Z1913 37),Z2801⟩,⟨Z635,Z1225,Z2225,Z3178⟩,⟨Z787,Z1508,Z2382,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3509,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u1 Z827 1),Z1539,Z2476⟩,⟨⟨(R u7 Z343 7),Z3715,(R u7 Z343 7),(R u7 Z343 7)⟩,Z973,Z1765,(R Z2694 u124 124)⟩,⟨⟨Z520,Z3944,Z520,Z520⟩,Z1126,Z2051,Z2895⟩,⟨Z695,(R Z1313 u58 58),(R Z2270 u124 124),(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨⟨Z158,Z3564,Z158,Z158⟩,Z879,(R u63 Z1569 63),Z2548⟩,⟨⟨(R u65 Z415 65),Z3767,(R u65 Z415 65),(R u65 Z415 65)⟩,Z999,Z1840,Z2760⟩,⟨⟨Z569,(R (R Z4076 u60 60) u124 124),Z569,Z569⟩,(R u71 Z1167 71),Z2124,(R u57 Z2926 57)⟩,⟨(R u7 Z723 7),(R (R (R Z1391 u89 89) u92 92) u123 123),Z2335,Z3336⟩⟩,⟨⟨⟨Z187,Z3596,Z187,Z187⟩,Z905,(R u64 Z1621 64),Z2620⟩,⟨⟨Z457,Z3794,Z457,Z457⟩,(R Z1046 u5 5),(R u37 Z1876 37),Z2786⟩,⟨Z599,Z1209,Z2193,(R u57 Z3015 57)⟩,⟨Z761,Z1473,Z2365,Z3408⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3658,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z938 u3 3),Z1727,Z2657⟩,⟨⟨Z490,Z3861,Z490,Z490⟩,Z1083,(R u101 Z1933 101),Z2806⟩,⟨Z644,(R u57 Z1239 57),Z2232,(R u122 Z3203 122)⟩,⟨Z794,Z1512,(R u63 Z2394 63),Z3451⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
