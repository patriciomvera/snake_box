import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s1565726 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 3219847) (lf 141839281831940) (lf 141839281831940)) (lf 100617059360931) (lf 179227241136199) (lf 892973)) (node (lf 3288604689) (lf 1433647) (lf 114912724066449) (lf 1908953)) (node (lf 48930482233353) (lf 105015777091735) (lf 14967087323) (lf 3211543)) (node (lf 1318945) (lf 69823216672815) (lf 6913024035) (lf 3260747))) (node (node (node (lf 13221601413) (lf 1245208) (lf 13221601413) (lf 13221601413)) (lf 26940786647049) (lf 99135754527527676485877768) (lf 13503584176538450182190)) (node (lf 3422724115) (lf 16040452263) (lf 6241853509) (lf 208915397312572)) (node (lf 6789122479188201341064) (lf 101717107875993) (lf 123709890977949) (lf 3211559)) (node (lf 106113677910173) (lf 140200551866543) (lf 128108608413863) (lf 3490135))) (node (node (node (lf 92919001325701) (lf 1638472) (lf 92919001325701) (lf 92919001325701)) (lf 8560118009301034123400) (lf 1679437) (lf 62129856913457)) (node (lf 85771907383428) (lf 97318524526761) (lf 119311441649815) (lf 17114579134)) (node (lf 85837127663781805736280084) (lf 103366643761306) (lf 140202833862871) (lf 3309873)) (node (lf 2885984291) (lf 35738222010401) (lf 7047028777) (lf 3375461))) (node (node (node (lf 112710479126669) (lf 139652339056726) (lf 112710479126669) (lf 112710479126669)) (lf 90673421238059478307602444) (lf 14832738445) (lf 974947)) (node (lf 100615985488019) (lf 8855301943827497287824) (lf 5973286937) (lf 3547567)) (node (lf 4228128799) (lf 103916332482716) (lf 123710025212113) (lf 3473729)) (node (lf 94569074278532) (lf 869299194036617376) (lf 7181459499) (lf 3342703)))) (node (node (node (node (lf 10872832132) (lf 3441021) (lf 10872832132) (lf 10872832132)) (lf 819750800968704162) (lf 15436792007) (lf 131957302051020)) (node (lf 9731940489) (lf 4228243499) (lf 132506252353737) (lf 1040507)) (node (lf 84628054252196339615170568) (lf 104465954168982) (lf 1810525) (lf 3408153)) (node (lf 53330676293663) (lf 106115691405495) (lf 1603340847951921220) (lf 3211601))) (node (node (node (lf 7231862348606289805445) (lf 1277980) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 89464347790445215167578120) (lf 119311039013001) (lf 132507192058031)) (node (lf 10403111059) (lf 35737416622125) (lf 1531272257321074708) (lf 69827243663455)) (node (lf 7969822190145161576584) (lf 12953526441) (lf 1826911) (lf 3375401)) (node (lf 123708011454623) (lf 7084410014100092207262) (lf 127558852591782) (lf 3162463))) (node (node (node (lf 110511187435657) (lf 1966192) (lf 110511187435657) (lf 110511187435657)) (lf 58827831877675) (lf 5436448781) (lf 13577312605488510992432)) (node (lf 47830433718291) (lf 132503030849705) (lf 118761685827734) (lf 3195139)) (node (lf 103914386186389) (lf 4362575931) (lf 140202699612319) (lf 3424567)) (node (lf 87650737709102135901454371) (lf 11806208975238779568160) (lf 132506789404841) (lf 3506533))) (node (node (lf 918828892453707908) (lf 103915460059301) (lf 62127843418185) (lf 1007699)) (node (lf 963857191877664914) (lf 3959840803) (lf 123709622509721) (lf 3195149)) (node (lf 4228112407) (lf 35738356244527) (lf 123709890961617) (lf 3211591)) (node (lf 30239724216359) (lf 598085) (lf 16040943787) (lf 3457393)))) (node (node (node (node (lf 2483134469) (lf 3359103) (lf 2483134469) (lf 2483134469)) (lf 1384489) (lf 48933703852101) (lf 69826572574827)) (node (lf 14026940553) (lf 7449600047) (lf 1080987069898653896) (lf 8523833451)) (node (lf 84122774184073) (lf 1515577) (lf 6241869853) (lf 3522841)) (node (lf 53330676293661) (lf 106115691372719) (lf 1603340847951675428) (lf 3424597))) (node (node (node (lf 40134925950981) (lf 117659019165736) (lf 40134925950981) (lf 40134925950981)) (lf 92919941079177) (lf 8560262138234951729288) (lf 1144046262788374758)) (node (lf 1946329107) (lf 62125695672361) (lf 52232641372183) (lf 14093884496544902529118)) (node (lf 50031738724379) (lf 94905178124558541550665770) (lf 53332690001951) (lf 3506473)) (node (lf 123705863938193) (lf 1581121) (lf 7584161895) (lf 3342687))) (node (node (node (lf 900803498022609028) (lf 131953610063926) (lf 900803498022609028) (lf 900803498022609028)) (lf 102815948431523) (lf 7315496973) (lf 132507192107217)) (node (lf 47832446984211) (lf 132503030833321) (lf 6510288983) (lf 3285391)) (node (lf 6936696433977169445004) (lf 4362575917) (lf 1144036915530088606) (lf 3359035)) (node (lf 1351717) (lf 106115691421881) (lf 16175145161) (lf 3424615))) (node (node (lf 1433745) (lf 130304007577765) (lf 53331750363153) (lf 679987)) (node (lf 13745439023113) (lf 31339772698647) (lf 15101272265) (lf 3244303)) (node (lf 12819112095) (lf 35738356211743) (lf 1013431976714764448) (lf 3408201)) (node (lf 56628540203047) (lf 112713432342661) (lf 7584194667) (lf 3391859)))) (node (node (node (node (lf 10000343173) (lf 3473791) (lf 10000343173) (lf 10000343173)) (lf 57727112241189) (lf 48933703852041) (lf 69826438324327)) (node (lf 7674638256168252833928) (lf 11745452199) (lf 679955) (lf 8255152189)) (node (lf 119307817394327) (lf 35737953443865) (lf 6510321741) (lf 3522845)) (node (lf 53330676293649) (lf 140200686117023) (lf 108203214782563847118798886) (lf 3359063))) (node (node (node (lf 9740205152083120300036) (lf 1409068) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 6789194545579406164104) (lf 1794253) (lf 1144045712696983726)) (node (lf 10182728842672787832836) (lf 62125695639569) (lf 103367511405016791359471638) (lf 14093884494345342271550)) (node (lf 102814874558611) (lf 855787295844155546) (lf 12913288357932669026334) (lf 3391789)) (node (lf 123708011454617) (lf 35738356228145) (lf 62129454243881) (lf 3473761))) (node (node (node (lf 9887797121270329483268) (lf 131954818023496) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1053944579064422562) (lf 14832738501) (lf 1085498367919390896)) (node (lf 100615582834835) (lf 106114751733905) (lf 53332287348761) (lf 3416479)) (node (lf 8117414157133615890572) (lf 106115557187757) (lf 12986944728738600517664) (lf 3350935)) (node (lf 2751766533) (lf 7121298999747529801888) (lf 1080992019110232232) (lf 3359083))) (node (node (lf 5435957261) (lf 8707655931444491223180) (lf 12396716465226405969936) (lf 8523800631)) (node (lf 18143619751945) (lf 93696104703966975552176150) (lf 1008925627905540248) (lf 3522833)) (node (lf 14966579355) (lf 34638576148511) (lf 843875) (lf 3539273)) (node (lf 127004935774371) (lf 1630279) (lf 7584194605) (lf 3539315))))) (node (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (lf 127005338427555) (lf 127008023060679) (lf 7315497005)) (node (lf 5436088337) (lf 3288719399) (lf 132506252353741) (lf 1908921)) (node (lf 84626873552489231146975240) (lf 101717107859607) (lf 14832853147) (lf 3277079)) (node (lf 35736342749213) (lf 69823216672799) (lf 7315677221) (lf 3293515))) (node (node (node (lf 11074183301) (lf 100065759117336) (lf 11074183301) (lf 11074183301)) (lf 31338833158153) (lf 99135754527527676485861384) (lf 132507192090855)) (node (lf 3422740499) (lf 16040583343) (lf 6241689621) (lf 1711434935858593852)) (node (lf 7969714099905612644488) (lf 12416639145) (lf 123709890863261) (lf 3227943)) (node (lf 123705863954589) (lf 140200551866527) (lf 131407143297191) (lf 3539287))) (node (node (node (lf 110511187370117) (lf 1753174) (lf 110511187370117) (lf 110511187370117)) (lf 8560118009301034107016) (lf 5436448837) (lf 62129856716849)) (node (lf 1237015) (lf 106114751783085) (lf 122609976533143) (lf 140203706269886)) (node (lf 85837127663781805736230924) (lf 104466155389082) (lf 123710025162911) (lf 3277107)) (node (lf 3422871587) (lf 35738221944865) (lf 62129453998121) (lf 3391845))) (node (node (node (lf 112711552868493) (lf 131956831289446) (lf 112711552868493) (lf 112711552868493)) (lf 97318390292645) (lf 8707854109071898083468) (lf 974931)) (node (lf 118209782145171) (lf 3959873587) (lf 53332287234073) (lf 3178761)) (node (lf 6375612447) (lf 105565801250972) (lf 123710025179345) (lf 3506497)) (node (lf 1368103) (lf 869298094524989600) (lf 109412288176133265261609002) (lf 3375473)))) (node (node (node (node (lf 1089541) (lf 3473789) (lf 1089541) (lf 1089541)) (lf 1035923583082487970) (lf 1646665) (lf 130307833036972)) (node (lf 14026940557) (lf 7449468971) (lf 123709085524113) (lf 1007723)) (node (lf 84628054252200188107210760) (lf 101167352037526) (lf 6510321755) (lf 3424537)) (node (lf 35736342732825) (lf 106115691405487) (lf 1603340847951921188) (lf 3342673))) (node (node (node (lf 1122313) (lf 117658213859356) (lf 1122313) (lf 1122313)) (lf 89464347826474012186542088) (lf 8560262142083443769540) (lf 140203907735727)) (node (lf 84672462880915) (lf 35737416622121) (lf 1531274456344330260) (lf 69826975227967)) (node (lf 7969822190145161560200) (lf 12953526425) (lf 53332690034775) (lf 3408169)) (node (lf 88521223381137) (lf 9371810785588751483038) (lf 1071984270166769830) (lf 3211615))) (node (node (node (lf 110512261177481) (lf 2080894) (lf 110512261177481) (lf 110512261177481)) (lf 10994520702001000833058) (lf 6241755205) (lf 13577312605488510795824)) (node (lf 30238650343447) (lf 132504104607919) (lf 999917878962077846) (lf 3227907)) (node (lf 121506572230805) (lf 33539064438813) (lf 140202699579551) (lf 3473719)) (node (lf 11208532131) (lf 11806208975238779502624) (lf 15638257865) (lf 3539301))) (node (node (lf 385041) (lf 95119232770189) (lf 62128917192781) (lf 1007667)) (node (lf 963870386419851410) (lf 3959840787) (lf 14564384969) (lf 3326221)) (node (lf 6375596055) (lf 35738356244511) (lf 123709622460577) (lf 3227975)) (node (lf 56628003282983) (lf 4899512325) (lf 130857723322538) (lf 3482023)))) (node (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (lf 26940786663461) (lf 57729796874309) (lf 69826572574823)) (node (lf 11879587985) (lf 11879702695) (lf 1008921229187940496) (lf 8523833435)) (node (lf 101715094462613) (lf 35737953558569) (lf 6510321741) (lf 3195163)) (node (lf 35736342700049) (lf 106115691372703) (lf 1892455) (lf 3473749))) (node (node (node (lf 22541666230281) (lf 123156577386536) (lf 22541666230281) (lf 22541666230281)) (lf 128104447402149) (lf 8560262142083443769480) (lf 1080995317913796782)) (node (lf 1946361877) (lf 62126769446957) (lf 103367511432038939215151174) (lf 14093884496544902529086)) (node (lf 10404224882845128286226) (lf 94905178124558541550665754) (lf 69825498701855) (lf 3522857)) (node (lf 123708011454621) (lf 35738356260921) (lf 7047274569) (lf 3375457))) (node (node (node (lf 900812294115631236) (lf 139650191573046) (lf 900812294115631236) (lf 900812294115631236)) (lf 129204227498147) (lf 14027432133) (lf 1085498367919587536)) (node (lf 10256632915856673923090) (lf 106114751766673) (lf 5973401673) (lf 3293443)) (node (lf 8117288054694580748428) (lf 4362575901) (lf 1843297) (lf 3391803)) (node (lf 2751766563) (lf 106115691421873) (lf 16175145129) (lf 3457383))) (node (node (lf 1433759) (lf 130304812884133) (lf 62127843385361) (lf 13651140118577370775602)) (node (lf 31337759301653) (lf 93694038668630720082395158) (lf 123709622395033) (lf 3260687)) (node (lf 14966595743) (lf 69823350956087) (lf 1013431976714698912) (lf 3424585)) (node (lf 10846928735012546469922) (lf 13691846853) (lf 893035) (lf 3424627)))) (node (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (lf 31339370061863) (lf 99135754527527676485877828) (lf 69826438324271)) (node (lf 1204243) (lf 12819226795) (lf 6107619411) (lf 7315628093)) (node (lf 101715094462601) (lf 106115288719529) (lf 6510321693) (lf 3178785)) (node (lf 87046200935750735069642768) (lf 105015911309487) (lf 108203214755541699262988326) (lf 3408215))) (node (node (node (lf 84122371432581) (lf 1490998) (lf 84122371432581) (lf 84122371432581)) (lf 8560118009301034123428) (lf 1925325) (lf 1974385)) (node (lf 86321931657363) (lf 62126769446929) (lf 103367511432038939215052822) (lf 140203773386943)) (node (lf 120409073885339) (lf 104466222637226) (lf 12913288357382577635358) (lf 3457325)) (node (lf 123708011454609) (lf 35738356228129) (lf 57731273269289) (lf 3490145))) (node (node (node (lf 9887797121271134789636) (lf 139651399532616) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1417261) (lf 15906480325) (lf 1085498367650955440)) (node (lf 118207768879251) (lf 132504104607913) (lf 48934106505241) (lf 3449251)) (node (lf 1302559) (lf 106115557187741) (lf 12986944728738332016672) (lf 3375425)) (node (lf 10773096719422698307588) (lf 869299194305118384) (lf 7449976939) (lf 3211631))) (node (node (lf 2214731785) (lf 8707709976289488486540) (lf 12396716473473078755344) (lf 7986798679)) (node (lf 31338296188949) (lf 93696104730989123407757334) (lf 6376104027) (lf 3195157)) (node (lf 12819095703) (lf 69823216705591) (lf 876643) (lf 3162443)) (node (lf 100617059377319) (lf 56630687899719) (lf 7584194637) (lf 3252619))))) (node (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (lf 127005875298467) (lf 14362935495) (lf 132507057873069)) (node (lf 5436219409) (lf 4228259887) (lf 123709085556881) (lf 1777849)) (node (lf 84628054144109948558278664) (lf 105015642742935) (lf 14967070875) (lf 3326231)) (node (lf 35736342749209) (lf 96111964126363120197550110) (lf 7315726373) (lf 3342667))) (node (node (node (lf 13221666949) (lf 126454038577176) (lf 13221666949) (lf 13221666949)) (lf 89462576903014139050622984) (lf 119310502125765) (lf 140203907735787)) (node (lf 10134659219) (lf 8781505959783715651750) (lf 1531274456747098180) (lf 208914457788476)) (node (lf 7969822190145161576596) (lf 12416639129) (lf 123160135155916) (lf 3309863)) (node (lf 106113677910169) (lf 140200551833775) (lf 130857454854342) (lf 3359067))) (node (node (node (lf 110512261111941) (lf 1835104) (lf 110512261111941) (lf 110512261111941)) (lf 32438747504683) (lf 6241787981) (lf 62129722499121)) (node (lf 17044108140563) (lf 132503030849709) (lf 122060287959238) (lf 140203706269886)) (node (lf 88521223397525) (lf 1548349) (lf 140202833862815) (lf 3359031)) (node (lf 6644097059) (lf 35737953509409) (lf 16175145191) (lf 3424613))) (node (node (node (lf 95118293049477) (lf 139653412798566) (lf 95118293049477) (lf 95118293049477)) (lf 103915728511147) (lf 1712209) (lf 974899)) (node (lf 118209782210711) (lf 3691405347) (lf 123709622509769) (lf 3227913)) (node (lf 4228112411) (lf 1564735) (lf 123710025179297) (lf 3522881)) (node (lf 30239321546787) (lf 1613893) (lf 16040960235) (lf 3408241)))) (node (node (node (node (lf 872488965) (lf 3506557) (lf 872488965) (lf 872488965)) (lf 1035927981531660455) (lf 44535120453701) (lf 1957999)) (node (lf 10805715081) (lf 4228243495) (lf 132505178546321) (lf 1007707)) (node (lf 84628054252200188107194376) (lf 855785096552431766) (lf 6510321755) (lf 3473689)) (node (lf 53328528777241) (lf 106115691405471) (lf 1603338648525766692) (lf 3375445))) (node (node (node (lf 22541666164741) (lf 1376296) (lf 22541666164741) (lf 22541666164741)) (lf 89464347826477860678582280) (lf 7969930299079227113608) (lf 140203773485287)) (node (lf 1220629) (lf 62126769446959) (lf 1531274456746983444) (lf 69826975096895)) (node (lf 32437673631771) (lf 12416524441) (lf 69825498701915) (lf 3424553)) (node (lf 123705863938201) (lf 9371810785588483047582) (lf 130857387475110) (lf 3277151))) (node (node (node (lf 110512261243017) (lf 117659958689846) (lf 110512261243017) (lf 110512261243017)) (lf 10994736874783114616866) (lf 7315497029) (lf 13577312605488242360368)) (node (lf 47830836387863) (lf 106114751766697) (lf 122060220711062) (lf 3252619)) (node (lf 121506572181645) (lf 4094124077) (lf 1008928926708973726) (lf 3506487)) (node (lf 11476983971) (lf 11806208975238511067168) (lf 15638257833) (lf 3359079))) (node (node (lf 148437157003280) (lf 130303739125925) (lf 53331750395921) (lf 811091)) (node (lf 1253401) (lf 11289668611578869858322) (lf 119311441666201) (lf 3162383)) (node (lf 6375858207) (lf 69823350956091) (lf 1013431976714764496) (lf 3342663)) (node (lf 56628540153895) (lf 630853) (lf 1941613) (lf 3539313)))) (node (node (node (node (lf 2483200005) (lf 3408255) (lf 2483200005) (lf 2483200005)) (lf 31338833174565) (lf 44535120437257) (lf 62129856897071)) (node (lf 14027071633) (lf 12819243183) (lf 712787) (lf 8523833403)) (node (lf 119307280507029) (lf 35737953558553) (lf 794717) (lf 3277083)) (node (lf 53328528744465) (lf 140200686117047) (lf 61029942616103) (lf 3490133))) (node (node (node (lf 40134926082057) (lf 126455112319016) (lf 40134926082057) (lf 40134926082057)) (lf 101716168335497) (lf 8560262142083443753096) (lf 1144046262788374702)) (node (lf 1677893637) (lf 35737416572945) (lf 103366625961301253300994070) (lf 14093884496544902398014)) (node (lf 10404368998033204142098) (lf 94905178124558541550600218) (lf 69825364451415) (lf 3195179)) (node (lf 106113677861009) (lf 35738356260913) (lf 7047274537) (lf 3408225))) (node (node (node (lf 900812294652502148) (lf 117661166649416) (lf 900812294652502148) (lf 900812294652502148)) (lf 129205167038635) (lf 14832771277) (lf 1085498367919587504)) (node (lf 10256777031044749778962) (lf 132504104607917) (lf 5973401625) (lf 3326211)) (node (lf 8117414157133615939732) (lf 4094009373) (lf 53332287299617) (lf 3244349)) (node (lf 3020202019) (lf 106115691389105) (lf 132506789159081) (lf 3506535))) (node (node (lf 11678236816) (lf 130303739076749) (lf 62128917192721) (lf 8523800679)) (node (lf 18143619768329) (lf 93696104730989123407855654) (lf 15101272217) (lf 3293455)) (node (lf 10671579287) (lf 69823350956079) (lf 1013431976446263456) (lf 3457353)) (node (lf 10847144912193109418018) (lf 13423386756) (lf 7315742765) (lf 3473779)))) (node (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (lf 26940786663433) (lf 99135164195684672269221896) (lf 69826438291503)) (node (lf 1543675923) (lf 16040452267) (lf 5839151123) (lf 208915397443676)) (node (lf 88520954912905) (lf 106115288719513) (lf 761933) (lf 3424547)) (node (lf 87046201075363972919820304) (lf 105015911309471) (lf 131407277777095) (lf 3424599))) (node (node (node (lf 92918464454789) (lf 1523770) (lf 92918464454789) (lf 92918464454789)) (lf 8560081976655523119240) (lf 1925339) (lf 62129856946257)) (node (lf 86321931657349) (lf 91880723694654925561987088) (lf 122610110881991) (lf 17114710238)) (node (lf 981871590655615122) (lf 104466222637210) (lf 123710025195735) (lf 3522861)) (node (lf 1335331) (lf 35738356162593) (lf 7584161865) (lf 3514795))) (node (node (node (lf 95117487743109) (lf 126458199326806) (lf 95117487743109) (lf 95117487743109)) (lf 90673421238059478307651620) (lf 13758931085) (lf 1085497268139327664)) (node (lf 100615985504407) (lf 132503030800529) (lf 6510288969) (lf 3482023)) (node (lf 2214846491) (lf 103916399599773) (lf 12986944727638820388896) (lf 3408193)) (node (lf 95119098552483) (lf 869299194305118368) (lf 7449960547) (lf 3285391))) (node (node (lf 3288473609) (lf 8707709974640019669132) (lf 123709085556937) (lf 7986798647)) (node (lf 31337759285257) (lf 93696104730988573316399126) (lf 6376087579) (lf 3277077)) (node (lf 14966579351) (lf 69823216705583) (lf 811043) (lf 3195211)) (node (lf 127005338443943) (lf 179226167279687) (lf 7584194605) (lf 3449251))))) (node (node (node (node (node (lf 1335443) (lf 3416479) (lf 1335443) (lf 1335443)) (lf 127005875364007) (lf 15436677319) (lf 132507057627309)) (node (lf 82209907429036952849055752) (lf 7449485359) (lf 132505178579089) (lf 15571026104)) (node (lf 84628054252200188107210772) (lf 104465954168998) (lf 122060556427418) (lf 3375385)) (node (lf 53328528793625) (lf 96114251522628260181950494) (lf 7315431461) (lf 3178833))) (node (node (node (lf 13221798021) (lf 139648178307096) (lf 13221798021) (lf 13221798021)) (lf 89464347826477860678582308) (lf 119310502125705) (lf 140203907735783)) (node (lf 10403094675) (lf 1450033) (lf 1531274456747098132) (lf 2089087)) (node (lf 7969822186296669536392) (lf 106115288604825) (lf 121510666272924) (lf 3326247)) (node (lf 123705863954585) (lf 140200551833759) (lf 130857454854310) (lf 3391835))) (node (node (node (lf 92919001391241) (lf 1884262) (lf 92919001391241) (lf 92919001391241)) (lf 32438613270563) (lf 7315529805) (lf 13577312605488510992464)) (node (lf 30238247673875) (lf 106114751783081) (lf 122060287959190) (lf 3187075)) (node (lf 121506840682651) (lf 35738222026781) (lf 140202699612375) (lf 3408183)) (node (lf 6644129827) (lf 11806208975238779568176) (lf 132506789404873) (lf 3457381))) (node (node (lf 112711552966797) (lf 130304007577771) (lf 53331750395977) (lf 1007715)) (node (lf 819742003801809042) (lf 3691405331) (lf 15101272279) (lf 3178765)) (node (lf 6375596059) (lf 35738356244535) (lf 123710025113761) (lf 3547567)) (node (lf 56627600613411) (lf 5167980613) (lf 15906726059) (lf 3441009)))) (node (node (node (node (lf 2483101701) (lf 3539325) (lf 2483101701) (lf 2483101701)) (lf 1035927981531652258) (lf 57729796874311) (lf 62129856929895)) (node (lf 11879456905) (lf 7449468967) (lf 132506252353681) (lf 1007675)) (node (lf 88520954929301) (lf 104465886920854) (lf 761947) (lf 3490073)) (node (lf 35736342732817) (lf 140200686117051) (lf 1603340847549022244) (lf 3391829))) (node (node (node (lf 40133852209157) (lf 109962437656616) (lf 40133852209157) (lf 40133852209157)) (lf 89464347826477860678565896) (lf 8560226109437932765320) (lf 140203773452463)) (node (lf 1677893651) (lf 35737416605737) (lf 1761367) (lf 69826438225983)) (node (lf 32437539397651) (lf 864792845495894168) (lf 69825498701911) (lf 3457321)) (node (lf 106113677893777) (lf 9371806279240076607646) (lf 1908841) (lf 3318163))) (node (node (node (lf 756688309946753156) (lf 126456051843126) (lf 756688309946753156) (lf 756688309946753156)) (lf 102816082665643) (lf 5167947789) (lf 13577312604388730732592)) (node (lf 47832447000599) (lf 97318390276241) (lf 1777753) (lf 3260675)) (node (lf 121508719730837) (lf 4094124061) (lf 1144037465621479582) (lf 3522871)) (node (lf 93469629776035) (lf 11806208974138999439392) (lf 128108608430249) (lf 3408231))) (node (node (lf 1302673) (lf 130303739125901) (lf 62128917192777) (lf 811059)) (node (lf 18143619768341) (lf 1499191) (lf 14564384921) (lf 3211535)) (node (lf 10805829783) (lf 35738356211759) (lf 8302034753247350751392) (lf 3375433)) (node (lf 56628540137507) (lf 565253) (lf 7584194667) (lf 3359091)))) (node (node (node (node (lf 4630683653) (lf 3441023) (lf 4630683653) (lf 4630683653)) (lf 22542605918217) (lf 57729259970569) (lf 69826572574767)) (node (lf 14027202705) (lf 16040468655) (lf 745555) (lf 8255283261)) (node (lf 88520954929289) (lf 31339772715033) (lf 6510321693) (lf 3391773)) (node (lf 53330676293657) (lf 140200686117039) (lf 108203214782563847118798918) (lf 3539285))) (node (node (node (lf 9740205143287027277828) (lf 131952670539816) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 101716705222793) (lf 181426532859980) (lf 1144046262788341934)) (node (lf 1946329093) (lf 62126769446953) (lf 103367511432038939215151126) (lf 14093884496544365527102)) (node (lf 102815008792731) (lf 105015911211163) (lf 69825364418591) (lf 3375405)) (node (lf 123705863905425) (lf 35738356260897) (lf 62129454243913) (lf 3440993))) (node (node (node (lf 9887797112474236461060) (lf 126457259802696) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1053937981860438178) (lf 15906513101) (lf 8892402629997261095088)) (node (lf 10256777044239291965458) (lf 132503030833297) (lf 53332287348809) (lf 3350935)) (node (lf 8117414157133615939724) (lf 11658630518499585654812) (lf 12986944728738600517712) (lf 3277119)) (node (lf 3020234789) (lf 106115557171377) (lf 15638012073) (lf 3539303))) (node (node (lf 1187857) (lf 6936768500368374268044) (lf 12396644407632368042000) (lf 8523800663)) (node (lf 31338296188951) (lf 93696104730989123407855638) (lf 14564270233) (lf 3326223)) (node (lf 12819095707) (lf 69823350956063) (lf 1013430876934635680) (lf 3490121)) (node (lf 100616656707747) (lf 13691822212) (lf 925805) (lf 3506547)))) (node (node (node (node (lf 10000375941) (lf 92369177608216) (lf 10000375941) (lf 10000375941)) (lf 57727112241161) (lf 99135754527523827993837576) (lf 13503521126143666995246)) (node (lf 1812111379) (lf 12819226791) (lf 5570600981) (lf 208915397443644)) (node (lf 101715094446217) (lf 12953526455) (lf 761885) (lf 3309861)) (node (lf 88521357631641) (lf 140200551866551) (lf 131407277777063) (lf 3473751))) (node (node (node (lf 110510650499205) (lf 1572928) (lf 110510650499205) (lf 110510650499205)) (lf 8560118005452542083208) (lf 15705260236) (lf 62129856946225)) (node (lf 83572884127876) (lf 91882494582086001678942224) (lf 122610110881943) (lf 17114710206)) (node (lf 1286173) (lf 855787295844155546) (lf 140202833862875) (lf 3178801)) (node (lf 2617548835) (lf 35738222010417) (lf 7584161833) (lf 3539297))) (node (node (node (lf 95118293082253) (lf 131955757547606) (lf 95118293082253) (lf 95118293082253)) (lf 90673421238059478307651596) (lf 15906611405) (lf 1007735)) (node (lf 118209782161559) (lf 132504104607889) (lf 6510288921) (lf 3514795)) (node (lf 2214846487) (lf 106115557073053) (lf 123710025212121) (lf 3440961)) (node (lf 95119098552453) (lf 869299194305052832) (lf 7449960491) (lf 3309935))) (node (node (lf 5435957257) (lf 8707709976289488437388) (lf 132505178579145) (lf 7986667575)) (node (lf 31338296188937) (lf 105015777091751) (lf 104576584825608357357961242) (lf 3326229)) (node (lf 14966841503) (lf 69823216705567) (lf 7181492323) (lf 3244363)) (node (lf 127005875314855) (lf 179227241021511) (lf 893005) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p1565726 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1312502c0c3096d280e1c9839100e928061f2842a93ff0b6447549fd874a0e9c03a49fb81be04a2478c0470131149e21d85268f2b1e5447886a493f31a844fbc669094927d624a84b893e711bc32749f183fa18bc2d349ef818614a426349ed83ba094413b49eb84a2073a4f4c1fd0c52169a4f3c6270b8e169a24dc49b0a5612ca4f2c8090d39278e34486b493c3017c0d5815893bf030c25c46e58ff61b924eec4f70bae013421a479d8c4e169236dc5590db61e72479c31b11e5276e430867f10a5276627384c693af174c34349d58a361a823c2c785086d274e11281e3061d27461978686939f15e42da89671326162a476c30b06120a7c47649cd938224dc35049cb8d1a1a2c43b49c98f6e15724e3c7c70b15271624a84d307d212a447a8588938713dc2eb804d0861270628a84a6910322044d649bf8ba226f62788686937719a425349b98196031c366496b869225aa3c7c78f083e201c3b849b783c60c2a4c8c3e9132126d635189b3926e129a4d8c69f135f231c32749ad819e19fc17b438d871a0ce609b833893570fec2cd49a985a60b0c03a42bd857a1cfe39f806c934f1f1c2c449a58b2e183432c48fd8d3a1f1e47e87c68e1f23c438747118bee1a7a385c7fd0e151b8637087108ddf1bbc03649a387f626862bc85968e5f1d7c3a4896e8dbb1b74397499f80da1e1c3ff86ec933b07fc183472d8ffa1cb24bec0b312f9266e466855c933308bc1e6887d90fa1cb24cbc46f0ab926560f183f90b511dfe3bf8436915b22b43c749938f861caa4c8c5790b11263e06f84c8931b0fa42de85909317137c0cb81069313145c4c149878b1a19b4254498389ba260a4c2c3e911c9260e1f484ac9303037c184497d831a25f24bfc4e112fb00d40864117822e08e24bdc5d50cb91e060fb83068da310dc368878092f3019c13f49778f7a1c3a4bac87d0e15229e0d388a692e7170c237842092e3037c185496f8cfa07b417a496d80e20b4c1d783e091330d7c1ed83e3073222624b5c68f06ce1a7c4b4c88d078d259e2da81ed044d20463358665102125960f685bb04551e664098798814f029c281813c92c706d416c832707c11b1e0418227045e0a3403686ed0d8e1c6c3c3819b006a11da4b0c06d070e257e37987dd0ead25760b9809300e9256e29e84c492b3037403a495786e60f1a4aac87f10050b26164807492a707fc2d4495185be0b2c03a494f891a01d24a6c093052e01d23bdc6c70ef610da4a5c6130a5e1ada4a4c6890d3d251e2f2863505460a7419d48698cf20dcc30985b910d125162ed85dd0b11250e0bc85050a9d1ae624a84b68d6f1ae432f86b692831a54198493f8cca19ac35a493d80be24c249dc2a1052e090249cc6a1111a0f2a49bc8090f231ff43c849358cf20dec17b49338bda09ea498c92700ea24be09b839d0679249e1278926925b125c28784aa9257100c26649298efa10da493c39b06751b6636c878f095124961d083a300e9248e2a086c09243100c423491f84a20d0236bc705086e1b5c3c248f7871623da48ec52f0d69246e160807492330e7c1844917865a175c486447d88fa15da48ac8c31005244e1cb839900e9244612081cb0485236628a855c8f9b23643e6490f83f601d2486c4f70d0d1c5e40387168caf17b432b490b85a2090a484c3a70611241e20184c8920b1a24300869e920722142cd49018d1e1a8247fc6690d411cee130873b0d3d23f63f5880a91f707dc18548f9872a1afa47bc38d00e923d63e387eb0f2523ce0fd8391061923c63de880c91df0a54476c17100e91c6637087188e77202c3f5873a91d70b1c03a48e98fca1f0e40387c291cf090c12081cb03c1114e219843108a60fda36dc6db0f6d239624a84a891c7147c35148e1880616a2389c8010e251ce64038738919323243c7473590021cd246fc48908651f163fe87c4902320441e348dd91861eca46dc87f0e51236640987e291af0dec35a47458e8a204c38348d580da10dc37788010ef9234e0be86c091a30c1c185817b01d1233e44683ce919b1d8c3ddc7bd0f75232e2ac8805900a232640387b4918f222c3f248af91861f8a408c6b3115e20423e8c7fd0fa11d3e370874e918b145c0c885589187204c40848c186320f3245fc7d10ffa205a45ec1750152039a45dc18b079d22e629486b0916f205c3a4c7fd0e9122d625b88b3902e22c63fe879c915f204c3ad48ad900e1c223f7c6730d421fbc40988029157147c35048a983a2090a453c1b700e922561ca8894914b1fbc33946e380da00e437687ff0dc5228e09b833c9143017c13f489f8eda1bde03686d70ded227628d8558913707341074899835e01d244bc1a9037601d244ac32707320b6c03a804710e9224e27788548dbf1b7c3ca488f832e223a448c88d0791223e1e486a1111b1d74445c807100922262478572910f19f42bc81d703da162c2cc88858f82220e40987cc91031d6c43fc8130e8921f63fe875e8d9b000403686c910021bba365c0010d9a1b2a43dc7eb0f8d1d96370876490f3201c3c74877800210dc36587fb0efd149e21e852690eb090412181cb041d21ce24782dd0cb521c63a282f68e7f1bb43ff873e90df06c40d1807490db1aec32c486b8b9207fc120486983da0c4c2cc866f05e9219e33f80cf09b212e230ac1f10c2a166218ac3151041) (q (ReplayFast.packedGroup 6 0x13545084b178632145458b4a8f880616942d48a8f054210f431a4b2589be17dc2df803507d22c82591c515092a19dc29789c1096e03bc2ac4b218a2a11bc34e84230ee6202258fc31f14060f7258ec8411637172c4234b1989be2702447c515111d2c5e3478349032e0adc46786a0962b222c3504b1390121e442564b1190121e442524b0f81e20be2450c2d311412c362bd8a9696170bac24c86f496131a3c1a788aa960f0a1c2304b058af616221bcc2e301960de2581c66d0b352c0631286bc95ff1dfc2be86ca95fb0aac1ba83c695f71cd43774af9840a169a4c3c7c310f20fbc0ec898695ef0dec3594af58e2604d2579c49709492bc630d86b295df0ad4576c193079d061e0c380cb02152bae01a841e95d30e541844ae78a3a17ec34e4acd8afa2b32572c799097124a617a892905ed2b8e0c986d295c300b40ec822e95bf08bc0df822c95bb00cc0fa822c86f30de417b4adb815e21da56cc0af0951267e4cf847695af192430685ea95ab14a4422883b0a822b4e3ac884295a30d9435f4acf87060e043774acd83a6162a565c03303260432564c1bf03e9089e113800f0459142e2858558958f16042cd4ac5888a110c25647d98f0a1b5417487d895871e9c225c4a7089612a2560c4430ab92afe0c2836b07912af624b84fb094d2aee24b850b0a5a13fa55cc52f10852ade0b081630d69067638d819c956b074c2be849f11490df634a837d0c2e1aca559c4a907de1b22558c60d0b4d2abe1b68a86955b1c8c0fa4aab8c2619d43584aa9892e142c25345ef8c2217bc3244aa780e601bc17048af915e1922552c26104ba015c124877b0dcd2a8e18f83e307ba0e4c4d44aa189820c2a547ca8f09912a7e1fc860d0b492a761ba83770da52a66273884492fb02cc28b8a9912f92a6e3e1877095331c2443c8982952f075c2c54a95860e0c2c0bd8a93814a03a252dc319056e065c52d83cc95231e6438348e991d21922547c0e50a9e1312546c4df0166145c2534a8b853e082a544c69512392a1e34a8a7c94b71d8c3dd875f0ee61c2c18c8a5a860716a418184c8950b1ac445984b295070fa42c6491d8cee2472540c4eb14ff172c3434a7d8cea184c3594a7b8da61dac1ff4a798cfa07b42da8a7294ef1dcc3f34a7583da29ce2bc859a94e31dcc40b4a6f8b96169a536c52d0a662352535c033032a0432534c0350b8608ba533c02d0455293e2738a4e94cb12642534a63916e1aca530c5f91319297e15b884894bb11ac46a4a498b82292252dc19709be00d42e1846f12fe108c251855c94b3230c3594a57880610b2494c1e91251287e3a685290f421d624afc9ad0eb20d94498c5290d81091612286cc925307944dc491b87d612b244ac2b10c9d204e39687e6900f227c20048018cf20bd23ffc175015203aa3fec35d00be09da3fdc2ad0be223523fcc48f0cb91fde1ae88a08feb18b42f547f3859e246a3f8c39f068509be137826d00511fae09b839d067d1fa61cf833a8fbb00f404c42c386b20b0c16983388fb315f4452433991ee0ce403a47d38a060d023dec27b0c0a10fa363c1610d8d1ebe1cb88948f530d7449847598cfe257a36ac7590da91c9e3ac87268e0b1d6438246ff8eb21bfa375c7590dd510de3d7843680db1ebc03640018f5e0002367c7dd0d9d1c8e3fd87228ed71fec3b547a7900224a2364c8010d911bee40086fa8dd3200437446ed8ffe1bb23b3c7ff0f51021e3b380868e671d9c399473d8ece1cf237cc7fd0df107263fe81c88ee71ff43b946f5900e1bd2378c8070de11d4e40387528f431ef43d047778f7a1dda3d2c7eb0fd11e0e3f587d28eeb1fac3ba45e39026178a27fc81309fd19ce3fa86728e871fdc339471d8ff219ca37cc7f30ce51bd63f886728bc71f642f144ff8f4a13fa378c7a709fd10de3c1843685db1d0c17641c98e3a0722043c6f9010d01b637a806c8ddb1bb403646d38de201b2000c6d300011b3e36780008dab1b54000440d89ae1032487c321121d25b6037896c93d30b4c50f497d89ba25f249ec35d1279221e2da888692bf13544af46158cfa185249ac2e31269226e2e489e882970a6444d40a78296029a52ac61314a715e42cc4a51872a0f82527c5410ae1293620185a492bf125406784b68de71bcc036438592be0e12364c6c90001292e01e823894930fa420f4a4783da08aa522c11f01311d46409875091df024c4774a4390121a8a520c0e30611229640988a4858b0b5c16280748efb094419d425384a6073a230c4370c3e1df440087da80d3011c478812b08c2007c0344a3f8a52131251ec0e5061128ee18381fb112d28e622f846104f528de4d986a0946b037c2654a3386ba28c612a833a944f01dc46a4a1d86b6289c50e4a2f827a0cf2516c5370a6a2352515c6b30d3a18342f686589453127c2524a27871e0d6c45189508e371c6c036440d8aae1034259471b8dda1ffc38d43af80e201bc1d74871902621c2512c6890d41288e20184ca92bf257c03646f38fba1bca510c05f02a1287e03781bb12da0d641f14a1d871e0f7a50dc5c70c4e196a50cc6250c0a196250bc91300ea0b0c1ef4a1588061312509c6690d39127e336849f0b19284624a84a6921f0c2418380dd121d283e1fc8a00941b07ec1834a0b8cb6197422f85e5087d282601180c0871b0d6c1c64a078a02) (ReplayFast.packedGroup 6 0x25245ac880307722962622c5150d41310e00e83f6987f147c5084a098b9a07fc4a985a706160c1c151817b00ea08fc61f80d901be011c202824109ee23bc504812a847f08ec047823e987f17340ff8953060e169c151830b02f601d4343830b098230fc468823f0482000c00382cf03c1310628d88ca93ab1a244ea4c3f884e101261ecbab0aad2e2e34486770bee16f445786110c2e1a7c5e1880308d211cc4618a2d0d692a161fd867709ae14bc5c586670cda2a1261dc03509c6043261cc29b053e073a61bc9bb0d3930d61ca83da98671a2c2f9869e986312a4336858895ff15ec57f4c2f864e0b641638a0300ea30b606e830c938f271c4824c2b8c5e0e5c35f4c29864203740944c27850a15742ac808502da1b4a0d0c1af034130963118a4c9847188c2d34bd785a225e20d0c1a100e9253e50d8c1f129d25361ca83dd07b62f5c4a64c218a821af260fc6270d7a05fc35f4c1d92de07b433785989837222c43c84a50cd21a8a60cc2a70481305e0cb83ce982b17342eb840698271eb429d4c1183020f824aec2d9058e0ca448983dd12ba1b02607c5b117c9303600d8050981706cc1f14c098f8e252247fc88b10f2145447f8b188ff70aec2fd87fa980f0ca43434c05872e225a366c1950572042c32787a50e1907960f481e50d99300e0be80e6980319f406784db07f6300425c86710cda0be45b2859a980319f43d1879f0e9e1e0c17c866f0b352ffe2e2879c97270c5c5c94bfd832e2fee26f85150ab12fe627889d097ef2d7c3774bf589e212242158433003a013c046808f167215d42808a0a91bb1ad446e855897e717cc0e9887697e31acc45b82fa97df19f406783fb13e922be45786b291b708b446d82fa97db04245f5c0af016a1b2253bc64f14ee108a5f4c6050c0e10fa5f3c37106de0c5c3a78733045608b40ec81d3056a26e43778b5f05f12f9653e8613115d2f8e2c48a9b08352dde32789af13621fb428685190d161d945bb4be18f9e2f7e43c84a497bb0d940c083d896ef0f1c1e78b7706de066446a4bdb856a06641e74bd98f061e4a5aac8830a522d525ebc16f06112ed60d781a114062ed24d7c9af0d492f562e6895297a7199c34e4bd18d8212fc1844bcf815a04aa5e6c37506ee23525e4c5f117912f2e15687fb11aa2f26345869e978f185c30888d4939b125428a89cc9197232c3504bc5879225d40854b298032008c11f45e784ee179c12c489d831a2272593cb2708452c862fb83e90b7a2ca407e8b20971f2e3c3da4bc38bee16f44d84bc18bee11bc4c888d90f761f225dfc7bb081a12925dec69d100a155a4d0c5b10cea184c4d04a558b6229524d1c6770c26268a5ddc94906e622425dcc351078d2ede102830e976b26a41ed455b88de156a5d9c45907ed2ec63218a5d0d221aca5cac74d0e921e8440b8b94916b0c1c1858365018622d435b4baf881213ac2034bad8dda1b9c02b4bab919212925d0c69117412ea624a84b2974f106c2cb8ba591061dba5d1c0c30251092e566824a97431a4c46a4b9f80560a9c11c4a5d88ea29725cec09704852e6e06784d9135a19c425b4b998cda163a5cbc8830b2d2e5625b866912392e4e338866312512e362d9857917192e4629486bc8b8711bc2e1864c915b22b44c54b8f90f2129a460c19711812e363cd879f0f861dd43c1858d083e085c2cd4b8b8b2e1f543e887a1102e12cc58fc669169923ae1948b89163e280c0d088eb07b52e260d782d907c52e1e24a84a709662e1643c879a970723d42524b818316129c456810696ff2c243244a91896e2a440834b7d831a041a5bdc319056e29a25aacb550d792de61a1833b06b604f237cc6f910112dde1b8818907912dd61a4883c96e706ac0604b098f4a1d824d9c0b30a3e26cc5844b71856617f41e5888d0d3d2dbe14f82a10d7d2db633184950932166c364876907f92dae1f485c1130623d42c84a3b853228ea5b4c13906792cbe4d68b2f0eb128ee0e6825685930b74164463d94760f820b2c4e70a8213120a0c3e90af2138433d83fb138a23943c6879311061dd42cb863d083501660a0814302ca016437486ee96cf0ff43b5877e913f16642cb81eb113e0ff25b2c7830e952d8e33586b2961b0c745018959860e0c2410389588beb17d458640cd819a03243664b6183ae0ac42fc89ce96bf0b9417386c896bb137c36d8758919f233c3524b2588de138401a85f7164a0fa433385891536108a5adc3170cfa07b42cc860d15a20bd25acc94916af231c3244b558c1a165a5a9c2d506be0f7a5a8cb430c022d3e43d880b0d3d2d3633b852f0d612d2e34f88c70c8d2d2633b8799118612cc54f86b0968f13742568aa907ce235255ac4dd0a2a1a8440487c50f22200c1f485c113062cf459984a50bfe17cc33886630932127c3c28ab503b21b525a2c31f06112c4e059851f16262c223ecc2e30f32137c24a8759142219fc29588a5094a02bc05a857b07da1f625a1c601152d2d062d485a50542082259fc4a9115a042259ec3e90b822cee2c4866d09492ce62448b3789e215da59ac3190166062c4bf4b33892e143c58886a0966317f415889b0965f1e843a64b2389aa145434e8803101220343cc87910f762c8c4254b2d90520d7c41c4b2b81c6241a472c4d511c92ca626f851516261a72593c7750f2522ee15b88ba9423))) (q (ReplayFast.packedGroup 6 0x2c1642283e909c216f407e80af016a2c143e087c90f321ddc211841f08ca0fec2b9884717aa2b52582c3e90b7a263458281d510ed2cee35188090f221f1459d4c0589c20fa4521825b068a04fc059851f06c2306c256838f0f361e4c360887b15aa2644504884694870d1441c8b2d06b202cc28f883d095a1a3c3c88a428f3b1e743138405097a1af25c8c35b1079234e46980749607174c4ae8c3518e60f8c0b98095011a196c12089110c4e083a2adc95d07b630141f143c588de1f243e287bb0fce193c32383c50c1a2e442ad49f98a2a2c0c4c848d988de137446c49af90f2222c4fc48d98a2a26bc35283c5101a1eec46c4b038f8e1a9249cc83f10520d4c28dc18d0a36157440286a48fe302a43f8442783f60e9418342d9859e00f40ef824281ef2c0c25c40e186220b64643882101c2175c42589bd108a145426f8c0718a61a1c41f84eb05ba065c42184271272211c360867b01ed301e18885d7180e325442147cd8f9a1922603c84910420c4416c84df0a2a321c42580e1095e301c41f81971272326c64e865f193203de29480f6993b17dc34e4c998d1e1b1464c883c9937038416c85151042065c49c880d0f76320264cc307061207fc0fd80a90c66325e2f4834292730d941cf883d16ea1a3c49c4c0789be0c441ca86c1060e14a40ff80f70cf6211a16ccc871042175c1888c651096301c34384cf09d6210c64c804b05b2314c120884903c620ec64b85150bee19fc06789558a521b041b2838f107a0b8c34782fd12aa1a7264cc821190e212c18885d718ca1a1c2758843099e301c64b89131261325e41d867f01ed302626c8c08992b13ac3434c93869a20e2648c5fd1291323e0ff8846990f0c4464388210bae1a1c646c4cf09d63232054c0a902e93236604884299170b645014c8989e22112643c311190b175c4de8844980f175c4228c0718c9320e33a86130bee16c4607864906ca1f8c183888303c6315a463c5f70a2a1924463869c98ff19d41ba861d0d65109e2eb868703fe2f54213824085bb0b7416488d393fa234c1844c6b87ee116c32e4c538bae1a1c2758c7305b605cc4a7804b091a314c204842f0cba009c45a46458322145c3224c0f8d1217dc6074c098cee14bc07b4c0789e2301a4a5c5f716b11e56059851f0f2a129a31fc0b30a3e28da07bc495129603ec07b863f13810eee1dd88ca963f0d44482494b89b214544a54a0580fe1b8a4a5c5590f661ed43cc88790d7203cc50848b588b60fda3ecc4950cf614bc3ec861303c622d2475c5f718da1f243e286df101230da470c5f7181231b23ecc6130cee315c58f87d10186205c1848365129518fe5c286b88853238442343d987b20a940d0416f8bfe1e12070c3110bae0a9c410868709e213ac50280e102de20f463287d917120a9c18883db099e210c422891308521454425863f10911f6609f8843108a0d14347851510762cb430086a3100620243c887d882df3194188835b171223dc1ed40e18bae0c4434384eb09e2133c41080e1054e23ac41e816f108620fc18883b9108a31ac425839f060e0c2436081ff018614a44238bfd0cf631e63d987990d7123ae2eb83110d0e13ac27884cf10420a9c34788eb07720efc1e28843108a1254635851510961a844658809101a14a43c887bb0d8212942ae89fd07ca11940258241085e2ae60ff8bae91d7175c1888687140a13ac2788821054e1a3c09f83111086211441f8c7511d62cb43008b22940b175c188868709e2208463c884506221a1c2758a05092a210a0b7c389060e2d141f083db039605bc074835900060782502c82906221a1c26782a7151a1e343c8879910121edc55c8c7f188a197c347883d1086212c502839f107e3206360852917f931fe1a28353069e20fc63ec83d18f70e241ed4ab99572227263cc83b0bae0c4434384eb09e2133c41082a718ca210c4228829092a033c33f80b3031a2a343c6879710fe1e643708759020a14a4297802b109609040f186c106ca0e3c17e8c7785c620f263ac395060e0f840fd81a098e70e5c638c62b0d7d28161ca86c1168a14a45024c6f93fa0c1a636c5f7171d2ef633c8acf0dde14cc35a4b8f8af216c42c5442987b60f8c1d7817100ea0a7c15182410852196a322cb8f0ab118fe344852f0c8a2d34321863f1779191640a881b11161eec34e86450aad319e2fb868918cd318e33a8a5481c303844104c619692200a070c5d7054e0c4412180450476314c631868709e213ac21480e11092210c422865d0cb617b4150817310961a2459140e181c231940ff8c6098d719dc344852f0a2a247446e881501f621e45084c6398c61a9c18885d70d121a1c27884eb18d3211442185f71645319e34e8c5b8cea316a631c5d7054e0c4412180450476314c63140e198ca07ec070807498cb0c5441f40e183ee0c440704c638622212c5b7807502e620fc18a81f701c30384484417380ea244c1f081730d8131864248c5f8cba196c1508c5d8bca18e262dc6131006220c62b4b1f8a5e184c62b87d50fa21e8440b8b1f096d3166171837b05f9315e2bc85b10b3103860708008862b0c5441d4c558bae01341214c538bae012c1214c3b832e0c6461d417582ea03a2628c53f0d81313e171834912de25543504c4d840a0c2a625c0530251312609280190251311e34486750c26) (q (ReplayFast.packedGroup 6 0x26ae06784d916f9250e3478367189d24ee3e386a2927325d408348bb83da16ec60044c189822102134c75f0799098e18c88ba828f18cc203848b0aea15b40d8852680bb01740018027003609a4131826d067a0264231814702790e261c4830691a7077c52548978a5e14b45b341058186041243aca03147a01d2271c1fb07360c1a10dc4e3043518f659384a48437210464688750c7a20b444b8b1d0622320c28a821b18cd225e31e8875108220b42a9863b0d4e0c44344851518d22a3c4238c670436320a43ac0ed01c22102328c03d048518f6076851b01c2138c420455b87b60f7416381a08a3720ec18b882c89c7138c3448b208983210c238c5b70c262a12178c0b313110b7648a8a8684e716cc539423b88e206642ae41e18b6615e44d540fb88e2108a072c2f10b35014602880e518c903ce2bc85b307d22fbc0ba858c81cb03ec2e983110d0e133c0a080e101fa0b2407280ff03c620844238843109621041f485b30af219d41fd80f30b3503fe185817b060d03ce3e787d510f21e8447280f313e9039620382c901ca28f40bf84cc81f7174c188868700a2038407d8c6501fb2f540ff8aa1080903ee2e983110282038407e846501f503f632e823b0cb503ee2e983110d0e03ec27384cf0282038407e860d0caa17b44218841108e0fa41fd85b30af22f8a07ec8431096210442383e90cee0fec2d98579174d03ee2e983110d0e133c07081e10cba11944108841108a211c1f485150b6603ec2ae87b50f6e21e43b9898301fa108a07dc3e901fe03ec28d41e181c2174c18886870282078427c8407099e01442f6823b0cb60b742328457092601c403780910116090c13982d90046182c21e852509820d144258841108a211c34483e90a2a16cc59d44c182b2208449c884484e70c4448882410486239c139826d09820c24071800889830eac1828341128613320f0c1e10caa196c22b849300e213020f0c23b0cba156c03882a103c1156e31c843b09261306048887484771794328863918be01c40f0c93b181a08ea028c5d306221a1c26782db028203840f0805109ce208442588450d121454420883b07d219e426083450d4226bc40487b5102a1e444c180fb01661574414846506b6196c41e860d15ed130642083e307b60b741b282a30c1a06843598829102a02cc25fc87913110b7632a865b08ae02542494051862203840a081e10ba60b6c34384f9080a01442d2889b0c46225c1f082dd00ea23dc0bf8177107a12fc24185690a0e10fa25fc31107c61a1c267865d0ae617b4284845f0c16096c41083451096210c34a8495136a02cc59642dd80de27a4247865d0c1610e422f85510ae5014616d82dd0476090400d805100e221cc24786390bca197216ec2db18be15ac24783e1053e083c0028051122107862e982db0d0e0784273863d080a280c5ea84bf091e317c18541e18ba60b6c34384f903c20b7426084bf01ca2f541f0830718be07ec04a8074897f0b6c1c88a03060a09042d48091097b197462e865a85bb0c2c55c84cc83c3174c16d8687097e12f44798b4506162f541c98a0318be153c0488487012a10f412183e30c721954139860a82830504424831103c2156c07085d30d0e31944208845099e1e7421388d305ba211c28a83e90b6615e450985ed0caa19743068091048609040e881e30b1a1f043e488830dbe166433184a494270c4407085d30d0e1e744238579108216cc1f4855b108a145426785890f921f1436f8809142612920f0c55b0622038458285d305b631cc34381730f3a13e458184071722197432d81e1072a1b0425f8b4483c33014107823b048209cc00d81e0980b01bc003891101ce023426686bb07c12e4616d8091012a09044888a51041d2c160a088488ab72c140a0882110920c442e982db18e61a1c44b8173099e139c2ad83e110e6123c3fc8843068a0e3c35d86250ae617b424a883d0a12117c34789b50c1602cc1af8828960b050418880e118ca210442485d30d0e1e74273842705ba211c42188d30ff216cc2bc867b07f621cc2f6860d132222142cb4ae5873e1afa56ac4b90f421d0a4aecb8912262572521c3e307b60e5c0d0495d92ba0f6a46cc4950a3e02cc4da456387d211bc28dcb2713050f162b28563013105d63d087c8828303844208821062213841f4851b028225741ed83e3072e0e3c0d0883d162620a20a0c51b07d2208427085bd0bee03841888c65107e23644148175164221140a084e702ca1a1c2e68406828313842de8843080a12545ea88471322050433d83fb0f8203cc57241758b7a17dc18886670d1e162441e83c5073e0cf45b48845124605d418448d986a6290a28dc3e9104213842de85f701c20d1428d8c6511b220a4521c51f0f2a19a459d48d9868a146c41f85f70b7a23644228311084e0fa4270886f14862cec34f85091012293c3e2840513222f544234a43868a146c41f85f70b7a23644228311084e21bc1f484e10cce19a4346868f0b1220f43e4839f06ba1b7c4918839094a12a442184050a121474582451b868a13842fb8a4308de2c8428d868f172220a2521c5f709c20fa452183450b7a0c444228c05105206cc1ad883d0d1e2cec284851d0a1e293c4218405160a23940a089c50f1a211c337866110fe1e642e68bd50b5220ec56a81e3019e0bf4603c3650d81) (ReplayFast.packedGroup 6 0x16fc0ec83ef18e90bce17d866505e50eb6248883a85c3080c4f5827504a20d741d6822f04ee073c14982e0875b0d74248820300e201bc1d6877c88fb09d4128835d04fa072c23e44fb89e2172c21a422f8396080c117449186ba09443f58491058a08140e7820313d62124117882c89230d7448f825104ea1ef4128835d04f608140e781d113d6212431a882c822708145db8113060d080e128827506ba247c16187bd092209ec1018c5f1816251c34185a689230d741288c5f09221a24425449184a20d7413a82c3123e1ef442484fb000a001c128835d04ea0b0c48f87db02b202fc13d849108ae0f7c1f18a4511ed124627d8005000e09441ae82750586247c3ed8159017e27ac3de827b0bda080c21f877d0bca23dc2b1809914de12422b1c0ad005601242d683f9106e20cc41785150ac520de42288370ee2210426e8972906f222c409c5150d391f6e51c852489f70d740d0838b0ef909c619580be845f0d7448f847d04e217b411785cb0b4e179421f84570efa09441ae891f087e28e43068275054613ec4378b3689f716fc41f82b7108a19243f288c70f86199c657422f84ea07440ee835d000a247c128847d04e21ef431a85ed000e13ec19d834106ca0e8449287db045e02fc0ac886f196a20fa117ccbf0b7e07440d58159015a08bc5278841108a14545b5422f83a21ffc20285ad0b521a04341860d025200ac41f82b7045e204c32447db9472149421f85e50d7a16b42a0840489f732fc2df883f14be20ec42588410d1219e41b9898d115e1f043e587c50c2e184446187650e6620244f183cd045e1a74573816309f601ec46a46358bda09441ae87e9071218d42df883f14be21044c687cb0f8a1ccc3f38b7b0c9220843068cb3193118d62e589470b4d11f61ae891f04a209d40ee81d104f60a9c1618ca308fa1fa442485f70b7e212c344863506ca0a5417080970fb6172c2d385a90c1a100c45787f58cee210a3edc5f7000a210447e898d087e1f143f38ad68c6b09443f482a70b2607740e88a31060e18d4188832515f2172c58e8c0514d111f6651847d1091162e128827506ba09ec48f843f0efa1fd441b447d8b7e17dc128827506ba09ec1618cbf054e164c002891f03a220ec66086a70fea0cec21f836511de2494220809708fa19ac32f86670d1a1a2c2c587a70f821f143ed887f0fce0bd432481e90c4111f647e85cb0b4e183446388450a4613c423e48fd8bee0fd44208463131a142447e4cc184a209d41ae827b058607746518aa7106e1df265fc83f062620ea65dc4d519750e2618f8388997b117c0ab4cbb892a033c25c4cb99106230c4d08aab07f228fa65bc9ef0d6918d614b8634996b20844208a5b1089295e2758a5699670c944b84aad955a2a7213ac35d04ea1df24f5c1f913d532c63f989ec995f09ec13b85ed03a2162a656c84b19571a2453e88150f8631b2654c435085a172c2044ca794be20ec41689cf108d32960bb88ef052a01d4047812302560c043ff4ca384a20d7419d834102ee09d448f82c50f7932861b9883a94bf297c4164a69904221244208a691059327e344891c99370f340cb8820993310142d6427584a2247c1ae806700be10fc47b8925068205dc3d483ad18720a8c13a85ea8f7b09ec30387bc992b17dc42f4c8d909229f44234837852a323241ac8350b6a16fc4314835906e16c441a4c8d85860eb2643c5bf0b82216263ac5f70b21080e0e581cd04061ff419c4c6989de13dc202480186f6200248fc35d0276247a4c3c0b5130d29960578a6498bf0e3c19d48e98c2623a262ec65b08ae195239dc60103ae1cea62cc06504fd315635a82910d61314e0ca8033021530d61948c34989f18041f48b3a986f21e44458c36986b0b6c1f14c25849e09da60ec13b06793036379870301ad1c6e28f849509a628da0cdc71b033530164c9898c97eb15e433c81ed0b6a166c3eb87d10e9e205c5f3c93f12dd27ae0ee89ea8e8b042c3a282fa97b307b433e803517ce2f62261c4c30d792fbe19e829b06812f660f6867d006a1d3c399896f05f6259411682e503b20ad415589b89563078c558462384aa181431185ea97af13d45e5c32d13ad2f0609d8506976b0c9c0238120828f01c40a347d989a21f62366c0330d992dc618d8c74950f02cc543456389ba158a5a6c35116e12c962de8b24881b145434486a11006230c5a684d10f32125433b852f096620243c884a5101a1eec206891d05221ae40b485590aae020c369876b07fe110c37687870c2611e25d3c2bb17951b3623a86cc96db19b45b64929862e24a22dbc5b71781292e33d8a4a92870c4c4a145638b7a158a4fcc5b313f12e6e1af8bb4972319fc5cd4b818cfa3072079c4db01e5273626889cc86730d6c19c49a38b62268a5bec4d317dd2d9e3038bd6966717445fa4b278d1a2cca577c31915dd2b2e18c8aca91770c5c45d48d3859e234a4c8c5b313212c8633c8c5894130c8c5044b0581da319255dc32d18a91a4e3498aba91430d7c45045c78b8e3092581c1cd04152ae6019802d17ed2a864d68a8f8e9e1c72543c51f17010a6e14d83ac950b093c19d4a738af212541fd84d307d2166c5ec84a89497134c1fd84950af216cc1f4858d0f821f243cc87770dbe12e420f84a9018600ac05681269427078c13949e997be1dc24dac2550681)))) (q (q (ReplayFast.packedGroup 6 0xfa45c1858c8db70fec0c885170db6335231ac8430c6a210266ec40d0a2a3372671c3e917192a2e1858a8b0611338619d830716070a645814cdf878e0f2415a819a99bb278c1db855881a71c0c0694cdb99ba336a510c139144201d266ec30f039a0cea66dc30f06760a641054c4183220d4c6204cd9856a2a7266bc183031e1b4a66ac52f1751334e0e986ca99a31b4c54e82ab0799333e1a8883894530fa43e188791452260a0c4c1890ab12eae5d58996951314bc54488b30d7133363e3859098f313bc63c4ccb8d121c6a664c40d108531e6425884509ee0c94267883f10862104297840d0a2a2efc64f8365076e0c242ac80c318f12efe24a8815103621e43d08bbe998f02ec6524cc58eca0f1a661c1ab11d91ab60cb865f09be145444786ad1195272633183e5003a1294219879108ca2722468c00711a11fd63fa884a815704e40554cc199821b02091c0bd007606ac091490981ba2422660c54b00e930be0ff8c2f048132f622c8524996b06d40d280749963151c35e4caf865a13bc3434cad86de0ab41e34cab835601d2622c65f1889046e20185cb09de1a1c5a084c9000a046c2294ca78cc619842c488f5095521ae164886a812f194c04b8654994b02f40044ca393fa243a64cc4d109ba21524acc9fd12b1317e024807496af2d5c34f45c3856e170a4edc66307d21374252484d93b619e433b884c98b30104624812711de008c11c4c3983fe32ca60cc5cd06461a1a605c6610b822a0a2d0ccb30b42263a601c5c50d0d219627780df19661a1c2d084c8904f219433a867710b920964138675104917262e486270b552f761cf830e9783119432c4bb788f2155a5cdc62d11f12e5616f848d14152e263138c2096d7139450a48d1840a234259bc807083d273e28a89ce95af27f436086bf0a96241e3158074846b100c48385a9098a05f407382350006114a553c65f0e2125364a688f895472e6c551486590ca19ec4304a9b8566305a54bc6270b4d29a62a686c094b3300c2624a4f82fe05ec2634a45807e0fc424084349473173c201895293db21ec2c449cf8fd62c624b9c5211781251e2e88686926f19842fc85bf152d247e2018b32923b264c2c649038dc21d94185830701860d9408583cd0056306207ec32301fa1a1a431c5d310c523f62978b948c9b19341e648e98e462a7238fc19905760f3a0edc0010e3e076a429c3fb096521462fd86a4909f0adc1e3483783ca0be2222c44511a920d62fe869e8b17078c2c5483383da2952400c3e90bee12943f5c9370d391f6e0e682088c9b2c2432646379536107a31ac3e9092a14bc1fd8b8d096518c61a88b50809f007402745eb81b20c2a2c5c0cf05e5158e1578c168abf07b4179455b83be31622aac2e3100113ee297891d17ba156223ec0c305e50f662bc83fb120626421d6c2b507950ce64ab888d12910b0e17380c705f10a961ad8b8911ee156a117c4f109ce1012101c3511772223448241cf814e27ac41680a70406073c1ae847d0c0e2124117883e84fb32fc416427b82d2041a13ac847109617dc05fc8e9171d029e1ae825104ea073c05387eb023e02fc1b2877c823f0b14303827a817f0d7413a8251014e1fa405f835d03a2212413b82a70ac502fe27d8848814f073c21d835d04a209d405382c318be09ec13b85ed0c0e074431880bf06ca047c3ed8850823f2124423884b0c262e3c33e868914b21f0205fc25106ba09d416182770396073c13d84571472001400383d9054a0ce40d0809902b2047c05f40a7839e0d741288275014e0eb42aa88ef0abe0774658827d026e32f22afc0a7105915564f6882c875b029c1ae825104ea0cfc09b83ac814f029c651884888bf054409b82c4814f094413a858b0c6a211c15b883b014e212c1b98c0e814f0d74002891f04a209d42c588470c6a20ec33e81ed0af2073c0e8827d08ae117c45a85ed042218ec13b8aa7056e32fc41a800706760d041b288ef124a056404780ad017e029c42285150abe210427b842d07f2166c3eb87cf11061d9461b87e3079a1554327458b997e20fc15b8836839f0d7448f825104ea10fc3be8341026e073c13e827b0bd6074415382c3058a0a54419858b0c6e1fa465f8849106f211c41d85f7139d162e0e7825106ba0d0409b84910b1520ce128835d068204dc13a83ad996220b20e7c27504a2073c1d6863586ba074413b82c3107d0eb60e7883f075a17b41ae82510efa0d9462f82030c6920be28a8c668fb7213c65588528c6b18d45c788468c6b1f04461884710961a2453e43ad923e10fc3028848839f247c21f860510920d7413a8251068204dc65881cf10590b8643f82f2839f0d7413a8251068204dc658877d06ca0adc17083ad039e30e410687e90ac7211c607884a89f732b442343ad86ba09d4128891f087e0d0409b8cb10c0a0b841d885ed0efa0d940e88847195a1fa465f8ca685c3247c21f860506ba08be3be836505c209441ae833b124a09d448f83ad045e09dc0e783410746078c04b808f0126001445a85930c6a157c4208b1d14ae13ec217854d0b461af22afc5f7056e16fc2af884509ba11bc32787e510f21f0c59e455f8626029c0ac845f087e179435e855f0a82210c652867f104200d406788da814f001400380a70ac518d600280070a1214540ac88450ac702fc27a857685f7) (q (ReplayFast.packedGroup 6 0x2c5404f428b8b9a174c646409f898e131442080c3080e0fa42d384a503c619c417e4027804e20fa04ec6fb1011009e01384dd0236024e48b8840804f024c08d8be717620dcc10886890a2a02740c883531882275429685331006203c404880d11861d943dd86b3079615741538085050e119432188490ba6009c12d8740804f0cb404f804d157610d401388e6813f14543c88689107221045de898907d2180405880b70df60754364409d82361454344809317ce2ec41b9832d013a210c29784951216327c46e8815030221e442089c1009a2f3a04ec11b122e024c08d8be710521bf425785150d122ec41b980ed0b6e210441e8b7507d20b8c512809d135e2c9c401880907761ed440a87510f2214cc359894106660a2c2ef884104762d1c5de809f15e916de1968aaf039e21040048041017a077c28184c103020bd442485b7108d1bf608d8917107214540768ccf144a202428a879110820fa44c18601094a1bec24c801503aa1bf204ec515144a20343dd818910121e441b986891006230c359880f0eca21fc4ab80d5050e0274377867116be270400b84a48df71f143c88b990949193630682a70cb5129e0e7800885eb1734343409d85ea027417b41898a6606220ccc3cd0aba0a1c3a040d583320f34042855c813b027425386690c9a1acc381828f0de5027604e80d50e021c0c37d86f301720a3c00b89f685830b0461244cb86260dcc265411b82362112265c4cb10d10a6e1a0817b05351f4e28e8b0684d705440aa806704d61f4c29249e98e661b6a09ec33b027a0d024cbc695196e24d245fc87f11860bdc4f789e28237046c41f489f8b7a0fa44f4841a8e0b2f1c5d086b28237046c41646a983020f2a326c4950932035208dc11b19662ec20bbc4dd132d04f60bb813c8c33184c15b852f0a660f34326875b08de11d423588831186227c333861889971aa445f866b12dd046e5d8811b0a5e210c60c84cb0a5203b44238705142a2102382c5150d120c4c1b984dd14e21d1c3da823b0e0a1a7440487910f8a2cf2382c52f0a6614b42f985ff14da1e140f4870505ea0bcc17380d4899714cc294831306e603b43448515141e102c2da84cb0e8e1d2c44587830d3a29d42f985ff112d283e2c98529080e131245fc6130b7229f435488bf1701046e5d883731832327408d8cc30a2a278c40a881b10f21e843dd88471092210c2e284d1092a2ee42ab84a519aa11945074cc386260dcc2c9885508121e343d988491086145426884951772155c25285d108ca280208dcbb106e6306404980ed198614544f18815108e29c408d884094e313742e08a7099870c4c1b989e317ea20741fc874f0abe030c2644bb989a22ee264ec3730d1214544f1881517ef222c64e46a98e92205c3a5878303da16e43548a7c962b1374420486986e6184c35b881d10321d3c3c18868878304e44da843e87771a241e083b307750f0634489e311ba20541e08b149763024c41d4a5383da294a5b1c1ed0aa9288e5b182f48e8302140368bb10e820afa30ec3730b6a15e44b78b810c3a259c46482b517ed132e2bc85b503da12bc4b7855f05ce030c06a84cb0e020fe45af859b110a2322229c453004e10c2464c1d9119116b6461887f0806288c06182f305ee078c33586b30c1a16b2557c0bb155d32f60f681e099670dcc1898ca58322145c448c353112228924fbc9f70d65306660c884498f31a6c2524c19812620fc5f3c4f709de133c41d884317730dcc4858840955f036c0554a898d122b9c5e34a7187d221e45148983094a074c0ec84990dfb1b3c37e80b893db0abc5dc49dd87da28b236dc88310fe0dcc0f6896f10aa157c5c082e505ce05ac30e80d50e021c0c36d86c8921714bc28a8bbf193d23b63c9866713d916ae30681e30b5523261f7858c8a0701940ac81510052140c65e485590fe230c5f346db8de60ad41134635840e18a45374093909620fc63c86351832024c42244c18ba6242a049c63518f2211c049802b008e01342038841131e137442a86da812718d463c8093122e210c2688321108e210426086db1496174c65281d101ba33922a7c02508a5024e19080df131e04a460a840711da131c0378093012a153c12189dd0872009c1fb485598f218d446483211966030c06e807509c620f41b689d70d0e16bc544885d10aa217c1f4846f155e29c42114cb3864223ec66388ed02492dce2e98b72994b0c8409388fb198d3266661812891930c8467780bb11912dce164824094ff17545b948c98642037c67788fb1949130626088468c6b211431a883e90cb00ec004463590ca31e4192863514fe3264420884307d214542978495177e12944648cdc90cb0c944328635905a31e419286350d0d2dce24684328c6b31e45b983250c6a174442388490fb2210a31acc7916e6326431a884696e70c9406f8cef131e101c6598309098e0a7c0bf8c5f041601d40948007000a2dca679c0770f51336657e8cd7079233641e74cf18af216d45a14cef81be049c092808d11d933b6232855c8a1714b42854ba583c22e9420f4ceb893a027425c4ce983ba1fcc11c46d987d21b62339c7830ce533762978cdc8db7210c42088290a5e1b6a260c4c11091339e1a3882899cb0b241214cab808e06ac090419f833e32aa30cc6b318fe186453646a98cce1aa42cc4b838af2) (ReplayFast.packedGroup 6 0x1db43818725153a035c629823b08da161438383fd15fe07d410c8b96813f0ec435380271042137c0cb85150d1204cc04f888f11ba333c299852d031220b423a88490ba60b4430e8ced0449062635383b10a2a1a240138821032e137c04f88dd0a5e210c29985290266223c5ba834501e211ac20a883b031213ac26388bd05360cf20c4c51507621a9c013882109be065c09981990aba1a2446e852d01e2210401a823b08ce062464d82ab04261d140ec81d313711056344888f199e2dd4652882909be065c28a81d10f521c0403b85ed03b2074c20a40d583a6076426f81970a2a042c221870b015e1d7c3db86cb01aa334204fc3b10d4e009c09988210a2a03c40e8836506da0dcc41e883b060e0c240f18587105a138c3c081ff108e319c42485d30b6e210c054809f081916de51e80e3059201d432880088b0f0dcc41d83650612030c18381e306ee0dd43448221076a161626f851503a6110c5f586ef18a600cc384870d11161b7434e85850459110e26f8515088504ce099882088eb1454344847515ce201428944158d3a203c40487650f221054668422189be065c28a840d144a203c40487650dc21e445778c1714ca0884606810a8887262c3848879186e161c256441594ca1b2a078c6a7076203c2143c283050e2fc2112c6890cb6197430685ed122a1aca10dc8b3127d06660cb84df0f661efc43f88c30eca1b84460802d0331062626f875b0ebe0624385802c83330ad4155890a805b02d40164189918621fc494890b0cd60b9c17286b30d96186a078c027104203c4099c21b06322124028882c81e3145434480271042065c0c4836506e60db41bb8375107620f4078832306120c1c27180c303c607fc4238c671092110c3df87b50dc2222c4c586a10166333c4148cf30d2503c6410882d03320db41b9883b06ea0ddc1b285150d12065c26f87b30f7e1ed43cc86e10e6621e44458a650d421a741a983b501e2210c112841518a62b9c2f886f30d221c5409940f189be03c20ccc1991092297c46344438c76065c26f8bfd0a5e210c51e807500ee26220ccc82d0c760dd41bb8515032e137c0cc8a25101e1d945ed898883330dcc41d836d107a0dd41bb819709be0662078c52f092a284425b80f10186274a20ac83b032e137c257822518a61a4a112c0c301ae0c3c38181e30de600cc11241998c76333c1a9882919e626220c4c5150d12009c410819709be23740cc852d0a6620e420a82110c3a1574232844308ea21242e982d10cba16dc2f689150311187634487b30f7e1ed4461876511161acc64d869d0c1a0a9c2f687fb1092174c32a44479042137c28a8197088e21242898474888f0c8c41d86891042137c28a8197112220a444783450332174c3428446882b1a24410888f16ea1454416846b0cae187420a883a8c3b187432bc8210a2a11ac31d8689111e0d2426f819711ba14cc44887b30f7e230c3b286b319360a1c15a86928c3b208428a846b0d12137c0cb88dd033220e44488829111e0d14299855d08ca27042db892f0589111e41c82d1042218ec0e786891042065c46e852f108614cc30e87b30f7e1ed446187650dc2222c3598c9b0d3a0a1c2f682bf00fa043408580ad018602ac223461d85a2084431d868911ba14cc29685290aba119432b8c9b01aa062415f881d05061d3c17980c3098d111e2ad8008882b18ec344882109be14540cb88dd0a6614b42ae899b0eb61d743af887f1106230c3e1888b0e5a1acc34e85db088e10dc3ef861d160e187c03588690829266e41084df032e145431d868911ba14cc4cd46578d121d6c3ae88c311161acc34e860d0cad270641081970a2a18ec26f899b9936035415589888b6f1a243ad875d1186222c51544758d12237429684750bee16dc48ac9150d391a4e28a868909be1bbc38989890f661ed443c888b14ca1a7409985ff0be61a4c46a49898dee1e2c28a86890a16157422188d508f217cc04ec3e9013a1a72221c5ff08862792463c5150d1217dc2df869d118e203435787bb17f906663448351111d06260c4819892731ca4395887f130e1bc2495c9390799242e49486f10cd62ef2473c19714d60ad4134c70b04d111d615d847513360f3220ac4df0aba142c3ad875d0ebe230c43c870b09be043425689bb158a1052434c1e9044a03c417946f196be24a2348ca6d11aa2e842ac84970de21ed220ac4150b6e1a4237dc5c11451110e22184470df51a4623c87890f0e1e9c376869115e11c5e0f8884688fb100c51c85a9125620ec0f1847c8c3302cc18c87090e161c5c43c875f028612b41e783c915fa2bbc009844f055e0162235c8490422297c18c819709be230452d875b0eba1d8c42088c310f21eec285855d0ab2119423584750a5e18642db8843108e2c7433484eb0806280425247f78dee29b43c58bb68e830a342cc45b78d6616dc35a473f8a3e2242380c7a905ae1fda30dc61b0efd00b6016810c8dfb0c8c54086738b9a03f230cc5b90c310afe39f82be8a27144c235855c8b6f14cc5e345ab8f0a232436a419983321aca1ddc10d173e0f32013c02710950a2e2d586b2804f009c42240e587f616cc2bc86f515aa1f3c072411b8af219ca04fc3450679009e41f811b122e009c1a28bb106e6332408d84ef0d1214545128803101221fc461879113c61acc294860d0516))) (q (ReplayFast.packedGroup 6 0xdcc100810f017a0d4441d8365056e1a24410832506120c1c06e81e3040e01d403b8a9d0dca17dc2df80370a3a143c102c37506ee1bbc39a836d056e2f345e385ef0af61f8c3f285e30f86092a01bc5f70d3a203c404880b0e661e443e287a5044e08b4327803708322cf205ec373107602f4089c325104102f61b282b70d1208040008309060e030c1038205104213d406e80df01b2229c42180090bee16fc11089b10256119405680bd004a32a40894443806a08b2100c2011059085e23b864a84032124423820108860c9415b8c0f08d6208434482b7021e184c35383b7042d09d60198035133d085e2dc82750bee15e432487e30fda1f9444186e10f86222c62b85890d3a085c25084a3021911ae15b8188888f148429183c0840320b410088490887211c265883a875b2bf41e4816319bd0d8e1b9875b0ebe21fc44188550e5a157c53a84b10db50c56387810685eb062c39f426386a6098c446829a84030804416427d91d207ca100c84710920adc641410f8762043c0768319105a038458286730762043c42380ed063220b40288849160a16c410041f98bee0fa434f88090f221f14618418f8c5201d20c1c5bd0bee0fa414d851f06a620241b187910f8a1624336857d095602dc05881db0d96335c5a6410f8002060c0878315062213d417a818e822313d42e686890762078c0fe81f9114e04ac0948cc701861ffc0528829001203ac14d802302f6200c088887f164220f211dc49509a60eb2087c27d031e00045eb8849108e043c11d4415963e180440487c5132109f60c18314831f060c1d8827c8307060c4108311031e0efe61c8bd50b9a24342024273910626dc13943b98a3a28b20c7c847000220840c18bd7021e08ec42441839042043c1df882d0306000418884f51806164c34488411092297c58e85bf0bee22bc30686110c2e29345378af91086081c24a83b9015a331c0c78828830720b42058001062213d46018689190e212452f83e90bee0ecc45788390c2e105442180df189a33bc1f48689015a331c414829b06a6200c40788091786230c3b2879108d211cc1e5892d03061c1220ac4d307d21a2424a83ad1052212452f8801171614241a28b750922331c4f087a8877f211c000810f077e0c44420823b137e21221dfc8210816101c00084f5131e20b418885bb10860fa426983fb1496088c10a8ba4877313cc45381250256037462f418f86a6147c14d8803101e202446187650f22278c0c789dd09550ece58f860103ae33321d6c51f16220a6a1b1c3e90bee2d3c63a42ed8baa237a0c7c18f075908ee2d885f704750b661a88c9085370d4c455423b8d12311c1df8be484331254269885284030c4464185f7077e311a0e6cc791321072e28786a0833316cc539410f86e6043c41d41898c2616c44a541498bee2642088c243067a0d0c1328362821f20841b6883d06220d941d983b9000213d40878309060e030c06f80d901ba072c004802300360664095811105360622089c82919962102087c31106ca0db4000883d09ea0c2418380c301be036406e8149021e066411d8111914e0a6419d410f86da20f418883650612037406c830707660ee4088810f04320c4418480d90225043e08780bd003e0cec14c8075105a2f5c0e68a3b059e09fc47884850c110446188830901b2084408881138012044c670411186220c2408880ad01ba036406f830709ea02f400f80250676080451d81cd887a28ba0a4c36d107a0c441b2830901ba036406f80c3060e000427a83b307720a6c0a48199031320b40f1800109ea1a2418881cd108620e4095835d114e20a4103851f108e1a8440188831906078442489bf108105261b2836d107a0c4418381e30612037406c80df000213d434483b307720ec4056810f022205241b180c1003e0094100882d17ae243c0ff87f305b22aec47885af08ca062417688631786215a176ca73190621620c4cc95031108063448311108620a438d8841137e32a4424848b00ea0a4c127820704f2211c2f685b904010a6e18883650612037406c80df01860c1c00084f50762096c1b181ad0292066411dc12b039a20b2100c61316b10736421822100120814100884718be210426981cc8443010c01d884100ea134c1038847039b0fec67189f482930db441e831106ca0c2406c8307017a05240e642198f0200220e6c009039a0d0a05fc1d70bf202fa0ccc90f008e06dc095418990be311c42e400180022112078c45b005103560c986ee818b21fc461855515621aca051c4eb0ba210d204fc0af018a24aa000c6a70762028c41685150d12009c410819709be000446e852d0a66027c188888f16ea187422340a387621a9c0138821013e0c44000851501e20844235832f0c760bbc28a8689032e137c46e85330a5e07640e980a30daa1b3c365878b0e06035c06a8033006a33443ae876311161eec34e855d0bfe11e2000c6a707620dcc41d809f0622009c41080f1064620b41b9836d09be065c28a86890d4e07640e980a30d9e0bb40008b23092a14bc2c185590f761d0a000c1d303b21a2405186cb153a1b3c381837706e6137c00087bf01ae1b8462940a389be1454057849914ca110c3c687910146202445285830d3900065fe86af0a2a137c0cb855d0a16074c0ec837306ea0ddc11083b50d121b5436780010d96) (q (ReplayFast.packedGroup 6 0x139c60185c107d20ecc5938839023e0c0c1fc841f0ede1de43b888c30eca1f0c4d786b3078e25143e9428b9082031c41484e10b8a1a240878001080a169430685c107d20ecc593883902aa1acc40e88150eca222c4d78aef07922bf4619851d030a23520d1c35d078e0f241538181044e14242b4822482ab0d941b6883d06ba28cc60e843f0c0e120c29180670cba118c16283f5026e068c012815483871e8c458874f102e0a2c179418f851e1182089c05301da1a2400080370762044c2e884f116660fe420489d1108e15e42da86311072070c1a98b7510521ea408f818e83871a2400085b50af218c441c848909e2174408781c31052047c0c787a9107a07343ad875d11061f0c4458b0b0b3625245128c3303ce17fc28785aa839b0f240e681810a422ce20e6c4890ba20f1c1e482a70302282c59c418f8912174416b81b1031e089208fc36506da20f41ae8c1d023d070e0c5829b1006203c44187650b2e19341e7415f8eca1b843998aef15be1bbc0668bec8227101c0298001021e044c4238841107616d45ec83731176207442189e309ce28fa0adc74f0186157a089c40700a6000401b810f02260bd44238841105216d420a84e1006a20e40ad834516ea073c0cd884309ce256c0af419b87d212541fd841f0ee221e43e181cc82b7211c20a8839021e0bd4414800102b6210c273895b038620f41ae81cf02bf047c0cd8a8b07360e74071886f00ea0b1449e8009091e057a0e1c4e107d22c9c2da810f038600d43ad876f10062bbc55f8afd0846289461984448387230c51f89e28337256c08f83010991057e04c80190f7a0cdc0a8415b87d200d427085b50af21a2424a83fb19c6107c4fa876f0ef21dc444188c3114a1d944c381e118fe070c57780cc8227101c000836506da20f4423884109c200d420a88390226210c273895b023e20a41a980c6823f28cc1ae843f0906148c033856d0aee150c437824f023d031e27080c682270fa42da857907f6338c20f82190ede1abc5cb406d831602cc18a829a80a700dc089800100a6171413a8821107613d40ad806d0336333a036c00109122084087855302be20a403681ad144a063e2848b3882bf1a24087851f0536089440782a71989056e410810f0002154c42085c107d20ecc41c819b02be20a403681ad129228942f685090aee15c4247852913c620743b283c715fa0a9c66f865502b6063a0afc84107d21704344810f053608ec401880f1012210c45f87650f8a19bc17282e719b223243654053806e044c3448001021e014c4238821107615e42da83630c6220e40cd83c70792057c153818110822ce42e884890a1208920cdc34506a62dd441481cf035a331c11385210a46111c21f800904aa019422f87bc82bf043c2da83630d1200042a983c915fa066c187829b075a057c66f419b87d21a240cd415f93c6057c40e874f0abd0c3e40189e9101d066e1fd83c707922bf411d8bf5056a058c0cd40538d120004423882109ea0c944df84071082263c1f48843047612541fd84d31052338c0d684b90966030c2948c99189215d4247805282270dcc000883b022609d641084f5064a300a089c00104ea044c4df427586da20f41b286890002101c4238821108213d4192898f082a0fa4670884310720d7411d88288403061457141f5821e0f1c3ad879910fe135406789ad13ea2a7c4084037806e2122080c3730d12043c34f8bbb0672200c404818503260aac43f88c30f8a1bdc37786f10d661f841f781d90c3e17742c740c78316147c30c8b3480db200c40788c30eca0eb44f14037905a00dc100859304ea01b204fc80f1012202c39987910f4a08b4080864e80db0adc344810f0bee16fc04f88af079a185c0c2819300da2a24287869c813f0adc2df87610f4a193c3ae87c3159a0bec3af872d0d1222bc30b806d0d3a143c5738611021e00042a9809f0f0a1e9c3bf87270f12031c56e847680db16fc15b810f0002154c407880910161d9439987910f8a1e941e68acd0c9e06140c98101045a01b4392830f03e9031e2df875b0eba21fc3e182fb159a1b2c06382e705ed0c3e401880f10fe1d9439983cd15c206140c986f10ddd027e34482b70b7e22bc30b8611021e138401a83e9061e29dc0e9846908e6106434e850f0efe23543658185013d1066401880f1012230c3b2877313c60f3420f8a2d030a201a187cc0516f509d601b820106e6106441d85f706da20f41db835106ee0dd41b983650d12098c15b8593021e00042a985bf199e20a40818ae70d3a143c6798204820716fc407880904ea1b843e281e3159a0c3c0fa80c30e421c945f5806d0066040a13ac5bf101e202440587330f221f143d28ae1045a2b34327803304ea1bbc28e83ed17d61b2424c84aa883300042a9810f0b260882125c86f02ad08862fb82b70d121a7c4078765079e2bbc40487c50f221ccc1bb837506e616fc56689b102022ab41164101820203e45628274806f00dc41642078d12200c40788c30eca1acc4f183c70792185c0b182bb033500de08780010aa600dc4108207068a0d441a48353107a17dc41481ad1072073c66382270a1216fc1104227839e05640aa806502720022110c6890d3a0adc45786171006203c40588c30eca1e941e6864f156e020c0cd4207856e043c1e3875d111602f62fb8948806f) (ReplayFast.packedGroup 6 0x29e1a882b312d20b62029c1ff10b900e605a8039021500de28e85ff0d3900be24a898502d61e32000c0a7022200dc2e9800117ae043c01780451076211c1b982f51052226c43780c709ce275c11a805316ea333c31180fd0aea15c424180f481fb21bc2a1853d00ea10fc24785230aed014e0008037008a21041f4811109c2139c257810f10760dcc17a8829108e226c43786890ba618ec10880fd10720b4402988c3117e1acc4f182e30c1a14a441e8c5d0ae2188c07ac521087d014e27083e9164e0dcc08780010eb61dbc40183c9144a30cc0c285090a3a1e9c02985770ed203d42328401083903f61b9810f120a1804101880310122eec15488bf0f22035433882e517d612a2063c001021e0dcc17a8829006e226c43786890ba6210c06384050912040459c8ccf0a120b4411240c7819e16940e1860d14c607f2029c3730d12043c029875b0eba21fc461888b135e0bcc3598c330a3a063a029c3730d12255c1e48287023d011607e8846805f029c07f859302221a2401b85d300022f5c08786a710760dcc17a8829008a0d141a88b75199e0b44063802f00a6122432e865b0c0e181431c843f05463072017c2d10af2164c10888430812125455082e505ce00bc420848908560bb432e8607188500be26a85b301e600bc0cd40c7899e1a1427884e71082210c2d980f30336074401584c0808b03fc00080371076043c088837305ea20a434485d317ae05544eb804500a612240e6875b0eba230c44586b3129218342f6865280a720ec1b98593021e000435383b1080e210426284c900a610542a188bd107a20e41ae8bee808b164c00088430812031c420848908560bb411b804518d5055600084f109ce21040638842805f00bc0ed40ff82221a2401b85d300022f5c19189bf13ae210426784e707d21054421823b1072125441482d102aa05ac3c687c1094a264434d85b307d2133c42183fb092a05ac3b7841f0eb6043c07f80f9079105ae1fd879913be09ca07fc8430d120fa411d8829082a20e42d984cf0af2043c00086a7076206644c289c503c61e5c2f6830701fe2a543b286550546068c1d54111806e00045eb882081fb174c19189bf01f9029e42485f70d12044405380ed006e043c00088470b9a060c41d837302d6207440a881b0e9e21e43e1888b0f422b9c34e850f037e07f44218207108208d4343420789c20fa42de8c310b1202bc05a8afe83fb125426a80cf05e6265425c41bf845e139c2d4858b1085060e2e6832312a608bc3434111814e00dc1b183230629029e05380370002208442384f5065a04441a28353199e20a45ba81ad13d609f2088c001006e208419683bf10760dcc2e685f70d12084408785530d3e0ce44018207055a21fc46181830d66278c420860d0a5211f402681110b4d029e01b8211000206fc1b18b750646029a0b5c28f10760dcc01b8363108e17341a9882906a217dc344810f0d66278c30686110c2e14a41d98ae70d3a142428787a70ed203540fe82bb0c82190c5448a2d02d6210c20083ad149a21021d6c4e107d22f8c20d866f10e21dba0fec373108e00dc0878001079a1d6c3b087990f4a07f42de884107fe0eb20fec5cd0c9e0eec232856f10de07f42d340d5830a03521d9c5290c2e183441d8373006e211c2e68211021e0004401880f10121d943b987910f8a0ee41e682bb0c82190c1dd83c310820ecc2d6853710850f0e27083e9131a108c2c48c31005e15f405781da877708bc2d243b990121f143c8880310760dcc423810f000206140c983b30dde13841f485bd0b1230c42be8bea851f0d8c2fb8689021e00044a48803101e202446187650ee6328435989e3078e0f2430b86410c8614a415d8185051e211c1d9c7991076210453d83ad89e216b465d884286c717dc34480370002184c2d8857910760dcc53e881510321f0c3c187a5132216244d0864710820f941fc84650bae13c421543158bee1a2401b8211021e164c2d88579037e0c546078c8d0786207440a88190eca1b843e1888b0f0631b42c4869d14aa074425184a103c60eea18ac373076a320c41d430f865a208215fc0ad056b134c4c240a78422164c0df834506a6333c410882909ea029c0d6827d998e04ac1138041088e00220dfc6130bee1a244a488e10312200c15d82ad1106230c52a86b3037e0dcc13e428f89c20fa40fc80f908450a2e2fb8b750d3d08ae2bc82af03ae24744b341f5830a064c0f288db055607d4669820083eb079437789390455047e0c982be822700ec04c4037806e20b2063c3730d12043c5be87a30f3622c43b2888b102e0f1c1e48949144a278c3598c7f0102176c1dc4053898a132429480c313c622dc49a4037800200dc1d8805301da044c2e280c7137e1224599832f080618d4421810106a62dd466788290f5221bc16b8b390a42282a080c4d5092a122427885c50d1218fc414886f167215d4284852918c21a82063c03700a6044c2e280ed00020ec4063834506a62dd46678829023e08bc08089d0823f073c2e28b410b8a04060aa89270f5221bc24782d700be026411280550032142411340c7908213842e2859301da1a24000863b021e0ec406389d1107608bc2738373108604040fa8495019e17fc2f982ab056a070c51684b6818f21040638829006a13842e285930d12000431d810f0516))))) (q (q (q (ReplayFast.packedGroup 6 0x16437a439b84020ec40768c6510760d941b7837112461b04294815f17920dcc0e5869f10861d643d187650f4e1fec1bbc0d5079d0d8e16485d30cb9080641e836304020dbc41d4363876203b46328365076e0d4c1a88849105220ec491829b0362301c42186bf18a214a424a84d5019e19fc312843f1522148c1b6420184020dc441d420190920d940008201053601dc1ce43198d82151414d82c90ba61fe2100c36512461b04294815f12c201dc14d415f90061e64569414390de148c444409f86d2080439183bd09aa12544d9836706d60d24407809f028602d407c815e813f203c39985f116ae26c404f860f15921b1a14dc6c10d7e1514483425f91aa2e9c57642178f3205520e2c3190ac5050e1bb824b11a901f6164836280d71a3c124824717d60e6a02bc28905221e143bd86d10dd61e1c3d681430a721cdc39c87990fca12cc3258649081e01aa008c2890522135424a85fd1006203c404880b0f321cf43c887a504be097432586490022112402b86e70dd21d9c3c4807d00d62c9c472840f0a7203bc25a414384be0974008805680d701ac148821680fb01ac148864b0c92104c23b40598cc2071417c400d8a3e02cc00683cf0eba21e444589bb0535003628f80b3075a203c40486e10e321e440868143095a01f4006844f00b10eb628f80b305361a944dd87970dc21c64086814300fa0034228805880db01b43348a86875723fc3da8bfa873b072c61988d50a3a17fc352439b8496112c46a4377959625d457743759116072c35086a5135e1a2c22686d086e7147442841cb8d1a072a1b6c0ad1052080c41c43638096026217ac27515fe16345f985888517211c201884284eb143c579421b998e080a099c0b30c89014e51b87ef05d22faa022c0cf09b214bc10d400185ea011414584eb04ea014c00088490cea19e42e888450266211c41d81970a2a137c5ba8353199e100c5958829039e00244e48431007e1ea2099c133108a1ab4000434791161c4219cc82906ba20e2022c339051609d407686a71076014c00088490cea1fd44238045123d086e47e89ad04362e42099c0ed0266211219cc67900010bd635382f4862b133445e85068497143c24b8a3680cf019c12543038dda1e1c23d40c58cf2031217ac7f500010bb6303865c85b3230c43f899684d309a4085428f917620ea0f3c1e701990a2e13a80ed05160a3c420884500a6000427083e90a2a065c09988490cc619d433c84a50ba6211c41d879703fe0c8c481428f851609d400086610cc60884420882d108a00d427083e90b8214540cb89db0c7a1e5c3c9879108ce1b8443d87b7187600b460585890a1602bc5f9428b851e0a2c00086750cf2011441d42998c02271a147c2750d4e0a2c14780010cbe198433186750cf2210441687f5108e20ec1f481d903a600d427085c109ce1714601830307f2107c3b888790f86222c25484a50b1200dc057850f0be621da147c27505161a9c00086750cf2210441687f5108e20ec01a84e109ce1714601830307f20fa42e0863718150a2e029884881a71b3c069402789de13d43fa8026850f15e4547896e84eb000433c86750cc6014c3538821109220ec3fa8847064a037c2778275189a263c422840319de131c42080ad198e14a426e8645105109f62ff858884c728244234221863220b2102c5bd0785040e2728406814f13544fa810b006a00cc53d40538d4e000433a86791076211c3fa80530dfa20b2029c00100a60adc18c80a7107a2dd41b683c70eba222c55340a78002014c32f826310520c6408180a710720d740e786a70fea19d44238679107617dc1028b1d108213ac2018b2b00121ea401f843308a610c42458095004a140a102c5bf00a60c6415b86770cea1984270803504f9040e1ba837700021aac1b2805306320adc33c883b0cea198432f85f7118e08842df86310c920edc3f687e502061b843e18ae70d3a162428784a309422b2c102427d87d2162453b87cb0f921f1423987650eee1f9c1e6841f0c92061430b880682bb038c05540539042014c00086790cea197c353883b108e1fd40ae832501be13bc15b8c4d130233bc1b28cc710520d4c4b4829a849b0d1c28b8191079623340bb4053800219e433a86a71042014c0aec83b105a211c61c87f480a7208402980010cf219d4330865f0cca1a9c15b827d107a2dd42fb85bf051618c44a589b11006203c40486110c2e1d443b287c5066625041e58acd02ba09340418afa84fb0adc18886630cbe20ec42387f51302037c277839d0736313467780ad198e17dc2df882906a6147c51b89b1194e11941f284111082100c62f842c80a700041b283110cf219dc33a86a704fa0a1c41d8981060e014c4184287904620944ce881e84fb00041b283110762208465f86771302210a0f4c8c310fe185c0f48a22846b173c11a405d8872017205fc2b1017d09ce26e8a28847716cc5c141c38cf6070a0dfc67d037d0176037805c81cb19ec07242378cfe2a82113c4d7177d02fe2da80be844b0c644734219863630ba101c35d044d07861ae8a20839b13bc2d041c38b660f620dfc5b514a5068e33f8cbc833719d441941998cf606620c7c35d088d055633d8218823f012c53f41118cf60782087c35d078104060da8bb481ff0a643ed40fd8cda12aa07acb5f05ed031e0c982bb0799) (q (ReplayFast.packedGroup 6 0x65c02d8365107a00341a28353199e1fa419e8a31124e1df4414813b026e04e421f80750012035c5fd855d02ee14a423288410d8a0fc401f8a570c65035e1a98829107a0d941a2833d026e333c493807500ee04ec518843f0882017c09c877d0012137c0cb82ef00021efc3da87b90dc21e940ae89610522035c05680c9105a170c420848107e200fc07840c980be00f406440d789be145443c8a6513162aa461b80d70be21b5a0aecccf107a0d941a2833d026e249c03a805f02721df4004813b146210fc0b4807f021602b401580c9105a00d4420848107e203c602e802881931fcc0ef80f112f100360088843013e2124422851509be065c02d836500020324294816d0d8a00341e7875d11160dd40e58c12819314540cb8bfd07561efc3da80ad01661d944458829182e2a6c352815d054e297c41c83390bda156c253409f8022211428a84df032e016c1b286c10d7e2b5c29485470a96189421f809f06921a3c465409f890e0d9402d86bf0c4e211c03b860d0d8214a4008884505de20f404f834506a6333c3f4833d1052073c303870102720174004409f97fa1ed444587bf0dc21d943d988830a2a137c0cb8001182e232c62286a5054e0a1433385ed12c20d8c32e8169105a16bc085821d0b31021e191842680ff058413d4061856a2e140aa40578bae26f2008c05b06ca03b400c8011004b05041104019868a0d4c5ba8ccf0fd220a449387a91462073c02f8b69183a21bc21f80090a46121410180250032118c1338098803b314407689230d821afc14d88430a52189c31284d5108e102421f867b003a20a4059851f170e0fec4208b3309e2047a00ec9231086135414d813f0a4606c403040118aa6016c1778365000203b44918843092a135400e8849010e06040c5818503260ef403f865f0d161a34347883d12c20a0404f80110bfa0dcc02b407f810e0ef40c981850316060400e884906ca016c35f860d1246210c2a9800101da01fc1408369107a027c0088834813f1b042a280751052248c6288839067228c45b4843f01d2121429189190d0a15da03fc193030a016c177800112c201fc0e58bc906e6235203fc3bd0aa6016c1b288031016220c3d2807f105a16fc32485fb013d01fe191807e810f007442483651246210c26a805b0d8214a435f82ef0002021c335865f0cce1a2c346868f107a00341e7875b0eba1d7c3cc888b0e161ae41b980c302d203243688bdd12321d5c0f18323070e20b4144802d10ee074c0e4400d90920d9414282b3001a097a043c01d10920d94491805b0d7e183414b8087050a087a14bc3651246210c24a84d50c7e20a400e884900b61b0429486bf06d605a441e825f079e1d6c3ae875f0f32222c38586b90d421a7c083867b0a1217f4423836d0c5e21ba12fc8490566297c41c8339064626744938a310c65021e4248087043f0f3c10bc3470eb9021e42488430576297c191839d1006220c03fc99d060e211c0f1867b18ad00761b289231086135436085290d7e31443128627087e211c00e8181031620a42918061967221040aa879b0f3e1f0c3ba80610bda2642030c6bf0c4e211c491884307f60a6c6288625087e20a40308523091e0c64231882d07ca16ec575401d86ca248c421805b0d7e189c423867b08123144312843f0536123c03b86c10a520bbc00080ed003a1a3c41e807f018605a448c896106460a1459983cf1082085c3ad407f89aa14a403686b910521e8c0d8852300c21d943708577079e042c153802b0789007635f8627108e3144312843f0536123c491884309aa1254360852901da18fc41481b10a46018459c8577108205543d1879b0eca222c1e7869f054e17b41e2831908c6007402a405b80b60d9c41d405b876203b46328365000220f403f883b06de0dc410f8345076a0edc1a98351199e1df4414884516d2137c28a80090016097c335865f0cd21a2c3468697052e212452e855d0f661efc3da87b910fe21e461b87a5094a192c32783ed11aa1dec21b86e70fbe016c31080870b2a2c3a14bc6c10d7e14a4312862b16ba210c2a3854b087e01d42208a2684bf211441d825f10921454360852917fa2fdc3da425f8a2a1b0435f85290c1a1894315862717fa2d7442387b30f6a210c441888b0a8e152c34e843f00ea17b42438363037e20b210fc07f10760dc41b783b101da31941b2821f0d1a1a2c14b88490d1a1a2c422819709be145452e855d0f7e1ed43b2888b06e6097a14bc6c10d7e18ac2948845032e137c28a8bfd16ba1ed4421888b135e152c3528075089a289a10fc07f06ca211426f8845032e1454100c931119501fe100883d076203b4632836500fe19ac32f8669052e0d141da83b706a6333c34b8699105220ec3be8b6912460dbc1b8800910861b0435f800b09aa033c294860d0eb21e8c3cd879f0dc21d3c43c87a502160be425286490c96087c20b8a04852f20ec346868b0cbe0ec40768c6506ca0dbc1b8829684bf1a34345825e852f248c42186c109aa033c29486b902be1e8c1b98ba70eca1e9c1bb407f840220f41d880ed18ca0d941cd8345076a0edc1a98ccf105220ec3be892316d20dbc1b8800910861b0435f800b00ca125426a80cf0cfe14a42a2860d0d722a443d1879b0f3e1b843a787a502160164377807700fe01d4325829d052e24ca02ccbeb16be) (ReplayFast.packedGroup 6 0x175c0e782d101aa1a1c1d08925046a1234025821d041e028c01e823c80cf006c10883531052333c5ba834501da2104052884901ae211427389230a8225cc26383a300ce039a052c1cf0ba60b4400e80d5124a00e409a81df001204e408783410a8e32c413686270cba04cc04a80a504d504d62e980d5124a00e402f82d104fe1ff4302843f0a8e32c4313840702961314342823e81ab073c5b4833b183a002412a843f03be2d9a00ec0d5003903360cb80ed0e0e1d6c08580cd193503e60ef8065058221bc13b827f04aa182422b85230fba15cc2a2807480cf04e40c78b69021e0e8403340ef8a8e131a06bc515032e006c667825b08de05dc3da87b710f21f0c3b985f70409031e29880af018d033615686e2818f02d43ad81e505c100f60ef88b4805300f40ef802880d70aac0c38965166d015e4568a1080ab14540cb800d044a25fc383870910fe21e458c84ad07d62e4a00dc0011096004400d40538bee16f44e2866703f1006e077801b01f200342a98843109217dc02a883b00a6211c0c1882d14be16fc427875d0ec2222c3d2869f0c921a3c3068ae51079014e07c85531086006c42480551076135424a85f70f2a05a4006867b0af216c45c7858907de014c41e839f0d7e183412f864916120f1a02ac00d019e19fc12583c9018e061406b40538f2a003434781570e22229440782eb05d21d94029884f03b5006e07780f9076203b400d862717fe307c2e2822f080a1a1c2448a1b038e0b24197401b81f2210c26a801d0c76003400080ed0812211c03580b3016a20a409a883b03960e9c1d2839f028e01dc24781b100ae2ccc4168841003600d41e38055178a21f406640578cf61254191836300ae17b4420899102d61f0209ac55301da04d441e80d5166620b445d884081ab24940d8848f07420e8c2e9836310e6179435d814301a901ae42380f90812210c26a80ed00d620ec0a38165166620b442083fb056a0fa401a878e82cb19ec1918057005e21020a3c5b30b6a21044168323137d01ae07c884309aa00742a9800d0002072409a806b105220f4294892507422c040a181b101ab062c21f40cd95be08b40f580cc80d719fc06784d5092a00343ac8b2f15221e8c3cd82e705ca1d3c43c806b05e607c406a410380ea249463840f981de040c25785411246059427389d902f61af41518075028e164c5b5859d0d0e0c0441d8849108217dc07c4103820603ba099c4c7175e1332077c0ef0265040e076854117123084491862b020605ec03a816509ce123c2038575137e1744477808d060210d43fc80e708b6000c1fb4169801a1f2c3e28765101205a207cc4e1001a0fa42de8b27040e1d743b883c9195a031c0c28807073a107c404880b01f221ec3c88c30840f21e43e1888b06e6081a125c75b0eba21fc44582f70cd61c42110c70910f2087e0598c3e843b12344bd420191de023412041e780ea27f431786be839727f414d4103899a040c26341c9892a033c54341c78d7e0bfc53741c58a522cba0c9c547062905860b883a882bf012c21740ef801a21140cb888f07921a3c3b1883d0f760e7c640405587f616ec01a84e10aa600040c2805510f203bc0f5822d0e521cc43cc8777032503be33d83fb092a13840af86f70ede1ec43cc8155097214e40778abc80ab16ec3958771045a07ac0af401b80ee19ec42083fb092a138441680ed054e0aac157883900be286404c805500360014005825904f217b467181c303ce12e20afc41f08420f9c181415d8a52055206bc00d000232b41e386f701ae1ec40af85390d1a0572099c83b108a058409940f18a8225cc0788c208327060424a867b07f6055425c84210a5203bc2328a110a1215ca09ac67f026904ce26f813282db0e7c18341358d1e135424a80cf05c60bdc59782370e8e1d4c43c833102da0cca035cbeb1565014e347800d0d3e200c40788090ea21d943c883c9078e2afc0c982a901aa1c4c0358331066a199433781350a1e014a0c5c521111105b627e81670bc2071c29c87ab17d62b0a0b4c3c9078e061406b415d82c20034407815d0eca031a0b0c00d032e223c1e4866b1101057606784d5001a0004401880f10fe1d944d682f307920f1c17281850506035437b8beb0f62092c29c4157801a1d6c40183c7157e035a099c00d000204ca09dc18f02ad04ce0cb8515111e0f24335865f0d1a1d6c3ae876310fe0dd43dd82f70f5a2ff4065853a81e3189421f40d786e6072c5d340c98002212a04fc19910b100fe01f8145019101b631986be80c717a414e863280b7248c422400d800200344254025910a1622008c0ed0049003600684d500220d9442281970a2a016c1a4868f0401016e0088845001a1354257805b06ca20f4031806d068a0d4c19e8829027604dc534406d909214540cb806d0442297c2fb88ce80db03b40a083230612030c054806d067a0ce415985fd119d018e02d883d0022211400684d5092a0d9436086bf0a52189c5fe8133108e1ecc3df867b0f321d9435c80c306120c8c4168cdb068a071419c403f80c61fcc2ad84570fb900e624382d705d9003607680250022211428a84df032e210c02d82ef013e212400683490d1e0da41b58b170d42203c404880d0eca1b843c887bb182e1c7c5328c2702ee30343728039131500360088843013e2124422851509be))) (q (ReplayFast.packedGroup 6 0x5d44c840f78f32220c07b41478396051c0d289a884a300140038270827b001c12881cf027904b61a5812c85530ff4563415f8baa12340af429d94b213220fcc62b072e1b0a046c5150b7a0fa42fb81f90cd219b404640a38b26028a031c59300c501b62c9806c85372a5c42341338b2604ca0f3c1e7108d00460088846818b0314423429791a2211a145c959108d0a264358846850b164c41342839736211a0e6c1cd108d086610c88468503164c581427f8ce6211a13dcc2b108d09e63ce884684ef253c42342738b8e211a137cc23108d09b660f884684d72ffc42342699692211a133cb41108d0986586884684bf226c423425b93e2211a12cc9e7108d09562d18846849f18a4423424b8b3e211a122c62f108d08fe3168846847b164c2ec42358b3a211a117c5930f5d08b62e68846841b164c106420b8b26082a112c5930c6508862d38846843b16a4423420f8c4e211a103c593081108162c9863883ff164c20341fd8b8a211a0fcc3e909ba145440088ed094907d61c786be83df1b2c0f741f1806a291a0f7c75506ad07ae3e3871080a7134c02941838d1e060a0f4c04d01be076c4798cb483cb137459d41df8a2a240208cccb5023223ca01ecbc7007a19220edc4ed13f5072e1f183dd05a623da0e4c31f1545006e1af88f700d6006a0bbc35b038e06bc0d088f702ed071e1ee83e305be23da0d8c32b0275065e4898cc081d703ac09141958a2a155c4d787b482270b5c089418f8d1a143434e418b8bfa22520c3c38103d1061634a88d683070d3441a404b809629820bbc2cb07b505a61f18c8b07b9059e3e2815682cb26a403a805f0bce22820abc5f70b7a16220a5c03707d20bd2010c02108ba0fda06dc0db099104e609c8cf0828f0f8c1ed81b511ed04b634a8333128204b40978244828b3124625414386561a1c5a2811901ba25441f0413b8ba2243209cc601127504de1a78828826b180c130844f0b21047e15c822c821f0dec16c40f98d2a2bda07ac32501be2462063c57903da031a079c51f0d3a203405986df095903c62bc83e90b8224744b240e785c60de441b40d7816a246a06ac5bb088503363478c4e818f1c743a782f88157249408186c1014b05e419e40a3811e01c424684bc80af088402b40598a2a19e4344852f092a01140678b5d0eb20e0c1c081950f461e6c377874f10f22c6405a8058813b2b442af408d934e1a7203ec68b0be61a72036c33b00c61afa035c38b1509019e1bf833302ce1ad202ec6010139015e05989aa80ab10e421e860a809723d415a403f9106230c6318a7d03c60d94183403d8d621adc1428ba0805307dc674401d8b4a211a008c1ff0b910036000884b0022003200dc8a300e9006626384250999003600d835316ea0d14414803d003a00341cf892f00323074534400d803620b442183531052333c5ba8345001a0ec4076883b065e033c014803f14be012c1d0892500ee015442281970a2a2d7402b80c719350156205883b019e03b45fc84f1091621bc58e8575143e157a025cc1d067a015409b84f114d100fe067800d137e21140cb851516ba14a435e860d0c4e211c2af8b65037d00a6421883b019e19fc26a8495001a2104202803507d222ec2e08b3f108e02bc05a8bff03ea297c134401d80360d4c4148ccf16ea0d14014839f0036333c5ba834506a620a40148925059e017c03b83a30742084401e884309aa073c006883b0cfe033c00e840b0bae012c424803f108a065c28a8b5d00ae14c405a80cd10fe1e6417980f503fa1c5c377404b8bae12344a7807d0812083c1008685023d007600d8ccf16ea0d141a9882900522494167805f074200f442184d5092a21041f4801d109200fc42281970a2a2eaa01fc1cf10de03e400481390275007601e84050036210442180cf04220d4c4148ccf04b62dd400e8bff108a211c28a80570b66300407980af016a07bc0ed4029839e2da419d8c1d067a00241278255087e04dc0328075059e156c22b845b0fba0514014403d80360d4c4148ccf16ea0d1401e882d00960e7c01f884109d60152025c01b105a0d4c4148ccf16ea0d1400683b101da012c27580550742249406a8845032e137c28a805d1092297c2fb85bf19361d743b188790f86222c4c387bb14ca2b3434e8513139501762e889d080ab0cec051824f04aa17442e5806c80972104270803507d2170401f83a10096212452f85f7164a29dc422846509ce0292025c01b124a01dc42085c107d200d4270883b095e0d14006804b108a065c28a8055015a01740e8827313321c24395877100d501761d182c5124a017c4208035039e1ff413f8255066e181c0a883f3087e02341378cb10012189c0558847018619f40f68744809724941d08541028603c201fc1cf00360d140068b6912460cec60e833d001221141278255087e04dc0328a5b00ea21241628607090e017413f403d8036333c5ba83531052073c1a2803d073e1ea44978a3316d2307419e8009007e10fa01ec4af0036333c5ba83531052073c1a280ed00ce175c275803d1092028c1d089250096035442284df0a2a035c0e881df08a60024201828b027223ac4da80ad0c66130c05540d780960b3c3fe823d048608d40a540d589d6122c052c54110de15d2051c1cf16d20cec60e833d0012093c12a8137087e291403a403d89d6) (q (ReplayFast.packedGroup 6 0x7dc06489fd0202145c01184d1092a011c48c883d191e19ec257820701da0bbc08b884107f61a3c0ef81190fde27346208803002e0ba43cc89f505d614c406941199622077a08bc4f71386175c2a78126809b013419081170bd6002208bc32111f5037e1908ce7022e20f2026c32118b201040028365009a24644fe83a7107a234c080883916e613dc424884105660932026c32118b201840134023908613bc190884301be23ec011804d01b60022026c843064225c4647891703fd008e421898f023201344778321108633bc08e8023182a090a026c1191086037c1908129009a011c4b881fb191e01d40bf81ff1469053e02381b70251046642183211301045e48c80c8820320a46638caa813f16c42bc85f70d1e07ac2c4402991a600a4004406980d20db2030c0611082040410c804d03d2175c27b820708a50186190806101be23cc08b8cb50771018604f80dd00c2046410c89ff06360a1426780c30202074442183fb13ea05d4060c5790b662a0a030c35700c206d418e406180c2053c08083210256008c056809f01ba27fc06c81d104320c6c0b48233071220f40608cc703ba324c0d18a4b10c1068e47081a30a5e217a060c1010046027c06c80c082d30c844888cc70181053e19089d680c30c84095809f01ba27fc1b78395060a09042e98101004602b404f80d903a208640b480c1068a053c1b885290346018443041a391c2018442f409f864223cc65a81170252045c04f8318822f04041908231008e280c186409f91e632d41908219024202b404f82db0ba609040f181991085027e08b83210616078c04f4117872a2d1204fc84b0432102c056884308e2027a080c21906420e6c08b823903c607dc1d1835702520484056810103460edc1dd8cc710560c6415c84bf0f9d0eee19083a3022e0d5c1dcc4ef02510ede27b889283470c841ab82db0ba6090a080c11707460c841ab81290632245c0d183a30472078c08b816904320c841db8a0307a6011c0808243015a174c04f43b786120e8e11c81fb074508e608b8169064208e44ff83d318590e8e06e830512c601d20d1c39b04320c8448b87d9011a216a08bc1a3022d0dbe190836f07c10e6e651839512c50dbe61489fe86af011c18eca03121d0c2619083088573217c631886084c314041bb42198432011c1304219845a086211cc3210472045c02382b8834f06dc0d3807482c30d5c02d86bd073a05841b84301867201d20b0c9fd124a0a8c0b042c7836e0ce41ba41e186720db205dc35d01762da449283a1074606ac0f04293893a034425b41a3858e32d2041c5590106155a084c31d140606e418c83e1034601d41498306820f06e41f0407b820e01ec08442d3868a0f8c1ee8913071e0b4c158cc93107907c618b81d719e2264c0f842a9819e032c36989b90ed60aa2044c08b011210ba07ec0b707de03f446441a980fa2b3434e86670b1223241f68876823f076453340338066047a0c9ca03141a21d209aca07032504be1918a99098904b62e8839a80f3184c55586470a5211941b7406783520ccc1ba401391861d441a686890bf2075c15885bf16622d4439d89370bea2b3409a859116b219bc336807906fa004c0338bc7175a04b409785110d5e13fa098c23d060104be097813110ed0d261a482e306ce0c4e189872f109d0ed615b884f0bee16fc5bf43b3858a19621d6c1a9037601d2051c34706e9013e21584330146013a052c1fd06520c7c19582ed066e06741ba836d0a022e54505855111ee0f5c05243ab86b606cc1ef434b868e0d2c15c41c986be07220e5c35903960f6c0dd88f686f30b34194865b18ba0de404a896d06b230d2127cc89153210120d1c06f034506760dd81a9049d01ee03d819c855f081432c41a5834a0aba1d4c33908590e9619c81bb06e90e761b8809506dd0e6e19b865c864f227c3368be2849f01d44a8824f0cb5039e18b80e682d719ec0b5402f8cf600ba02ccc0900b1031e33e80c6850f19f414340678d2a019a115c313045507c62dd81f0830f19e40c340458cfe011208bc327022d069618e81a4872f19ec429431b863e294207cc67901f1061633c818483d30c740f44169863605a21c5c5530a490e1e2a984f886f3154c24943778aa615321bac57510890dce2b9884486e315c4422436f8ada21121b6c577108906de0db8844837706ec42241a7834e21120d4c1a910890dae29e884486d3148442241b9837221121b1c56510890d5e274884486a31394422434b8ad621121a3c48f10890d062b388448673122c42243378912211219ac56110890cce2a1884486631514422432f8a7e2112191c541108906b60d68844863313d442241b38366211218aca1d18e60682176cb1b09d60bb2181c1fd04d631a4343430184960c1a062c37b0189051e1ac814685ff0fe410e414b841e07f411082790d7e09b434382ff075100b6016897f015e052a176c92104cf099c003829c822f32d40fd811711e50b9e3c9866710f6055a144c95104ed004619080110512013420242e188b2115421a42d9841e1afa0d1c0dd0289046e24a811b03450b46189884e859f147c09c42cb8a3e1fac10f42bb83ae29820d2c2bb034a2542160c20f0d790aee15783db072232d215cca0307c10abe18e83dd07c60b7c50142ad92261b02155cb550f1909c61fd867b13ea) (ReplayFast.packedGroup 6 0x20e416a83e307b606041b2817111ba00ec2968983094a19b424c808503b2074c07b86d50f8a202408b408580ba20e434485c109ba145437d849f0f6a20543e2855d0d662024232860d0d3a17b41d9405d8d12137428a81d700b900ae06d882d011a212426e851518e60c0c65a82d300560b5441c81d7027219a411d402b8b82023442484dd0a2a0fa418d808507c220ec4148365071e00ac41e868f05c60a1c4b7874710f21f0c07e810081b70234424840b05b602f42e9803104f231cc117896302e503260468849081603b4064882d05b602f42e9803116e20e1c13c804110750326046884902ee20f434784dd0a2a17040648c73010a068416a895105a620e409c826c819300d42e0868f011a212426e851507d2212c05b883b156a19e41bd834519260b541f181810076035c25281010f821f2443f877701f62e4a05bc84b0d1200c44168ab5068a023442481a5104201fc414817703920ac203fc02b12f900c64258689011a212426e851507d2102c1d8832905b602f401880b7104201441c382ef04fe064c2bc85b30cea01dc06281c91052063405982f116261e343cb803b11061b84094807f0709031641c80c9189d02de0468849017a102c018838700a2208442586890ba6137428a83e9107602dc51289af100620243a388150f220bc44148177107a061406289350a52030c09940b7909620ec33c80311042023442485d305b6137428a840b068a30d41ed818106ca00ec178882902ee068441e82a306f2324a01dc6890f1a1e4446188090f6e1acc34e855d0c1a17b45e0403190961a2404688490ba60b6c26e851507d201846578843109a1254206852f094a0d1411387910f6e13ea015c08d10920844015884b0d122ad41a2834f06aa20f441c814705aa208463d851a80570844046884909ba14541f480dd10420c0c015868109de210c018883b072a050a015c40b011a212410880dd10420c0c0ff8c73196a0b4c2e084dd0a2a0fa408280ad016e04ac01580f90f261294334849503ca210c2f985ff01b6065c0a6803b037a002207cc40b03fe15e42e083e90eea21ec524842313222d0c1fd84650bda20e442182d501f10416046884918e602f441680cd01ba208465a84dd0a2a102c0ff83e90b6615e425687930eea21ec4c880c1168617b410a82231072066421182d51086119407cc3e110da131206ec4dd006a25f40c680b305e2146c3cb8ae90dc20412066c311065625f441040419042133c3428a9909d6145442085b3011a2124639819705be01040a080851052063405982f10f2e1e4c370887b021a030401588a8810b31cc09f81770342290c41e82d3019a2cb2020c2ef105a146c0f8897d10722264414403f87ba0f8c1d7817b052a01d2014c5f70d1e0ec410885b1005200fc09b87111006202c46187a51096184c33a86b306fa0dfc06e403f827e08441948029105220e41af82cd01be17dc347803f1006204a01fc84b0c260ca4461803f109603e441d40298b6215e42fb868f069a212c3098029053206240208b4b051a0dec1bf81d5010a04540f9414f865225720a6c4a50932125c43b412985221d02093c27f107504961a8832300b60e944894121875a0dc41b68331060104761638924822f01f40b7869c822b1c8c369411186461012080c66d093203de13e82f481bb192406e864681bf06cc1f140dd810a0af206cc39506862de40bc86c081a727fc02340d191c2084c63340c9868a324c63e40bd8652275a058c31f072a29444a883310d8101e60f685f70b7e1a240cd8c6711061f4428487e3102e01e2049c3950d8100c62dd83fb03da19fc24a84a50f1a1e4c3cc888301ee1dd424d859b01a2106c20f85810afe119c018887680d303941434013869a02f4401880f10121cf43e2801280a71fc448c4047875a0f82020cc5b017900a616e8182804f01542a8402387c20f6c0d9836080431a3c46c401f887a0dda00bc2350d7900460118321002e00a402381b70022007c0a7812b004e02b40f18c8f190a0664420401f802e0c62008c017005206dc023806f0002212c0118495095e0c84020884900220b241a382070cf615e404c802102be210426985b307f6014c00f8121018612e4138879f0bda1e0c4d2401f80460c840568115003e066447d800903c617aa029c1b7008e02640958069029a0db2020c023002e00a40db804706420c64642812b199e2104056805280530004651884a804f037406c8321008e00a200bc01701ba0c84000884b01260104013830513fa2dcc424808d108213dc2eb8b29040204aa013c0930082005c06e80c3064202c46478263045a2ca401340b1804613442578321040e19ec058884107f627d4046879f10921e0c5098b7281630c8427b85d7121e10cc2298b9c8127005c06c800903ee0c8406e80011096328c0238b73109202340494027802e036419087810012009c0d5890e804f005c06e8321008204ac013804106422dcc27b8849009b023442040278642010409580170186078c64780230cf6134427b884107f627d43cf87830221005e1848017009a07dc0fd8061064202c44148101033e331c4fe8027024902c609f80de802f013464781f700460c84064891913fa20f408080d30cce16042bf851709a212540c881df02322734620880d002e02c429587bb158221da069c321009a)))) (q (q (ReplayFast.packedGroup 6 0x123413985b50049013e4208007107e00344108049000a10ec21e838b0d0e0c9441d8917105a0c442df82b7004a119404a8b77068a333c1a9813d043620a2012c433086a0fe449083e514f215e40124005800e20fc00688210d0e0c9441d8841122e20b41888001109600144248a5f0bee25ac41e803d034e01ac1918331009e317c03a833906da32a42938bb3000603aa035c11d0d81013e0d38331065e317c03a843f05c2078201ec5bf07421afc3068245006f1f340df4005800e20fc000884b10820cdc002862b0cb60a5435f400590820cdc003883f001a20843438325122e000442581a706ea0db41918331065e317c1708433195210fc1038bb304de001410440079082001c2e88037007a212c639807b02420cc41978b9500e900f619b85d1128e0c7c41d80bd105a0c440d886a7007a013c1fc8a790fae220c3a78b63107a01ac3e08cf1107101ae19b85d105aa04b432d85e5040a0d64035403d8d4e0cdc2e88947063e20ec18881b1104202f417680a5033a210c41e837505c60dec0e240379082001c2e883b1128e0c7c41d80bd105a0c440d888210c76137c28a806d10860bb433e807710961a2401e80c3019604cc264852907f229e43e787d50fa2222c3dd881700fa00dc0418c550fed00f634481ed0cfa137c03c838106f60e0c04782c305f219c4172809b0e1200f204dc5b50a2a137c43c87c31116261c5468cf103de1a82047c6890a2a137c3a3874d111625dc3dd807d006e314c3fb40798d1219f428a855f0e8e1d2c3a4888b0f06205c03e803714f2225c4f1407798e6065c16f848d0cba196c2f685e50c1a221c0df88390fae00e43a7843f0a8e03bc36080c3013501b618880cf092a016402b884b105231cc18a883d0d1e0b8c06382d907aa09da01ecc53006707b433e82f90abe0b941c08383159e2ae45f64007909201b4194882d007a0c44003883b16c207b41958821108201e463380770066212a03cc079011e212a03bc1ed18ce212c03b84df09aa049442140338af216e40f6867d0e8e1f3c39581bf0c2a00cc08f860d0552027204dc3650abd023e41c85090a2a147c0908829165a01c403981b3142d01de2dc85f70f86222c43c8a65013500f60368329105a0cac4108311000e20ec4248841163a00f442582ed108609ec26a84950cfe033c2df80450242142403d852906620cd43ac80750f461e6c03b874f10f2261c10f8a65094a20a407383e5107a10d41c7808f0755026e34e868d035101ee1d282ac808b17dc2df849509aa01143a3879b10ce257c1ff866b05ca1da45f589ce808b145443c87c3111629940c781a8807b01b41958821000e20ec4208b1d0136033c4248329105a16fc33c831107621a242fb803d09aa0b2c41481b3008a14a429b837106ea1424232869d1006203c4058799030e1b843d289f5014e193c0408a7a808b125434485f70596135406785bf0cf21d64134879b11621c1c3e08803130e205c5668ae70d3a1ad43588c550a1e0e0c3088adb00f500f634480cf0cf2011429784d907020e0c3668a7b09761e6c3cf88b111161e9440b869d031e146401e409b86520cac176884280db001c41d88410d0e2c7404d88430d0e175c41685af109217dc03c849510960284036883c814315e40f6867d0d1e0b8c37a87470f9e315c5ad860d10421afc1b2891305fa06d40248ba281371a1c58e88410af2001c41d85d7105a07b433e85af109217dc03c884b024a1454036883d0d1e0b8c34e88031012220c45287c5159a0bec5b6406d871e01b40fa83590c1a221c41c407983da20bc03c40079092210404d85af163a175c41685f7000e02844258689017e32e441c880303921a7428f8828814315e442485f7063e0e5447c894d00b61b044c08a4100c60d1428a85290a8e208406c86a509be20f4406868f0f762d4444e8b2c800f212404d85d7105a0c7c42182070142212c1ca88f915d21b0418382a102fa01d41058225000e001421d843d01d20fdc1bb8c5f0751028618f80bf19061f6441c82a70392072c414883d0a3e04dc068409b863e1a1a011c00d107e0c7c20584e1005607fc09784c509921a1c425833306d6038c11e868912a202141f08307008e0d0414082a116f219645f48022810b0fa418f839114060eb41a383e306da0d1428480c5167607242f68527055d01fe1b28821006a13842e083e908160bbc18b867900fe15e40ff88bb01e2210c0ec808b053a132404d80c30abe1d1c43c87c301ed01fe1b2882103fa0214045807f05460a7c110408b8d0a00ac54c4085862e00d427085c107d2102c4218405092a033c10e8b3f03c602d405782f30e8e21e43e184a50a3a0bd203fc2ef06ca00d427085c104220fa413383f9149201fc03b8a4f00e901fe3b7877110fe21e43e18987020224a4254866f014203da020c02b065220b406688290656208418f883b0d061a14188808d1092102c63981a100820f44489839907aa01fc135820f05361014658865b18ba08241c5808b04a2056203fc315105a208401a883b081607fc0f888bb041a03c441c884303a200e409a816504a610fa020c2d916a607c441c402b811a2124205802b105a02f42e9803101b60e1c13c804110760e545e8402b810a00ac410807f019220a2042c5c1011a212426e851507d2212c05b868910762ad433c834500ba) (q (ReplayFast.packedGroup 6 0x1844168325000a00ac34385af03fa07340038849108620f401c80130a3e20e40e48828801f0014205883b07d2006441f832b005606e434385af004a21242fb8037045a20b401e8007107a003c3a487c50b220aec41c8017109625b40a280c31642085449a40178d0e16bc00283e905a609ec01f8b3b09a6210c0978323002d00fe284851f06e220a419889a91131003e2fb81b907d2202401f884b05a609ec35185090a1e14741b8836d0a520c8c1988465108601d42698091001e0afc095403f902e202433c837b13c61a74294850906e1001e41688490bee06e40a3883905761f1440487e70d3a062c2848006807b17dc1f486670d121a3c0ab884b107a1f141c787e70d7e0f8430682a70c9100de42485f703720cac20581ff047a26443e087c5101200dc344868f109620f41c786c107c20cc44ff40378cfa15e42fb832b006e20f417188a5092a210c0978028806f051c152883910520d5447140259076006441f832b000a00ac34381b907d202f40fe882d004a00dc0a381c702ee212c41c834510521a24167402590761a1c0fe80bd105a07b433e8579000a102c0ff85af07d220f434782e3004a210c09784c91096030c01f837b16420d143a3874b0ea61f0c37a8b0b0f0625042c480c11192125c0df85df038217fc43b40258cfa046a00cc00507d2102c1d880011096009400c883d16ea1a3c1718367007a212402181ff025e210c24a84d300d22f2c416404383fa0b640a5829f053500f61b3868f013e1c44407876505a220b4116832d0d0d006601280050002212c1f48037109216f42fb8019108600e401e85090a3e14a41b881ad10510066000884b076200142058323025e016c0b086bd03fe0e8411f8235034e1a1c1ba801908aa0d4c21f8369105100f601c851f105206b401c851f10521474287850909a617dc2de83e906da119400782b5015a080c41c8ccf0566193c4d887e50cce1f0c0ab400f8cfe17dc2de878d0f261e643ba887b0526108c0ab8591001e2bfa01cc4d3092a0fa425282e7100100de002840b006e14a4191833110861014081849509a609ac1a381b7072e0db43cd850917bd00de36083a1124a069c0514025800a000442583e90816023428a84dd1092002c004852905821af42d981ff0af219f430684c510860fec24a8be10b2d002e046884909ba14541f4883d16ea1a3c08c8ab5092a20b442185d3195d0026000884b00161194046884909ba14541f480ed004a26bc3ae87b5118a15644148181001220e430089f906060b64188830f06ca27b44164009839e0d7405d8009015601940894025868a0d4c66780ab10520b5c02f81ab039e02ec43280988017137428a83e901da06542ab8c3d16ea0d4c66787b50cd2126424b882910f2222c08b81cf0176260c37f8009001602e200cc63b0002212c1b280ed000a0c44187882d14be0b444b5875d0ec220f444587a507421a944f9864f0a12069c003c46506d90016003883f0002212c420800d104200142d78683163a175c2e8882d14be21242fb802500e2006401c883d007a20ec01b860d0d7e0d9418982d10cd6085a01ec16d01ea2b940f188430c1a19ec3e68c56807300143418007107e00040068821163a21042e885d7105a297c01280710032012442485f70b5e212c347809f06921c445ab89b107ca20ec407860d08ca1d9435f8ca906ca1aa40ed402590920004425802500ea00e441e8349121220ea01cc9250d821afc0bc8063068500962fb800110962dbc637883b069200e200cc007107e2dd4003883f001a2084000884b1082333c1a98829033e02ec0e78cc70012010c0954005800e20fc00688210002212c4208687122e0c44192882d1076001428a801900e201cc5b780251092297c2fb896b007300f441e402584b2040c4a1883c8033001c41f80050a2a00344108687064a20ec4208917105a0c44000884b003220f45ba83671286077c407876505a20f1c42482a704ed0066003883f001a208434383251076210448b882d0622000442580250d7a1b04603860d124a012401c848d041e10cc21a81bf040e00640ad87d68073001c41f80011096009436089250d7a183400688210d0e0c9441d8c071082245c41683111092297c2df85f7076a19241a28ccf06a61f8c414887f1106067c02f80bb039e2e041048009198e087449081230ffe0542012c007107e001428a800d10421a1c192883b1082245c416800110960094035804900720d9435d804f109217dc0368ccf06a620a40cf80bb039e00246638a450406140421f406d8d4a2234168404f80de123404b84350cb6116c162860a807320ec35f860d009e0cec1a183450a0a01b421f85f70c02212401c8838809f1834037883b105a03fc027833d0a0a10fc1bb8481085210d42da822507ca00e41158838809f0d1403685ed0bee18044248839091a013a036c82d0d4a200c40588830f4a06fc16c884914be16fc324406b8a52145441d882d124a01d435f854b02f21524306884306860cf421f867f09a203fc1a2806b0d4a200c3cc8883175206fc17f406b8bda17dc3008849107211fc027c2650cb90096003883f0002212c012892500ea1afc0bc8c96804b10f40028007107e0004425806f06ee00942f685f71092189404b40259082001c41f800d1042012434383251076245c416804f1092) (ReplayFast.packedGroup 6 0x1a242fb88010d3a19b40b38808801f001c41084e10006212c344849507f607f440088488017000c4258001107e0024003882109c20c443428329063e1a0c416883b006a003c43f87990022005c232800d0e121cac3b88a4907f200644218759001622ec2948849033a0dd200cc03509c2099c26481ed018603540198081021500362e084e107d221e43e189870019005e01a85c109c20fa431e84230ee221e43e189870201004601a85c109c20fa4284851d0a3e20a40d9836d08ca108c3b888790f86261c0808ad905e9003e01a85c109c20fa43b7800f0846142428f8465105206cc1b6400f8b8213841f4878d0f82035c006c10109490026003882109c2000c4258689000220fc0188515011a00ac416884906221a1418f80cd0b82017441d8829107219e403f805916a60b544218181035e006c41e837b021e00ec38387c1100600b2003c0031096000441f8007065600ac0074007908213dc0024003800620840048849000e003c27b804c800700440018005008200344218003000a0044004884906461384360891303760e741ba850908ca04bc1fc85bd07d217dc193400d8006001400880091092003441d801706220ca441684db011a005400c40178006004400b800d1076001426d800910921a1c020822d002a20b428d80198e8e002a00bc00d1076000c00284db001221245be80150f350036001800500220024424831f072a1a1c18388f90bee078c0e1824a80070044006883b072a1b04008800d10760c7c07680031532322442088430012212426780150ee20e543cd8017105a00d452483fb052e0a0c1f485bd084611a423985f706c60cc418d82d303ce0a9c4d480711072095c15d81d70096014c3e587c9016a02cc41e873d0dbe09d4552401784fe0574360400d80062a644218c891082133c076800910920bbc00a8747001a050428d401587d2125443c87c3056a129413a8157002702d4057851d15fd00360018a99108632244208009109200345be879b0f860522006c01100062a6442180cf0cfe004c6448841099e0024424800d001620b2006c22d06521b0412d833101a5002e1f485bd0cfe033c24a8035167e02d405780b3105206cc005878d0f2e1e4c3cc86e10eea21ec25b810b0846055c0b184730cde20da005c3e9092a1294284851d05ea1f043e487990eee12dc211852908ca0dca001c4cf001621042758843092a003458e80031076005c1fc88670f36222c00c867f01da002442480e10bee005428a8bd2803320ec0048849105a146c022401790762c740088009109217dc00b83110652011441640178a2a19fc0678011043a078c4aa85150eb22d743cd818111160b4c35240039086125400880ed0012212418f8395168a1b04054817d060e09ec47c894d0bee079c1bb826101d22a4c12a83450872000c3ca83f7105202240d08152801b002c42084eb1086004407680090cf600340708579002a20ec0438395012623e45a2822502fa007a00ac0110652125402b8829029e0a941a2883d03be1a3c17186f8801b210c33d8011001220b4006860d00c6005441d851b019e07b402b8829002e20f41c7835b071a0cfc360850506ed005e004884905c60be43a5878318ad005618f8395012600541bb843d044a2dbc183401582fa2ba2006c82d1086125400881f5107a003418b80cf05c61a3c063401386ca0e3c63b82f6801b23e441d40098012001c41080150012001c4108005081620b4009868703fa00340ff883f008231cc09783ad108602c414740138012001c41080050026002e02080108013005c4208009107e00840128019002e002441f8685095e0e1c005882d05b631cc023400b804a005c25783871082002441f800b07f619ec1f48821099e22ec5c6883b02aa02c429481f90759009600b88410012009441f4019802e2104004883f00322084012c04106310066004883f072a20ec1c7883d05c61a3c1b280171082002c26780190043022c42140198af212540728236802f1a14004883f001615e426784eb02761744644884310421254639801702e6123432e865b00321b041b28395071e20ec41e868f05c6008411b80e110590086108851b050d00662f6806f10861aec1bb83e107b601540d7834506b220a4010883c802f002441f800b05aa0b7c4a882db1072244c41686010d821afc0be860d168a221c41d400b83fa31cc136828904f100263428019002e0024202826a80131a1400b88410032210c267867b0af20fec2d9800d104212541f483190016145400482ab0949005e09d8016803313bc00bc00d1041004e3428821002620b400ac00d017a20fa009c00508160054410800d002620fa00ac20f04d6044435e4013863e20ec002840b104207fc45d812f10850046006883e801f0c64003c00f000a001c41f800110960044005839f12620022008c00f000e20fc008882d064a1a1c2d7800507d2102c00981ff0af2263c421867b092a134c1fd8a4b02d600bc6718ceb002a1e343e080f6802700044258011064a1a1c2d7800503fa0734145884914be210c0db85f7092a134c01c850906da1194048864f02561f9405686d8800f003c1928687000a102c030802b0372001c1ca88f9016204c2003c00f000a102c192802b00c2042434385af10961a2400381ff047a263c16f8843020e134c04240078d12))) (q (ReplayFast.packedGroup 4 0xc4258001107e00344168009001e212405e808b10861254003805105b6002c41084e1081604fc15281b301be20f41f08345165a0d9430080111076049c0b587c11321004624a84e107d21a2417189ad046e2cbc3a3853510f2306c00982b4801f0034416800b0006212c000883f0012001c41084e107d2102c34485f701e620a4152883d0052049c11686870116093c421821d002a033c0f1874716410036001884b000220fc0048007104213841f486890b8200d400786810116093c42187f5001a142428f88290366004442480150f9e1dc440a89a308460074232860d11720dca008c0090006212c000883f001a147c41481b30a1e1474284800f0116210c340800b000e20840bb883d00220f8c1f0835f00fe20ec1c9834b06e6009c32e40118b820fa415382d51072324c30081d70b221f2c3e4873d0dbe097415a8249048e02d456d400d8006212c000883f001e022c4218009049e1a040038821006a170400584e107d21a2400b800d003211943958771109229241fd819d043a078c00882a705aa08a40eb8838802319741f185ed068a2cea007c007104200d42e082110016000c4258001107e002427086870022005c00684650e121dc452483f9001e210c03384c901860064424895103fa008c41d851b00fe3044085401987d2) (q (ReplayFast.packedGroup 2 0x24420800509d63224342884300b21034591883b068a17dc300884910720b540e48c7b026e20f2004c0071042000c4258001107e102c004800b001a20b40078849017a174c16d80510116093c42180111052087c3c6887f0026049c12f821d019e011c0f1836505e5004e3cc849509c22df40b5883a8023) (ReplayFast.packedGroup 0 0x1884b000220fc34480071042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1565726 : (runProg 6 (evenMask 217) (s1565726,get4 s1565726 0) p1565726).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h26 h60 h64 h90 h122 h123 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u124 := (R (R (R Z4031 u26 26) u60 60) u90 90)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u42 := (R (R (R Z4025 u26 26) u90 90) u106 106)
  have u50 := (R (R (R Z4028 u26 26) u90 90) u114 114)
  have u62 := (R (R (R Z4032 u26 26) u90 90) u126 126)
  have good : Claims4 f s1565726 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3868,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z954,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u62 (R u50 Z2771 50) 62)⟩,⟨(R u7 Z342 7),Z1129,Z2050,(R u124 (R u122 Z3092 122) 124)⟩,⟨Z564,Z1373,(R u101 Z2304 101),Z3424⟩,⟨Z758,Z1571,(R u57 Z2503 57),Z3666⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3942 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,Z982,Z1843,(R Z2832 u39 39)⟩,⟨(R u1 Z395 1),(R u71 Z1174 71),(R u42 Z2128 42),(R (R u62 (R Z3181 u58 58) 62) u64 64)⟩,⟨Z593,Z1428,Z2359,Z3500⟩,⟨Z787,Z1594,Z2630,Z3722⟩⟩,⟨⟨⟨Z181,(R (R Z4022 u26 26) u90 90),Z181,Z181⟩,Z1021,Z1905,Z2866⟩,⟨(R (R Z491 u90 90) u106 106),Z1209,Z2205,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨Z675,(R (R Z1498 u89 89) u125 125),Z2414,Z3550⟩,⟨(R u1 Z817 1),Z1618,(R u50 Z2663 50),Z3775⟩⟩,⟨⟨⟨Z288,Z4146,Z288,Z288⟩,Z1102,(R u101 Z1940 101),(R u57 Z2920 57)⟩,⟨Z531,Z1233,(R u42 Z2238 42),Z3339⟩,⟨(R u7 Z713 7),(R (R Z1551 u90 90) u126 126),Z2463,Z3617⟩,⟨(R (R Z915 u90 90) u114 114),(R Z1657 u128 128),(R u37 Z2719 37),Z3825⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3876,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R Z964 u67 67),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R Z2800 u114 114) u126 126)⟩,⟨(R u71 Z361 71),(R u7 Z1143 7),Z2054,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z570,(R (R Z1390 u89 89) u123 123),Z2329,Z3433⟩,⟨Z768,Z1580,(R (R u50 Z2562 50) u58 58),Z3690⟩⟩,⟨⟨⟨Z87,(R (R Z3962 u26 26) u90 90),Z87,Z87⟩,Z993,Z1862,Z2839⟩,⟨(R u65 Z424 65),Z1184,(R (R u42 Z2141 42) u58 58),Z3225⟩,⟨Z597,(R u124 Z1438 124),Z2382,Z3508⟩,⟨Z794,Z1600,(R (R Z2644 u113 113) u123 123),Z3750⟩⟩,⟨⟨⟨Z185,(R (R Z4030 u26 26) u90 90),Z185,Z185⟩,Z1032,(R u37 Z1909 37),(R Z2881 u64 64)⟩,⟨Z497,Z1215,(R (R Z2220 u105 105) u123 123),Z3319⟩,⟨Z684,(R u62 Z1504 62),Z2424,Z3575⟩,⟨Z833,(R Z1629 u64 64),Z2680,Z3782⟩⟩,⟨⟨(R Z298 u69 69),Z1107,Z2023,(R u57 Z2924 57)⟩,⟨(R Z541 u67 67),(R u57 Z1253 57),Z2256,Z3373⟩,⟨(R u7 Z722 7),Z1555,Z2472,Z3644⟩,⟨Z922,(R u50 (R u42 Z1726 42) 50),(R u101 Z2742 101),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3880,(R u1 Z41 1),(R u1 Z41 1)⟩,Z970,Z1829,Z2808⟩,⟨(R u71 Z367 71),(R u7 Z1149 7),(R Z2058 u103 103),(R u57 Z3116 57)⟩,⟨Z574,Z1394,(R u62 Z2339 62),Z3439⟩,⟨Z774,Z1584,(R (R u50 Z2567 50) u58 58),Z3710⟩⟩,⟨⟨⟨Z157,Z3991,Z157,Z157⟩,Z999,Z1868,(R Z2853 u103 103)⟩,⟨(R u42 Z447 42),Z1195,Z2188,(R Z3232 u64 64)⟩,⟨Z609,Z1469,Z2389,Z3514⟩,⟨Z799,Z1606,(R u50 Z2648 50),Z3757⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4046,(R Z189 u67 67),(R Z189 u67 67)⟩,Z1054,(R u37 Z1915 37),Z2888⟩,⟨Z509,Z1221,(R u42 Z2224 42),Z3324⟩,⟨Z699,(R u62 Z1515 62),(R Z2434 u103 103),Z3589⟩,⟨Z864,Z1633,(R u124 Z2690 124),Z3787⟩⟩,⟨⟨(R u71 Z321 71),Z1115,Z2029,(R u57 Z2928 57)⟩,⟨Z548,Z1349,(R u124 Z2266 124),Z3385⟩,⟨(R u71 Z739 71),Z1559,(R Z2484 u128 128),Z3653⟩,⟨Z935,Z1751,(R u62 Z2755 62),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3884,(R u65 Z63 65),(R u65 Z63 65)⟩,Z974,Z1836,Z2817⟩,⟨Z386,(R u71 Z1167 71),(R u57 (R u42 Z2074 42) 57),(R u62 Z3168 62)⟩,⟨Z579,Z1411,(R u62 Z2343 62),Z3458⟩,⟨Z778,Z1589,Z2616,Z3716⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R Z3999 u26 26) u90 90),(R Z164 u3 3),(R Z164 u3 3)⟩,Z1017,(R u101 Z1891 101),(R Z2858 u103 103)⟩,⟨(R Z461 u26 26),Z1201,Z2194,(R Z3236 u64 64)⟩,⟨Z631,(R Z1494 u89 89),(R Z2406 u39 39),Z3528⟩,⟨Z803,Z1611,Z2654,Z3761⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4110,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1075 u69 69),(R u101 Z1936 101),(R Z2909 u128 128)⟩,⟨Z522,Z1225,Z2230,Z3331⟩,⟨Z704,Z1528,(R Z2458 u64 64),Z3613⟩,⟨(R u50 Z880 50),Z1653,(R Z2696 u114 114),Z3801⟩⟩,⟨⟨(R u7 Z338 7),Z1125,(R Z2034 u39 39),(R u57 Z3012 57)⟩,⟨Z557,Z1365,(R Z2271 u106 106),Z3399⟩,⟨(R u71 Z746 71),Z1565,(R u57 (R u50 Z2490 50) 57),Z3660⟩,⟨Z947,Z1765,(R u50 Z2766 50),Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,Z956,Z1799,(R u50 Z2772 50)⟩,⟨(R u7 Z343 7),(R u7 Z1135 7),Z2051,(R u124 (R u122 Z3093 122) 124)⟩,⟨Z567,Z1375,(R u101 Z2311 101),Z3427⟩,⟨Z761,Z1572,(R u50 Z2548 50),Z3668⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3943,(R u65 Z69 65),(R u65 Z69 65)⟩,Z984,Z1844,Z2833⟩,⟨(R u1 Z401 1),(R u71 Z1175 71),(R u42 Z2135 42),(R u62 (R Z3183 u58 58) 62)⟩,⟨Z594,(R u124 Z1429 124),Z2370,Z3501⟩,⟨Z788,Z1595,Z2639,Z3724⟩⟩,⟨⟨⟨Z182,(R (R Z4026 u26 26) u90 90),Z182,Z182⟩,Z1022,(R u37 Z1906 37),Z2869⟩,⟨Z493,Z1210,Z2214,(R (R Z3262 u123 123) u128 128)⟩,⟨Z678,(R (R Z1499 u89 89) u125 125),Z2415,Z3559⟩,⟨(R u1 Z825 1),Z1620,Z2666,Z3776⟩⟩,⟨⟨⟨Z289,Z4158,Z289,Z289⟩,Z1103,Z1957,(R u57 Z2921 57)⟩,⟨Z535,(R u57 Z1248 57),Z2241,Z3351⟩,⟨(R u7 Z714 7),(R (R Z1552 u90 90) u126 126),Z2466,Z3618⟩,⟨Z917,(R Z1658 u128 128),Z2722,Z3826⟩⟩⟩,⟨⟨⟨⟨Z35,Z3877,Z35,Z35⟩,(R Z966 u67 67),Z1818,(R (R Z2804 u114 114) u126 126)⟩,⟨(R u71 Z364 71),(R u7 Z1145 7),Z2055,(R u62 (R u57 Z3110 57) 62)⟩,⟨Z571,(R (R Z1391 u89 89) u123 123),(R u42 Z2330 42),Z3434⟩,⟨Z770,Z1581,(R (R u50 Z2563 50) u58 58),Z3696⟩⟩,⟨⟨⟨Z141,Z3972,Z141,Z141⟩,Z994,Z1865,Z2841⟩,⟨(R (R Z436 u89 89) u105 105),Z1187,(R (R u42 Z2142 42) u58 58),Z3229⟩,⟨Z598,(R u124 Z1439 124),Z2383,Z3509⟩,⟨Z795,Z1603,(R Z2645 u123 123),Z3752⟩⟩,⟨⟨⟨Z186,(R (R Z4033 u26 26) u90 90),Z186,Z186⟩,(R Z1044 u5 5),(R u37 Z1910 37),(R Z2883 u64 64)⟩,⟨Z499,Z1217,(R Z2221 u123 123),Z3321⟩,⟨Z685,Z1508,Z2427,Z3577⟩,⟨(R u65 Z840 65),(R Z1630 u64 64),(R u124 Z2681 124),Z3783⟩⟩,⟨⟨(R u7 Z305 7),Z1108,Z2025,(R u57 Z2925 57)⟩,⟨(R Z545 u67 67),(R u57 Z1254 57),(R u124 Z2257 124),Z3380⟩,⟨(R u7 Z723 7),Z1556,Z2479,Z3645⟩,⟨Z924,(R u42 Z1727 42),(R (R Z2748 u113 113) u125 125),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,Z971,Z1830,Z2811⟩,⟨(R u71 Z368 71),(R u71 Z1161 71),(R Z2059 u103 103),(R u57 Z3117 57)⟩,⟨Z575,Z1399,(R u42 Z2340 42),Z3443⟩,⟨Z775,Z1585,Z2594,Z3712⟩⟩,⟨⟨⟨Z158,Z3992,Z158,Z158⟩,Z1000,Z1869,(R Z2855 u103 103)⟩,⟨(R u42 Z453 42),Z1197,Z2191,(R Z3233 u64 64)⟩,⟨(R Z620 u5 5),Z1470,Z2392,Z3515⟩,⟨Z800,Z1607,(R u50 Z2650 50),Z3758⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4049,(R Z190 u67 67),(R Z190 u67 67)⟩,Z1056,(R u101 Z1932 101),(R Z2906 u128 128)⟩,⟨(R Z514 u3 3),Z1222,(R u42 Z2225 42),Z3325⟩,⟨Z700,(R u62 Z1516 62),Z2435,Z3591⟩,⟨(R u50 Z868 50),Z1634,(R u124 Z2691 124),Z3789⟩⟩,⟨⟨(R u71 Z330 71),Z1120,Z2030,(R (R u57 Z2929 57) u58 58)⟩,⟨Z549,Z1362,Z2267,Z3386⟩,⟨(R u71 Z740 71),Z1560,(R Z2485 u128 128),Z3654⟩,⟨(R Z938 u3 3),(R (R (R Z1759 u97 97) u106 106) u114 114),(R u62 (R u50 Z2758 50) 62),Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,Z975,Z1839,Z2821⟩,⟨Z387,(R u71 Z1169 71),(R u57 Z2076 57),(R u62 Z3178 62)⟩,⟨Z580,Z1425,(R u62 Z2345 62),Z3469⟩,⟨Z780,Z1590,Z2618,Z3718⟩⟩,⟨⟨⟨Z178,(R (R Z4017 u26 26) u90 90),Z178,Z178⟩,Z1018,(R u101 Z1892 101),Z2859⟩,⟨Z467,Z1202,Z2195,Z3257⟩,⟨Z635,(R (R Z1495 u89 89) u125 125),(R Z2408 u39 39),Z3531⟩,⟨Z804,Z1612,Z2657,Z3762⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4113,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1076,(R u101 Z1937 101),(R Z2910 u128 128)⟩,⟨Z523,Z1226,Z2232,Z3333⟩,⟨Z705,Z1529,(R Z2460 u64 64),Z3614⟩,⟨(R Z885 u26 26),(R Z1654 u128 128),(R u37 Z2703 37),Z3820⟩⟩,⟨⟨(R u7 Z339 7),Z1126,(R Z2035 u39 39),(R u57 Z3013 57)⟩,⟨Z558,Z1366,(R u37 Z2278 37),Z3413⟩,⟨(R u71 Z748 71),Z1566,(R u57 (R u50 Z2493 50) 57),Z3661⟩,⟨Z948,Z1773,(R u62 Z2767 62),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,Z958,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2783⟩,⟨(R u7 Z344 7),(R u7 Z1137 7),Z2052,(R u124 (R u122 Z3094 122) 124)⟩,⟨Z568,Z1384,(R u101 Z2317 101),Z3430⟩,⟨Z764,Z1574,(R u50 Z2554 50),Z3670⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3955,(R u65 Z70 65),(R u65 Z70 65)⟩,Z991,Z1846,Z2834⟩,⟨(R u65 Z415 65),Z1177,(R (R u42 Z2138 42) u58 58),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨Z595,(R u124 Z1430 124),(R (R Z2376 u106 106) u126 126),Z3505⟩,⟨Z790,Z1597,(R (R Z2641 u113 113) u123 123),Z3733⟩⟩,⟨⟨⟨Z183,(R (R Z4027 u26 26) u90 90),Z183,Z183⟩,Z1025,(R u37 Z1907 37),Z2875⟩,⟨Z494,Z1212,(R (R Z2217 u105 105) u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨Z679,Z1500,Z2418,Z3572⟩,⟨(R u1 Z827 1),Z1623,(R u124 Z2678 124),Z3778⟩⟩,⟨⟨⟨Z290,Z4161,Z290,Z290⟩,Z1104,Z2011,(R u57 Z2922 57)⟩,⟨Z538,(R u57 Z1250 57),Z2254,Z3353⟩,⟨(R u7 Z719 7),Z1553,Z2468,Z3619⟩,⟨Z919,Z1712,(R u101 Z2729 101),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3878,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z968 u67 67),Z1819,Z2806⟩,⟨(R u71 Z365 71),(R u7 Z1146 7),Z2056,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z572,(R Z1392 u123 123),(R u62 Z2332 62),Z3436⟩,⟨Z771,Z1582,(R (R u50 Z2565 50) u58 58),Z3707⟩⟩,⟨⟨⟨Z155,(R (R Z3981 u26 26) u90 90),Z155,Z155⟩,Z995,Z1866,Z2843⟩,⟨Z440,Z1191,(R (R u42 Z2143 42) u58 58),Z3230⟩,⟨Z602,(R u124 Z1440 124),Z2385,Z3510⟩,⟨Z797,Z1604,(R (R Z2646 u113 113) u123 123),Z3754⟩⟩,⟨⟨⟨Z187,Z4042,Z187,Z187⟩,(R Z1046 u5 5),(R u37 Z1911 37),(R Z2884 u64 64)⟩,⟨Z500,Z1219,(R (R Z2222 u105 105) u123 123),Z3322⟩,⟨Z696,(R u62 Z1509 62),(R Z2430 u103 103),Z3578⟩,⟨(R u65 Z849 65),(R Z1631 u64 64),(R u124 Z2682 124),Z3784⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1109,Z2026,(R u57 Z2926 57)⟩,⟨Z546,(R Z1256 u26 26),Z2258,Z3382⟩,⟨(R u7 Z725 7),Z1557,(R Z2482 u128 128),Z3651⟩,⟨Z926,(R u50 (R u42 Z1729 42) 50),Z2753,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3882,(R u1 Z43 1),(R u1 Z43 1)⟩,Z972,Z1831,Z2813⟩,⟨(R u71 Z369 71),(R u71 Z1163 71),(R u57 (R u42 Z2067 42) 57),(R u57 Z3118 57)⟩,⟨Z576,Z1400,(R u62 (R u42 Z2341 42) 62),Z3446⟩,⟨Z776,Z1586,Z2601,Z3713⟩⟩,⟨⟨⟨Z161,Z3994,Z161,Z161⟩,Z1004,Z1870,(R Z2856 u103 103)⟩,⟨(R u42 Z455 42),Z1199,Z2192,(R Z3234 u64 64)⟩,⟨(R Z621 u5 5),Z1471,Z2394,Z3519⟩,⟨Z801,Z1608,(R u50 Z2651 50),Z3759⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4106,(R Z191 u67 67),(R Z191 u67 67)⟩,Z1058,(R u101 Z1933 101),(R Z2907 u128 128)⟩,⟨(R Z515 u3 3),Z1223,(R u42 Z2227 42),Z3327⟩,⟨Z701,(R u62 Z1520 62),Z2453,Z3601⟩,⟨(R u50 Z871 50),Z1637,Z2692,Z3791⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1121,Z2031,(R u57 Z3010 57)⟩,⟨Z551,Z1363,(R u124 Z2268 124),Z3388⟩,⟨(R u71 Z742 71),Z1562,(R Z2486 u128 128),Z3656⟩,⟨(R Z943 u3 3),(R (R (R Z1762 u97 97) u106 106) u114 114),(R u50 Z2760 50),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,Z976,Z1840,Z2824⟩,⟨(R u1 Z389 1),(R u71 Z1171 71),(R u57 Z2080 57),(R (R u62 (R Z3179 u58 58) 62) u64 64)⟩,⟨Z583,Z1426,(R u62 (R u42 Z2346 42) 62),Z3481⟩,⟨Z782,Z1591,Z2626,Z3719⟩⟩,⟨⟨⟨Z179,(R (R Z4018 u26 26) u90 90),Z179,Z179⟩,Z1019,(R u101 Z1901 101),Z2862⟩,⟨Z477,Z1203,Z2201,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨(R Z647 u69 69),(R (R Z1496 u89 89) u125 125),Z2409,Z3534⟩,⟨Z811,Z1614,(R u50 Z2659 50),Z3763⟩⟩,⟨⟨⟨Z285,Z4142,Z285,Z285⟩,Z1098,(R u101 Z1938 101),(R Z2911 u128 128)⟩,⟨Z525,Z1227,(R u42 Z2234 42),Z3335⟩,⟨(R u7 Z707 7),Z1534,(R Z2461 u64 64),Z3615⟩,⟨Z891,(R Z1655 u128 128),(R u37 Z2712 37),Z3823⟩⟩,⟨⟨(R u7 Z340 7),Z1127,Z2048,(R u57 Z3014 57)⟩,⟨Z560,Z1367,(R u37 Z2291 37),Z3417⟩,⟨(R u71 Z749 71),Z1568,(R u57 (R u50 Z2497 50) 57),Z3663⟩,⟨Z950,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u62 Z2768 62),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3875,(R u65 Z31 65),(R u65 Z31 65)⟩,Z961,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2795⟩,⟨Z360,(R u7 Z1139 7),Z2053,(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩,⟨Z569,(R (R Z1389 u89 89) u123 123),(R (R Z2325 u105 105) u125 125),Z3432⟩,⟨Z765,Z1579,(R u50 Z2560 50),Z3689⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3959,(R u65 Z71 65),(R u65 Z71 65)⟩,Z992,Z1853,Z2837⟩,⟨(R u65 Z418 65),Z1182,(R (R u42 Z2140 42) u58 58),Z3211⟩,⟨Z596,Z1437,(R (R Z2380 u106 106) u126 126),Z3506⟩,⟨Z791,Z1598,(R (R Z2642 u113 113) u123 123),Z3735⟩⟩,⟨⟨⟨Z184,(R (R Z4029 u26 26) u90 90),Z184,Z184⟩,Z1028,(R u37 Z1908 37),(R Z2880 u64 64)⟩,⟨Z496,Z1213,(R (R Z2219 u105 105) u123 123),Z3318⟩,⟨Z682,Z1503,Z2420,Z3574⟩,⟨(R u1 Z830 1),(R Z1628 u64 64),Z2679,Z3780⟩⟩,⟨⟨Z293,Z1106,Z2022,(R u57 Z2923 57)⟩,⟨(R Z540 u67 67),(R u57 Z1251 57),(R u124 Z2255 124),Z3372⟩,⟨(R u7 Z720 7),Z1554,Z2470,Z3620⟩,⟨Z921,(R u42 Z1723 42),(R u101 Z2736 101),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3879,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z969 u67 67),Z1824,Z2807⟩,⟨(R u71 Z366 71),(R u7 Z1148 7),Z2057,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z573,(R (R Z1393 u89 89) u123 123),(R u62 (R u42 Z2335 42) 62),Z3437⟩,⟨Z772,Z1583,(R (R u50 Z2566 50) u58 58),Z3708⟩⟩,⟨⟨⟨Z156,Z3987,Z156,Z156⟩,Z996,Z1867,Z2850⟩,⟨(R u42 Z444 42),Z1193,Z2170,Z3231⟩,⟨Z605,(R Z1441 u90 90),Z2388,Z3512⟩,⟨Z798,Z1605,Z2647,Z3756⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4045,(R Z188 u67 67),(R Z188 u67 67)⟩,Z1051,(R u37 Z1912 37),(R Z2885 u64 64)⟩,⟨Z503,Z1220,Z2223,Z3323⟩,⟨Z697,(R u62 Z1510 62),(R Z2432 u103 103),Z3579⟩,⟨(R (R Z859 u89 89) u113 113),(R Z1632 u64 64),Z2683,Z3786⟩⟩,⟨⟨(R u71 Z320 71),Z1112,Z2028,(R u57 Z2927 57)⟩,⟨Z547,Z1341,(R u124 Z2259 124),Z3384⟩,⟨(R u71 Z736 71),Z1558,Z2483,Z3652⟩,⟨Z932,(R u50 (R u42 Z1732 42) 50),(R u50 Z2754 50),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3883,(R u1 Z44 1),(R u1 Z44 1)⟩,Z973,Z1834,Z2815⟩,⟨(R u71 Z370 71),(R u71 Z1165 71),(R u57 (R u42 Z2070 42) 57),(R u62 Z3167 62)⟩,⟨Z577,Z1402,(R u42 Z2342 42),Z3452⟩,⟨Z777,Z1588,Z2615,Z3715⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3995,(R Z163 u3 3),(R Z163 u3 3)⟩,Z1013,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R Z2857 u103 103)⟩,⟨(R u42 Z458 42),Z1200,Z2193,(R Z3235 u64 64)⟩,⟨Z628,Z1487,Z2401,Z3527⟩,⟨Z802,Z1609,Z2653,Z3760⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4109,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1072 u69 69),(R u101 Z1934 101),Z2908⟩,⟨(R Z519 u3 3),Z1224,Z2228,Z3328⟩,⟨Z702,(R Z1521 u26 26),(R Z2456 u64 64),Z3610⟩,⟨(R u50 Z877 50),Z1643,(R u124 Z2693 124),Z3792⟩⟩,⟨⟨Z334,Z1123,(R Z2033 u39 39),(R u57 Z3011 57)⟩,⟨Z552,Z1364,(R u124 Z2269 124),Z3390⟩,⟨(R u71 Z745 71),Z1563,(R Z2487 u128 128),Z3658⟩,⟨Z945,(R (R (R Z1763 u97 97) u106 106) u114 114),(R u62 (R u50 Z2764 50) 62),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3940,(R u65 Z66 65),(R u65 Z66 65)⟩,Z980,Z1842,(R Z2829 u39 39)⟩,⟨(R u1 Z392 1),(R u71 Z1172 71),(R u42 Z2126 42),(R (R u62 (R Z3180 u58 58) 62) u64 64)⟩,⟨Z586,(R u124 Z1427 124),(R u62 (R u42 Z2348 42) 62),Z3495⟩,⟨Z785,Z1592,Z2627,Z3721⟩⟩,⟨⟨⟨Z180,(R (R Z4019 u26 26) u90 90),Z180,Z180⟩,Z1020,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2863⟩,⟨(R (R Z490 u90 90) u106 106),Z1205,Z2203,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨Z652,(R Z1497 u125 125),Z2411,Z3545⟩,⟨(R u1 Z814 1),Z1617,(R u50 Z2660 50),Z3764⟩⟩,⟨⟨⟨Z287,Z4143,Z287,Z287⟩,Z1100,(R u101 Z1939 101),(R u57 Z2919 57)⟩,⟨Z529,Z1228,(R u42 Z2236 42),Z3337⟩,⟨(R u7 Z710 7),Z1540,Z2462,Z3616⟩,⟨Z902,(R Z1656 u128 128),(R u37 Z2716 37),Z3824⟩⟩,⟨⟨(R u7 Z341 7),Z1128,Z2049,(R u57 Z3015 57)⟩,⟨Z563,Z1372,Z2299,Z3420⟩,⟨(R u71 Z751 71),Z1569,(R u57 Z2499 57),Z3665⟩,⟨Z952,(R (R (R Z1788 u3 3) u33 33) u39 39),(R u62 (R u50 Z2770 50) 62),Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1565726 ok1565726)
