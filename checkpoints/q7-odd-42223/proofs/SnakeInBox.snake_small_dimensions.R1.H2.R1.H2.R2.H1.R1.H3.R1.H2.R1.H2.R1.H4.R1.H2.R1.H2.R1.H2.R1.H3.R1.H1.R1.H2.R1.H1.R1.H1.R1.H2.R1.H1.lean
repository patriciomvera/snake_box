import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2296178 : Store4 := (node (node (node (node (node (lf 17314234372) (lf 132504104607913) (lf 119311441764505) (lf 3522861)) (node (lf 15944596496389) (lf 68723839311931) (lf 140202699612375) (lf 3506535)) (node (lf 103914654638235) (lf 17114325167) (lf 138554371571884) (lf 2064508)) (node (lf 161631296618535) (lf 14027432133) (lf 8523751521) (lf 161631296618535))) (node (node (lf 110511187435657) (lf 11363464596172608782356) (lf 104576584825608357357961242) (lf 3408193)) (node (lf 1237015) (lf 106115557187765) (lf 1013430876934635680) (lf 3252619)) (node (lf 14966595743) (lf 869299194305118384) (lf 132507057660081) (lf 14966595743)) (node (lf 26941055131661) (lf 123709085556881) (lf 3416479) (lf 26941055131661))) (node (node (lf 112711552966797) (lf 1515577) (lf 123709890978005) (lf 3244363)) (node (lf 84628054252200188107194376) (lf 103915996946589) (lf 860201) (lf 94568469331996)) (node (lf 35736342732817) (lf 14228750533) (lf 8523849851) (lf 35736342732817)) (node (lf 4228243499) (lf 12544200349672429731908) (lf 3260687) (lf 4228243499))) (node (node (lf 10805715081) (lf 864792845361676440) (lf 8265136760400524181660) (lf 3539287)) (node (lf 50031738724379) (lf 69823216705567) (lf 62129722712109) (lf 1523770)) (node (lf 106113677861009) (lf 7969930299079227113608) (lf 139104060407996) (lf 106113677861009)) (node (lf 35737416572945) (lf 999917878962077846) (lf 3244315) (lf 35737416572945)))) (node (node (node (lf 78582687194285503361908741) (lf 8855234388183685070992) (lf 123709622493385) (lf 3375413)) (node (lf 46730922074117) (lf 33539064438813) (lf 1144036915530088606) (lf 3441003)) (node (lf 121506840682637) (lf 4362592317) (lf 69826438324271) (lf 121506840682637)) (node (lf 31338833174537) (lf 15906480325) (lf 8389533761) (lf 31338833174537))) (node (node (lf 109961364504713) (lf 103916265447573) (lf 122060556427418) (lf 3178821)) (node (lf 1252047977422446610) (lf 103916399665325) (lf 1603340847951675428) (lf 3375485)) (node (lf 12819095703) (lf 869298094524989600) (lf 1085498367650955440) (lf 12819095703)) (node (lf 90673421238057828838834188) (lf 132505178546321) (lf 3522821) (lf 90673421238057828838834188))) (node (node (lf 1302673) (lf 35737953443865) (lf 121510733455517) (lf 3178833)) (node (lf 88520954929289) (lf 7084401006900703232156) (lf 7584161865) (lf 131951865233436)) (node (lf 53330676293657) (lf 1638599) (lf 8523833403) (lf 53330676293657)) (node (lf 91277957943850287122169894) (lf 12544200349672429617172) (lf 3391763) (lf 91277957943850287122169894))) (node (node (lf 14027071633) (lf 94905178124558541550600218) (lf 69825498701911) (lf 3318163)) (node (lf 102815008792731) (lf 106115691405471) (lf 7584194637) (lf 138551351017536)) (node (lf 7084274890716363292816) (lf 8560262142083443753096) (lf 8523735135) (lf 7084274890716363292816)) (node (lf 97318524526761) (lf 1777753) (lf 3490077) (lf 97318524526761)))) (node (node (node (lf 22541666230281) (lf 3557187603) (lf 1008925627905638552) (lf 3506485)) (node (lf 46732801187861) (lf 68723839311925) (lf 123710025212121) (lf 3285391)) (node (lf 8117414157133615890572) (lf 4362575929) (lf 16108085422) (lf 8117414157133615890572)) (node (lf 101166882300040) (lf 8707854109071898083468) (lf 3162371) (lf 101166882300040))) (node (node (lf 24740957921293) (lf 12617949332) (lf 51133398294557) (lf 3227975)) (node (lf 117658348617879) (lf 139100906021037) (lf 7986536487) (lf 3473789)) (node (lf 18144022470681) (lf 46734143692805) (lf 974899) (lf 18144022470681)) (node (lf 129754184654988) (lf 5704933395) (lf 3227913) (lf 129754184654988))) (node (node (lf 1187857) (lf 12416622745) (lf 123709890928797) (lf 3424597)) (node (lf 7969822190145161576596) (lf 9298010295745849426076) (lf 132506789159081) (lf 1376296)) (node (lf 123705863954585) (lf 99135754527527676485877828) (lf 8389615709) (lf 123705863954585)) (node (lf 1450033) (lf 118761551593620) (lf 3227927) (lf 1450033))) (node (node (lf 82814444134824463330082835) (lf 104466222637210) (lf 69825364418591) (lf 3391845)) (node (lf 119857371906203) (lf 17114341567) (lf 8389500973) (lf 1736788)) (node (lf 24741763391493) (lf 1679437) (lf 140203773386943) (lf 24741763391493)) (node (lf 132503030849705) (lf 53332287348809) (lf 3408169) (lf 132503030849705)))) (node (node (node (lf 9740061028098951421956) (lf 31339638579221) (lf 1794139) (lf 3440955)) (node (lf 117110136316053) (lf 33538661785629) (lf 1013431976714764496) (lf 3424627)) (node (lf 4228112407) (lf 106115691421873) (lf 111225344864161882050265136) (lf 4228112407)) (node (lf 32438747504683) (lf 12396716473473078755344) (lf 3252619) (lf 32438747504683))) (node (node (lf 9887797121270329483268) (lf 12752191638) (lf 68725987057693) (lf 3457353)) (node (lf 84628054144109948558278664) (lf 139101174472885) (lf 1612353544764571686) (lf 3473791)) (node (lf 53330676293663) (lf 5704818693) (lf 1666398940255895602) (lf 53330676293663)) (node (lf 1433647) (lf 12470404365078758055954) (lf 3293453) (lf 1433647))) (node (node (lf 5435957257) (lf 106115288703145) (lf 139103053717709) (lf 3359063)) (node (lf 1269787) (lf 69823350956091) (lf 7315742763) (lf 1409068)) (node (lf 123705863938201) (lf 119311039013063) (lf 16980476124) (lf 123705863938201)) (node (lf 26941055115281) (lf 103367511432038939215151126) (lf 3424537) (lf 26941055115281))) (node (node (lf 46730922074131) (lf 1548349) (lf 123710025195679) (lf 3539301)) (node (lf 15944730714125) (lf 12819325087) (lf 139104396091565) (lf 138553498501216)) (node (lf 3557138469) (lf 7315497029) (lf 140203706269886) (lf 3557138469)) (node (lf 106114751766673) (lf 48933972287513) (lf 3375405) (lf 106114751766673))))) (node (node (node (node (lf 872488965) (lf 132503030800529) (lf 123709622509769) (lf 3359023)) (node (lf 29139004497941) (lf 33539064504365) (lf 140202699612319) (lf 3539303)) (node (lf 103914386186381) (lf 17114325151) (lf 1957999) (lf 2080894)) (node (lf 1384489) (lf 14832771277) (lf 8523751489) (lf 1384489))) (node (node (lf 110512261177481) (lf 11363446580124630417428) (lf 14967087323) (lf 3440961)) (node (lf 17044108140563) (lf 106115557187757) (lf 7315431461) (lf 3449251)) (node (lf 10671579287) (lf 869299194305118368) (lf 1085498367919587536) (lf 10671579287)) (node (lf 59926672416781) (lf 132505178579089) (lf 3449251) (lf 59926672416781))) (node (node (lf 112161729937549) (lf 35737953542185) (lf 139103322218715) (lf 3260747)) (node (lf 88520954929301) (lf 139100905971885) (lf 7584161865) (lf 98966515908636)) (node (lf 53330676293661) (lf 1630279) (lf 8389615675) (lf 53330676293661)) (node (lf 4228243495) (lf 12544200349672429731860) (lf 3293455) (lf 4228243495))) (node (node (lf 11879456905) (lf 1531963) (lf 9298154428528259072156) (lf 3359067)) (node (lf 32437673615379) (lf 11732696719070832476190) (lf 8389501035) (lf 138550948364346)) (node (lf 123705863905425) (lf 8560226109437932765320) (lf 2089087) (lf 123705863905425)) (node (lf 62126769446953) (lf 122060287959190) (lf 3277083) (lf 62126769446953)))) (node (node (node (lf 1122313) (lf 8855301943827497320592) (lf 123709622493337) (lf 3391797)) (node (lf 46732801155093) (lf 68723570860077) (lf 1843297) (lf 3506539)) (node (lf 121508719763613) (lf 4362592313) (lf 8523735087) (lf 121508719763613)) (node (lf 89464347826477860678582308) (lf 13758931085) (lf 8389402689) (lf 89464347826477860678582308))) (node (node (lf 109962438246537) (lf 103366442524820) (lf 1810525) (lf 3195205)) (node (lf 10671562903) (lf 103916399665309) (lf 195720049623076) (lf 3391869)) (node (lf 14966579351) (lf 1613893) (lf 1085497268139327664) (lf 14966579351)) (node (lf 90673421238059478307602444) (lf 132506252353681) (lf 3547567) (lf 90673421238059478307602444))) (node (node (lf 1433745) (lf 1405154423310975000) (lf 139103053766813) (lf 3342675)) (node (lf 88520954912905) (lf 9298023808194401697964) (lf 7584161833) (lf 1277980)) (node (lf 106113677910173) (lf 1753287) (lf 8255266875) (lf 106113677910173)) (node (lf 12819243183) (lf 120960776315076) (lf 3490067) (lf 12819243183))) (node (node (lf 14027202705) (lf 94905178115550791936065562) (lf 53332690001951) (lf 3490145)) (node (lf 120407194837147) (lf 140200686117051) (lf 7584194605) (lf 139650862661696)) (node (lf 8265006124671624773784) (lf 181426532859980) (lf 8523735103) (lf 8265006124671624773784)) (node (lf 106114751783085) (lf 53332287348821) (lf 3522845) (lf 106114751783085)))) (node (node (node (lf 40133852274697) (lf 3959840787) (lf 977398781112287384) (lf 3522869)) (node (lf 46732801122309) (lf 35738221912093) (lf 123710025212065) (lf 3441009)) (node (lf 2214846487) (lf 4362543153) (lf 17047609518) (lf 2214846487)) (node (lf 127555698294953) (lf 1712209) (lf 3187075) (lf 127555698294953))) (node (node (lf 24740957888517) (lf 12819308695) (lf 68725718605853) (lf 3342663)) (node (lf 1253401) (lf 139100906021021) (lf 1612353545167503430) (lf 3539325)) (node (lf 35736342749213) (lf 4899512325) (lf 1007699) (lf 35736342749213)) (node (lf 1062952877965025420) (lf 6107619411) (lf 3178765) (lf 1062952877965025420))) (node (node (lf 1140957193) (lf 12953526441) (lf 139103322218701) (lf 3473749)) (node (lf 7969822186296669536392) (lf 1564735) (lf 16108036296) (lf 138549740404776)) (node (lf 123708011454623) (lf 99135754527523827993837576) (lf 8389501021) (lf 123708011454623)) (node (lf 35737416622125) (lf 120960574849172) (lf 3277079) (lf 35737416622125))) (node (node (lf 1220629) (lf 104466222637210) (lf 12913288357932669026334) (lf 3424613)) (node (lf 119859250970779) (lf 140200686117039) (lf 7315497005) (lf 1753174)) (node (lf 3020234789) (lf 5436448837) (lf 17114710238) (lf 3020234789)) (node (lf 132504104607919) (lf 48934106505241) (lf 3424553) (lf 132504104607919)))) (node (node (node (lf 9740205143287027277828) (lf 31339638464533) (lf 6376104027) (lf 3277119)) (node (lf 117110136348821) (lf 68723570810925) (lf 1013431976714764448) (lf 3473779)) (node (lf 86441664369572614550798358) (lf 106115691421857) (lf 132507192107241) (lf 86441664369572614550798358)) (node (lf 58827831877675) (lf 123709085556937) (lf 3285391) (lf 58827831877675))) (node (node (lf 95118293082253) (lf 1507478) (lf 68725718556701) (lf 3490121)) (node (lf 84628054252200188107210772) (lf 106115557073053) (lf 1908841) (lf 3244417)) (node (lf 18143888220177) (lf 11953868503918762827780) (lf 1040503) (lf 18143888220177)) (node (lf 3288719403) (lf 1744981) (lf 3162383) (lf 3288719403))) (node (node (lf 5436088337) (lf 106115288703129) (lf 121510330736797) (lf 3408215)) (node (lf 32437673631771) (lf 69823350956079) (lf 13355992209000642732074) (lf 117659824472116)) (node (lf 106113677893777) (lf 128107668906183) (lf 16980476092) (lf 106113677893777)) (node (lf 62125695672361) (lf 103367511405016791359471638) (lf 3490073) (lf 62125695672361))) (node (node (lf 29139004465171) (lf 35738222026805) (lf 140202833862871) (lf 3359079)) (node (lf 51129237020685) (lf 17114325179) (lf 132507057627309) (lf 1966192)) (node (lf 3020201989) (lf 5167947789) (lf 8523849841) (lf 3020201989)) (node (lf 132504104607917) (lf 53332287234073) (lf 3391789) (lf 132504104607917))))) (node (node (node (node (lf 4630585349) (lf 132504104607889) (lf 123709622509721) (lf 3178801)) (node (lf 46731190542357) (lf 33539064504349) (lf 140202699579551) (lf 3359083)) (node (lf 121508719730843) (lf 9371810785588751483038) (lf 7584211051) (lf 139654889193596)) (node (lf 22542605918217) (lf 15906513101) (lf 8523620417) (lf 22542605918217))) (node (node (lf 110512261243017) (lf 11363464594523139899412) (lf 14832853147) (lf 3522881)) (node (lf 47830433718291) (lf 106115557187741) (lf 195720318353476) (lf 3187075)) (node (lf 12819095707) (lf 869299194305052832) (lf 1085498367919587504) (lf 12819095707)) (node (lf 90673421238059478307651620) (lf 132506252353737) (lf 3482023) (lf 90673421238059478307651620))) (node (node (lf 112161730035853) (lf 35737953542169) (lf 123709890977949) (lf 3293515)) (node (lf 84122774184073) (lf 139100905971869) (lf 7584161833) (lf 102265050841116)) (node (lf 35736342700049) (lf 5839069255) (lf 8523833451) (lf 35736342700049)) (node (lf 7449468967) (lf 12544182333624451366932) (lf 3326223) (lf 7449468967))) (node (node (lf 14026940553) (lf 94905178124558541550665770) (lf 1826911) (lf 3277149)) (node (lf 50031738740763) (lf 12953575611) (lf 7315742765) (lf 131954281152576)) (node (lf 123708011454617) (lf 8560262138234951729288) (lf 8523833455) (lf 123708011454617)) (node (lf 91882494582086001678942224) (lf 118761685827734) (lf 3391773) (lf 91882494582086001678942224)))) (node (node (node (lf 22541666164741) (lf 8855301943827363070096) (lf 119311307448473) (lf 3424565)) (node (lf 29139004465157) (lf 35738221977645) (lf 6510288977) (lf 3309933)) (node (lf 8117414157133615939732) (lf 4362592305) (lf 13503584177088541573166) (lf 8117414157133615939732)) (node (lf 89464347826474012186542088) (lf 15906611405) (lf 7584096321) (lf 89464347826474012186542088))) (node (node (lf 109962438312073) (lf 12617973941) (lf 53332555817045) (lf 3227973)) (node (lf 14429659287) (lf 139100906021045) (lf 195720318058532) (lf 3416479)) (node (lf 8191210140627843104918) (lf 5167980613) (lf 1007735) (lf 8191210140627843104918)) (node (lf 103365905588364) (lf 5839167571) (lf 3178761) (lf 103365905588364))) (node (node (lf 1433759) (lf 12953526453) (lf 123709890928845) (lf 3375445)) (node (lf 101715631349909) (lf 9298023808194401697948) (lf 7047028777) (lf 138548935098396)) (node (lf 123705863954589) (lf 1646665) (lf 8255135803) (lf 123705863954589)) (node (lf 16040468655) (lf 990910679573102740) (lf 3522835) (lf 16040468655))) (node (node (lf 7674638256168252833928) (lf 105016045559963) (lf 69825364451415) (lf 3514795)) (node (lf 120409073885339) (lf 12953575599) (lf 62129722466349) (lf 1638472)) (node (lf 8265006124671490523280) (lf 1794253) (lf 8523604031) (lf 8265006124671490523280)) (node (lf 132503030849709) (lf 48934106603593) (lf 3440927) (lf 132503030849709)))) (node (node (node (lf 40134926016521) (lf 1482805) (lf 1008925627905540248) (lf 3277113)) (node (lf 99516339658901) (lf 68723839311917) (lf 123710025179345) (lf 3482023)) (node (lf 2080595991) (lf 4362477601) (lf 1974385) (lf 2080595991)) (node (lf 127555698237576) (lf 53331750395977) (lf 3195139) (lf 127555698237576))) (node (node (lf 42334217805837) (lf 12752191638) (lf 68725987057749) (lf 3375433)) (node (lf 48930482233353) (lf 106115557138605) (lf 1612353545167503398) (lf 3359103)) (node (lf 35736342749209) (lf 5704884293) (lf 1007667) (lf 35736342749209)) (node (lf 129754989961356) (lf 5839151123) (lf 3195149) (lf 129754989961356))) (node (node (lf 3288473613) (lf 12953526425) (lf 123709890863261) (lf 3490133)) (node (lf 7969822190145161576584) (lf 35738356244527) (lf 16108036264) (lf 102266124582956)) (node (lf 88521223381137) (lf 99135754527527676485877768) (lf 14020088513050138345532) (lf 88521223381137)) (node (lf 35737416622121) (lf 1761367) (lf 3375385) (lf 35737416622121))) (node (node (lf 15944596496403) (lf 12617998490) (lf 123710025195735) (lf 3457381)) (node (lf 1286173) (lf 140200686117023) (lf 110016824881924623630434348) (lf 138552827412566)) (node (lf 3557105701) (lf 6241787981) (lf 17114710206) (lf 3557105701)) (node (lf 97318390276241) (lf 53332287332425) (lf 3457321) (lf 97318390276241)))) (node (node (node (lf 9740205152083120300036) (lf 93089501971846011145191444) (lf 6241869907) (lf 3350935)) (node (lf 98966516727957) (lf 68723570810909) (lf 1013431976714698912) (lf 3506547)) (node (lf 10805829783) (lf 106115557171361) (lf 132507192107217) (lf 10805829783)) (node (lf 58827831894059) (lf 132505178579145) (lf 3326211) (lf 58827831894059))) (node (node (lf 112710479126669) (lf 12752191638) (lf 68725718491165) (lf 3162443)) (node (lf 84628054252196339615170568) (lf 139101174472877) (lf 925801) (lf 116558433779736)) (node (lf 35736342732825) (lf 117111747322053) (lf 8523800663) (lf 35736342732825)) (node (lf 3288719399) (lf 51132995624981) (lf 3211535) (lf 3288719399))) (node (node (lf 9731940489) (lf 101716973658265) (lf 139103053717661) (lf 3473751)) (node (lf 50029859676187) (lf 69823350956063) (lf 1941613) (lf 1474612)) (node (lf 123705863938193) (lf 114912455598217) (lf 16980345020) (lf 123705863938193)) (node (lf 35737416605713) (lf 103367511432038939215052822) (lf 3522841) (lf 35737416605713))) (node (node (lf 46731190509587) (lf 35738222026797) (lf 123710025162911) (lf 3408231)) (node (lf 85837127663781805736280084) (lf 140200551866543) (lf 139104127393965) (lf 138554572243056)) (node (lf 3557072901) (lf 6241755149) (lf 8523849825) (lf 3557072901)) (node (lf 132503030833297) (lf 123709622509781) (lf 3440941) (lf 132503030833297))))) (node (node (node (node (lf 4630618117) (lf 8855301943827497320616) (lf 119311441666201) (lf 3309873)) (node (lf 29138736029701) (lf 68723570860085) (lf 1008928926708973726) (lf 3391851)) (node (lf 103914654638229) (lf 1581121) (lf 8523735147) (lf 103914654638229)) (node (lf 26940786663433) (lf 14832738501) (lf 8389533793) (lf 26940786663433))) (node (node (lf 92369178460297) (lf 11363464596172608667668) (lf 14967070875) (lf 3547567)) (node (lf 47830836387863) (lf 139101174472891) (lf 195720318353444) (lf 3219847)) (node (lf 14966579355) (lf 869299194036617376) (lf 1085498367919390896) (lf 14966579355)) (node (lf 90673421238059478307651596) (lf 123709085524113) (lf 3514795) (lf 90673421238059478307651596))) (node (node (lf 148437157003280) (lf 31339638497305) (lf 139103053766869) (lf 3342667)) (node (lf 119307280507029) (lf 139100905906333) (lf 7047028777) (lf 123155772080156)) (node (lf 53328528744465) (lf 179226167279687) (lf 8523833435) (lf 53328528744465)) (node (lf 7449600047) (lf 12544200348022960848916) (lf 3358995) (lf 7449600047))) (node (node (lf 11879587985) (lf 94905178124558541550665754) (lf 69825498701915) (lf 3244383)) (node (lf 10404368998033204142098) (lf 106115691405487) (lf 8389533805) (lf 1572928)) (node (lf 123708011454609) (lf 8560262142083443769480) (lf 8523833439) (lf 123708011454609)) (node (lf 91882494649641645491191824) (lf 122060220711062) (lf 3440925) (lf 91882494649641645491191824)))) (node (node (node (lf 40133852209157) (lf 3959857203) (lf 123709622395033) (lf 3473717)) (node (lf 46731190509573) (lf 35738221977629) (lf 106389051217826615441096736) (lf 3162479)) (node (lf 8117414157133615939724) (lf 4362592289) (lf 140203907735727) (lf 8117414157133615939724)) (node (lf 89464347826477860678565896) (lf 14832738445) (lf 1729451533659799616) (lf 89464347826477860678565896))) (node (node (lf 1155085) (lf 12349513876) (lf 68725718605909) (lf 3162439)) (node (lf 14429708439) (lf 103916399599773) (lf 1603340847951675428) (lf 3441021)) (node (lf 1318945) (lf 5704851525) (lf 974931) (lf 1318945)) (node (lf 129754989985965) (lf 6107603027) (lf 3211529) (lf 129754989985965))) (node (node (lf 11678236816) (lf 12416622761) (lf 139103322218709) (lf 3391829)) (node (lf 119309428007061) (lf 9298023808194401632412) (lf 62129453998121) (lf 131952670539816)) (node (lf 106113677910169) (lf 57729259970569) (lf 2072701) (lf 106113677910169)) (node (lf 16040583343) (lf 120960776315028) (lf 3211543) (lf 16040583343))) (node (node (lf 1812127763) (lf 12752224443) (lf 52232909938719) (lf 3375461)) (node (lf 102265185861787) (lf 12953575583) (lf 8389501005) (lf 138551887888456)) (node (lf 29140078370853) (lf 1786060) (lf 115457101795695841518534718) (lf 29140078370853)) (node (lf 106114751783081) (lf 48934106603545) (lf 3260711) (lf 106114751783081)))) (node (node (node (lf 40134926082057) (lf 31339638579237) (lf 1008925627771322520) (lf 3359035)) (node (lf 117108525703317) (lf 68723839311901) (lf 123710025179297) (lf 3359091)) (node (lf 4228112411) (lf 96716463925156082222497824) (lf 62129856946257) (lf 4228112411)) (node (lf 1044936280432255112) (lf 62128917192777) (lf 3227907) (lf 1044936280432255112))) (node (node (lf 9887797112474236461060) (lf 1556664) (lf 53332555767837) (lf 3408201)) (node (lf 84626873552489231146975240) (lf 106115557138589) (lf 1612349146718060582) (lf 3383707)) (node (lf 53328528793625) (lf 46734412128261) (lf 679987) (lf 53328528793625)) (node (lf 1062952877965025420) (lf 6107586579) (lf 3244301) (lf 1062952877965025420))) (node (node (lf 3288473609) (lf 12416524441) (lf 139103322218653) (lf 3539285)) (node (lf 7969822190145161560200) (lf 35738356244511) (lf 15638003880) (lf 131952938975276)) (node (lf 106113677893785) (lf 114912455614661) (lf 139104127525053) (lf 106113677893785)) (node (lf 35737416605737) (lf 103367511432038939215151174) (lf 3408153) (lf 35737416605737))) (node (node (lf 29138736029715) (lf 12752216218) (lf 140202833862875) (lf 3506533)) (node (lf 18143888236557) (lf 12819325103) (lf 139104396091597) (lf 1835104)) (node (lf 2751766533) (lf 6241755205) (lf 17114579134) (lf 2751766533)) (node (lf 132503030833321) (lf 53332287332377) (lf 3522857) (lf 132503030833321)))) (node (node (node (lf 92919001391241) (lf 11363464596172608782372) (lf 6241869851) (lf 3375425)) (node (lf 116558702772373) (lf 68723570745373) (lf 1013431976446263456) (lf 3539315)) (node (lf 12819112095) (lf 7121298999747529801888) (lf 132507192074417) (lf 12819112095)) (node (lf 1417261) (lf 132506252353741) (lf 3350935) (lf 1417261))) (node (node (lf 112711552868493) (lf 1556630) (lf 105181121531399715726917660) (lf 3195211)) (node (lf 84628054252200188107210760) (lf 139101174472861) (lf 860233) (lf 1245208)) (node (lf 53328528777241) (lf 13691846853) (lf 974935) (lf 53328528777241)) (node (lf 7449485359) (lf 51133264076869) (lf 3244303) (lf 7449485359))) (node (node (lf 10805715085) (lf 106115288604825) (lf 139103053652125) (lf 3490135)) (node (lf 32437539397651) (lf 69823216705583) (lf 7584194667) (lf 117660227125306)) (node (lf 123708011454621) (lf 8560262142083443769540) (lf 139104060407996) (lf 123708011454621)) (node (lf 62126769446957) (lf 122060287959238) (lf 3195163) (lf 62126769446957))) (node (node (lf 46732801122323) (lf 35738222026781) (lf 140202833862815) (lf 3457383)) (node (lf 85837127663781805736230924) (lf 140200551866527) (lf 131957301805228) (lf 139654083887216)) (node (lf 3154452519) (lf 7315496973) (lf 8523849793) (lf 3154452519)) (node (lf 106114751733905) (lf 119311441764553) (lf 3457325) (lf 106114751733905))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c1e225845f06dd 0x1c260ae814d009d 0x18162dd86a50c09 0x14a2385c6ad0c15) (w 0x1832386c3ab0406 0x113c2ac45a38b46 0x165c35086408c1b 0xcd4387c00106d6)) (q (w 0x1c4e356864e8e23 0xbec16447158c42 0x16ac312471785e2 0x19d238cc3170c4b) (w 0x1c76307871b8d2a 0x16642cb471f894e 0x16dc2ccc0010b2f 0x3fc07e803901be))) (q (q (w 0x165435385bc8e43 0x36c391c001008e 0x3fc07e803301be 0x1c9e128822e8e4b) (w 0x10a2394c6b70cf5 0x7c0c8472b81de 0x1cbe04c822e8e5b 0xeac24e473184a2)) (q (w 0x1aae35686aa8e67 0x195239ac20f0441 0x168c35746558b4e 0x83c2aa82210e6f) (w 0x1c5638a83c28e73 0xa6c39dc179043d 0x1cfe01d806c8e7b 0x17123a0c16f043d)))) (q (q (q (w 0x18cc2cfc0470b3e 0x18ce04d82308b8b 0x16b23a1c0e904e1 0x11c00e85bb0d4a) (w 0x1d1e34b85388e8b 0x18423a4c163009d 0xbc42bb474b8caa 0x1d3e35685d68e9b)) (q (w 0x16ac309460b8c16 0x1ad635b86b48c27 0x19aa3a8c0d904cd 0x113c1e7466b8cda) (w 0x1d5622e855c8ea7 0x2c23abc451079d 0x1d6611b823b0252 0xdac2de86a70c7d))) (q (q (w 0x1a442f7475b808e 0x1d7620386f28bdf 0x17f4339c6a30ce5 0x12823afc1ab095a) (w 0x10343784761874a 0x1d961d283668ec7 0x8b23b3c3ad0a71 0xa3c18b4769856a)) (q (w 0x1db638586208ed7 0x876147876b043a 0x177a2fdc6ad0bf5 0x15522efc5cf0d4e) (w 0xf123b5c29d0876 0x10e407f476f875a 0x13e42ad4771853a 0x1dd635686708ee7))))) (q (q (q (q (w 0x17fa3bbc1ef009d 0x16ac2f545ff8d2a 0x1de62d2860e8bd7 0x13a3bdc2ed0469) (w 0x194a0e5c1cb023e 0x13a3bec6750d2a 0x1c7425542e985d2 0x15d23c0c2230eff)) (q (w 0x95c11d478385e2 0x1ac634a86b08f0b 0x8d23c3c2f10479 0x974397411f823e) (w 0x1e26161822c84bb 0x1e2e1c483870ab1 0xc0c11c478d8682 0x128409081688f1f))) (q (q (w 0x9e411647918932 0x7dc27c852a8f27 0x179635685e48f2b 0xf123cbc2fb0471) (w 0xb9411a47998e96 0xbcc17a804e8f37 0x1e76169823485eb 0x1e7e1d2840f0941)) (q (w 0xf3a3d0c45702b2 0xafc2ae47a388ba 0x12823d3c45d0f4b 0x26c11747a98736) (w 0x1eb6162855c8f57 0x9ba3d7c4570ab9 0x162c38047b185fa 0x1ed6159855c8f67)))) (q (q (q (w 0xba20f4c1e9009d 0x11ec2bb42e785ce 0x1ede076827485d3 0x15622d3c5a70bd1) (w 0xbdc13745e989ba 0x1eee162822c8f73 0x93c11647bd849e 0x18fe31f836a8f7f)) (q (w 0x8b23e0c4f9035d 0xbe413847c384b2 0xb1411842f981d2 0x1a8c3284231812a) (w 0x1b723e2c6af0ca3 0x1c7410f47c782ea 0x9923e5c4ab0f93 0x1641a847cd8a92))) (q (q (w 0x1240b6405986a6 0x494077416b82d6 0x1f3e353859482db 0x1f46107827b043d) (w 0x164e2c9863d06d5 0x73603381cd009d 0x13a31ec4f706dd 0x13a3e9c20503e6)) (q (w 0x11d41ef41f183e2 0x1f5e23a84988fab 0x13a3ecc2b90ab9 0x186a3edc12100ce) (w 0x11c17185c10d22 0x186e172827085c7 0x89a32cc6b70cb1 0x111c1e947dd8116)))))) (q (q (q (q (q (w 0x19c633884a68fbf 0xd523f0c0ad0475 0x1d221cbc4cf072e 0x19d4253474982a2) (w 0x19b42ed47e38b4a 0xdac2cd86428bb7 0x190e0b8818e8b37 0x1292064c0c90321)) (q (w 0xf123f2c1790f92 0x2b411c47e78116 0x1fae19783c88fd3 0x1faa3f6c32f0edd) (w 0x13ac25343f587ea 0xfd621b83f48fd7 0x52405d47ef8122 0x132425747f187ee))) (q (q (w 0x2b41f244c9865e 0x193435b86968fe7 0xeb429f83c50ece 0x193e3a7864e8d2f) (w 0x17ca320c64106d5 0x168433845f38d46 0x16962d285f48b43 0x892093c12701e5)) (q (w 0xd1425946718e3a 0x1d9e30580c08e9f 0x17722dec5bd008d 0x1a8c2ec45ab8b56) (w 0x177635886748bb3 0x18140234675894a 0x7e40f5804e8c0b 0x1fd61a284b88d63)))) (q (q (q (w 0x1f162aa87c50785 0xf0a2fac7790be9 0x1fde11187798a6e 0x89a3fcc32f0949) (w 0xa1c39a47fb848a 0x1ff629983c28e6b 0x12923ffc4350785 0xfb419783c50efa)) (q (w 0x17742534801875a 0x64a401c5350aaa 0xadc11548058976 0x20262238428900f) (w 0x8d208fc11d023d 0x9ec110480b823a 0x182c110480d841e 0x132c0c7480f8182))) (q (q (w 0x22c407481182ea 0x191c1b5481387ee 0x2056041880e8c8f 0xf0a40bc45d07a5) (w 0x9a40cc2210e96 0x1dea065c0610196 0x13dc2ac477b84a6 0x16c635085b09037)) (q (w 0x2316c6a10c59 0x8922c8c6a50b22 0x65a40ec20f050e 0xda240fc2030046) (w 0x14bc40c48218656 0xbc411b48238a62 0x8f6055823c904b 0x352410c8210959))))) (q (q (q (q (w 0x2b41f14827815a 0x20ae1d3849e9053 0x20b61808303009d 0x87a3bbc1ff0eed) (w 0x20c6401882f8e3e 0x20ce17782ed009d 0x14ac41ac38d06dd 0x20e61d683c2906f)) (q (w 0x118a41dc25f0651 0x13ec293446381ea 0x1cfe1d4873e907b 0x1d0a2e0c6910b81) (w 0x7ac15d804f05ce 0xbec137469183f2 0xe0c1c685268e87 0x210612a823c907f))) (q (q (w 0x12ca421c0ad07c1 0x193433dc6b70cf6 0x211e12b8236908b 0x882424c241046d) (w 0x108c2bb47798ef2 0x213612a82389097 0x13a427c0af0471 0x7bc19188518296)) (q (w 0x95411b485383fe 0x42cb85e090ab 0x8439f459781ce 0x1cfe07682728bc3) (w 0x215e0fe81ed009d 0x12623a3c6b70e8d 0x11ec1d288598806 0x21763a3860890b7)))) (q (q (q (w 0x11dc2bb485f8e6a 0x72e03381ca90c3 0x230bc6b70c2d 0x1f3c2e745958b2a) (w 0x170402345cf8002 0x1f3e268881e8b83 0x2392c2890e49 0x16a400440018b3a)) (q (w 0x16762df80468013 0x11a2d4c5bb008d 0x172403840478b86 0x16fe2e580708b77) (w 0x1c22e1c5c700e1 0x17b408d40718b9a 0x72630181c88237 0xee21b5c64506d5))) (q (q (w 0x198c21043b98c96 0x171e34384da8843 0x136a2e4c68509b5 0x1a2426d45cb8d16) (w 0x173634c853889b7 0x14e22f6c69f0a71 0x1a6c29c46038d3a 0x170e35b85c28a73)) (q (w 0x10820e4c6b70391 0x1adc2e444218d6e 0x18e634a86388b93 0x18ea322c6950cfd) (w 0x19b432f463b8cda 0x16fe33685be8c97 0x171a2ddc6ad0b75 0x1a8c2e645c78d5a))))))) (q (q (q (q (q (q (w 0x180631386008b9b 0x222fbc6270bed 0x189c03840098c4e 0x189e352862e80e3) (w 0x16a2317c6a50d1d 0x1a9c2da45a98d4a 0x18ae353862a8b6b 0x18fa2cac6a70b29)) (q (w 0x1a84318463f8d4e 0x174635085d08c63 0x11a2dcc6690b71 0x19a41b540478cd2) (w 0x630e800086d7 0x18761c6838907a5 0x1b232fc2110b31 0x9da331c0210752))) (q (q (w 0x8f4358466985f6 0xb941518255063e 0x7a60fa81e88cdb 0x128233fc3ab0a55) (w 0x5cc0c746858756 0x82602482088d0f 0x1a2613f82930da9 0x1a24360827d0d89)) (q (w 0x1a2e0b987ea8d13 0x1c8a347c173094d 0x5c1cb46958332 0x3ce079810e872f) (w 0x88234cc4eb0991 0xec41e1469b8116 0x1a7e13c855c8d3b 0x6aa350c63d0dad)))) (q (q (q (w 0x170a351c1d90062 0x133c0c743b7876e 0x51c06045c3802e 0x13e42af46a58022) (w 0x12aa356c2bd0d4f 0x1b1626686b7865e 0xd4a36ac5e9094d 0xcac25541898312)) (q (w 0x21421b83c28daf 0x19642ea481f87ee 0x218e33c84aa8bab 0x12ac31bc7750c6d) (w 0x1304253486586a6 0xb6c16e859c90cf 0x12cc322860e85b7 0x18c432f83470446))) (q (q (w 0x18c6163855c85bb 0x63a434c5f5031d 0x294391486b8b4a 0x18b42db486d814e) (w 0x37c05185be90df 0x191c2cc859f0762 0x83c0cc819b0c82 0x28411f40a38116)) (q (w 0x16fe26587ea8b3f 0xca419182ef0d61 0x66c2c985b28c8f 0x164e0d581a5006e) (w 0x69401a80330145 0x17fc30886a30356 0x5bc12387dd0c1e 0x88c29b87e68147))))) (q (q (q (q (w 0x19e433b86130caa 0x14f437947eb8956 0x21c6126822c8a7b 0xbc03648738572) (w 0xebc21683c290eb 0x16fe0b785be90ef 0x8ba43cc7750d89 0x27c117487b80e6)) (q (w 0x21fe17787d290fb 0x892440c2bd0c8d 0x5f425548838efe 0x1ae432284b2910b) (w 0x173e2e780a88d73 0xebc21684670841 0x2036045880c88cf 0x106e1d7841b0785))) (q (q (w 0xebc07084310842 0x221e1d687468843 0x10fe2cd8665087d 0xdde1e183770789) (w 0x166e16182c50d81 0x302332c377087d 0x1a6a444c011028a 0xe9424e488b841e)) (q (w 0x223e27e836e911b 0x22461b784f70dc9 0x1e1a0ecc1d9031d 0x9344124787849a) (w 0x69c0b880369127 0x5dc0c74171834a 0x167c05f41a7801a 0x225e0a2859c912b)))) (q (q (q (w 0x190a403c24d100d 0x21fc1914643801a 0x2266126887f8652 0x742d7c5950b5d) (w 0x226e17882e8803b 0x1a3244ec3af0781 0x181c0f3436b86d6 0x5dc2554047808e)) (q (w 0x6f402341778672 0xca40fc82f483cf 0xec08841f98646 0x227e1d883c48c0f) (w 0x1ffa233c0e108cd 0x4c407e47ff87ee 0xfbc41c48a181b6 0x1dbe1f7876e9147))) (q (q (w 0x12920fcc2b503f1 0x1a3a452c32f099a 0x140c25948a789e2 0x7f41d1883c9153) (w 0x1904237859c907b 0xecc1da870e88df 0x22b6128823a9157 0xf2a457c4e50d1d)) (q (w 0xe941b448b1867e 0x5fc2e283469167 0x1faa2e2c4b50966 0x16d42de47eb82ea) (w 0x3f407f81170072 0x1fae12387ea916b 0xd4245bc32b06c1 0x1ca431c84b30a2e)))))) (q (q (q (q (q (w 0x20043b7864d0ca6 0xcbc1fc853f068a 0x7c610181f08a2f 0x20060a482451025) (w 0xcfa409c8a90ae5 0xe1c19f48a98f16 0x113c2ae48b9879e 0x22f631183169177)) (q (w 0x1d6245fc13f0175 0x175405d48c1849e 0x1eec04f45d587b2 0xf0c32780ba9187) (w 0x22c3f5464f827a 0x170e2fa85c28fd7 0x1294462c77d0781 0x23260e78510918f))) (q (q (w 0x7fe0ad81ff0651 0x12ac1a981850971 0x19743ba86390c8a 0x219a0c2c4bf0cb6) (w 0x19ec337486782ea 0x13e4161855a9197 0x233e22383ce919b 0xda468c3ad07ad)) (q (w 0xf2a2d9c5a90b66 0x234e22788a99152 0x8941e384a30aa9 0x1d1c309864d0d52) (w 0xad443844a38bda 0x21c603983ce8bdb 0x89a46ac32b07a5 0xcbc3f547998f32)))) (q (q (q (w 0x199c32f874691af 0x20442d085f08ccf 0x197a2d0c4e702ea 0x23663fd821f010e) (w 0x20c09e87670ff5 0x119440948db848a 0x191632286529027 0x1296252863706a1)) (q (w 0x229a31bc09b0ead 0x2ac3c747578eea 0x3ae07584288f1f 0x73246ec47b0ae5) (w 0xbc419183211016 0x23860ab883a91bf 0x2142471c3a50a51 0x13dc2b0485182b6))) (q (q (w 0x5d425748e588be 0x6fc0de84b4895f 0x239e20087f2837f 0x89a474c4f90c19) (w 0xf2c039832b0efe 0xde419d48eb879e 0xcea476c4ab094e 0x18ca2c8c5910c52)) (q (w 0x10243b046338582 0xff422788b08ec3 0x24404186bc91df 0x64c03181948d7b) (w 0xfe426688d680c7 0x23c621d88a291af 0x352479c673094d 0xff43a9402b8056))))) (q (q (q (q (w 0x19040ce859c8ea7 0x23d609180b0833b 0xae437082d90dcd 0x152c13342b9855a) (w 0x17042f1875b01ce 0x23de38988a28bc7 0xc8247cc4bd094d 0xe241a048fb85ca)) (q (w 0x23fe17d823691fb 0x8da480c3890a55 0xd141a8490385ca 0x241e1808236920b) (w 0x18e0c980630415 0xf42105c8f50cd1 0x23242b943d19172 0x23d622284289173))) (q (q (w 0x242614d81790449 0x23e233ac6750aa9 0x242e27581790ce2 0x15ca486c3d51181) (w 0x66c26d490f8a22 0x192c30144db8a0a 0x180e17d85748a0b 0x4a611d8129046d)) (q (w 0x192e19683330e1d 0xf5a3fac4bf0fe9 0x66c2e449118cb2 0x178e0e985e28b93) (w 0xfd2489c2ad0459 0x214c19043f5810a 0x5e427588f890a7 0x245e12386dc922b)))) (q (q (q (w 0x7fe42981ff1065 0xd6e1f3835b07c5 0xfc435f87f30de5 0x129a1f8c3e907f6) (w 0x19c41b4853897e 0x24661d5849f0932 0x1572442c3331109 0x17742aa491b855a)) (q (w 0x247e3a3866e923b 0x284005807301a5 0x19541ed8353078a 0x19bc33b86590c76) (w 0xeb425f832f0956 0xf12490c3ed068a 0xfb419784b90c8a 0x87a1e2c3ad068a))) (q (q (w 0x10ec32744b98bea 0x191648b86d08beb 0x1fe2327c88f0d41 0x153423346a1897e) (w 0x1fe6124888888cf 0x145a405c3031015 0xa3c46d44c38986 0x7fe12981fe8a2f)) (q (w 0x108233dc53f0cf5 0x14fc49044218a9a 0x28e14c80a29113 0x81e103804b0419) (w 0x1682106c2451019 0x2142fa45a18996 0x203612988248beb 0x10a246dc4470ab1)))))))) (q (q (q (q (q (q (q (w 0xfac40c491781da 0x248621b8091075a 0x1a1a491c4fb06dd 0x17cc45e4687899a) (w 0x236614888d8917b 0x17062e085d30151 0x150c40e87370aa9 0x174e14d84f102f2)) (q (w 0x19d239bc7130fed 0x2fa3fbc4f1065e 0x24220a3c1470022 0x3b40874925841e) (w 0x1e603c869c924f 0x1eda34ec08b0785 0xe342ae47b7855e 0x12f436749298ab6))) (q (q (w 0x223c2b046cf8982 0x1edc157845d1257 0x1edc020836e925b 0x10442b81ac8083) (w 0xabc1378275024a 0x9d62bd8700824b 0x24be17d87030df6 0x24c637d84e70e01)) (q (w 0x9bc4968125125d 0x1a440d64125855e 0x6d2496c2af0082 0x6d2497c2af0082) (w 0x22c35f41b59246 0x4416e82da9247 0x14ec121818f034e 0x1d0c2c1870485b7)))) (q (q (q (w 0x1a4437486fd055e 0x6b43db892f111e 0xabc0da82af0082 0x1baa0d6c0410f6e) (w 0x2ea0dac5890af6 0x1edc1b7460b8c16 0x1b960da86e48d23 0x6d4372857f0dfd)) (q (w 0xabc3a181ad125a 0x215c27d81b2836b 0x10434882f9036a 0x13fc2ad4041855e) (w 0x1f2443341b39252 0x1c743e841b582ea 0x69217cc17510ce 0xc8a348c1d702de))) (q (q (w 0x26c40346e585ca 0x1bae128822a8dd3 0x167237fc3fd07bd 0xab413747058b62) (w 0x115c159855e8f6f 0x24b6128822c900f 0x2052497c16f044d 0x16c400d4815827e)) (q (w 0x24ce04c86ea8b63 0x24d617282a704dd 0x9ba1bac3750eb5 0xd141eb493785ca) (w 0x35c01283d09273 0x21c00043d18132 0x94c11b400180ee 0x24f61f483c09277))))) (q (q (q (q (w 0x158249fc097079d 0xcbc3f349418562 0x1c043aa86ca9287 0x251613c8291051e) (w 0x111c4a3c45906dd 0x17462e880a89293 0x1bc4365845d0e01 0x253613082389297)) (q (w 0x12e629884b9031d 0x1bc07385df0151 0x39e221836e8153 0x253e2ae85df88a6) (w 0xf3c039832b0f01 0x79a3c0c5310796 0x63c0c688a70226 0x1c6c35280bd0182))) (q (q (w 0x184430785db0b4a 0x5c12385310446 0x4dc3914113899a 0xdba09bc147017e) (w 0x65a0a3c44908b6 0x1b2a0f3c06500d6 0x112603980830f46 0x1fc2352c2b30ea9)) (q (w 0xdba391c08b048a 0x10437047a38896 0x1fc616387548083 0x25462ac88db128d) (w 0x129a4a9c4471151 0x22e4174434f869e 0xfe44a1495588f6 0x5bc0eb84b89287)))) (q (q (q (w 0x1b5626586d492af 0x1f8a4acc5e90369 0x250a3f1c60f09ba 0x237c3c1495b8e96) (w 0x205629888148f07 0x121446fc50f009d 0x257641685770aea 0x1bca4afc53b0e05)) (q (w 0x111c1b749618a7e 0x13044a4878092c7 0x25961ff82150f8e 0x25624b3c6d112c2) (w 0xfec28b894b128a 0x1bdc37687c7002e 0xeec10a85310dce 0x259e36889670a9e))) (q (q (w 0x1b9c4b4c7b30ded 0x1e7418b496792ce 0x1a7c31886d903ae 0x1a7405086cb0856) (w 0x19543118723103e 0x88c30885a30bb6 0x22c2c587010f8e 0x1bdc37883f70292)) (q (w 0x14bc29886d10dce 0x259c059821504c2 0x1bb420483ca8c63 0x129c25684cd0656) (w 0x87c26e860f0e36 0x14c422789450c1a 0x1a7421586d48f3b 0x1c6c29786110caa)))))) (q (q (q (q (q (w 0x1bc404582230c1e 0x8543e385310f3a 0x1b5636886e70c62 0x14fc379847b10b1) (w 0x1b5437d8859874a 0x1bb4297869d0856 0x88c308865511ae 0x257c3ce86f10116)) (q (w 0x1b443e386310dce 0x1a7a36ac531042a 0x87418b86cb08ae 0x16940f18811016a) (w 0x88c2d186230c1e 0x177c24c40b58a62 0x2d437d83a50d3f 0x1bcc23d82e905a6))) (q (q (w 0x1bb436a83e907de 0x1e74378808b11ae 0x18c44af82150f8e 0x1bfa05ac6e70da2) (w 0x14fc36ac6f308f6 0xdba37fc6f10692 0x12643cec44d0882 0xe9429f86f308f6)) (q (w 0x257c37f86f10812 0x1c0431885890df6 0x2162408c6e7016a 0x235c41186ed0856) (w 0x162437d88110116 0xa44368863112be 0x216637380b50e02 0x73629581cd0a45)))) (q (q (q (w 0x4260858109036d 0xb340b4805f036d 0xba428f82fb0212 0x73427886d911ba) (w 0x10ac2aa84dd1016 0x1bec1d28499093e 0x1bb4357847b0b12 0xfbc1fc85a30de6)) (q (w 0x21641f488110d36 0x1b9c05a87010522 0x854130852d0a62 0x2d6318895f0166) (w 0x157424d81070139 0x11ec1fe844f0ea6 0x15744948962813b 0x1b8409286d88213))) (q (q (w 0xa1c14d86cb0217 0x161c3804125853a 0xe443788ec839b 0x20c09f8771000e) (w 0x12ac1c8845b0d96 0x1b642d3871b007e 0x13c4308860f067a 0x12041b784dd09de)) (q (w 0x1441d481b5043e 0x14c44ae81250aee 0x8543e38701069a 0x25940e686fb0982) (w 0x14ec38182f10de2 0x2054365403f816a 0x4960848279057e 0x18ec0c684b1072d))))) (q (q (q (q (w 0x129c33c86770bee 0xfec00b87c71262 0x85437684cf0a2a 0x1bb400b83fb024a) (w 0x1bdc3788961007e 0xa6c0854397816a 0xbc411f410b850e 0x6340de81370142)) (q (w 0x184430785db0b4a 0x14c4085821f0972 0x14ec38181250e02 0x21c04180770d96) (w 0xe5c3e384cd0226 0x5c1fd81250e02 0x1bc44b0803f0dda 0x1bdc05a8307042a))) (q (q (w 0x1b2c21587a4807f 0x1ffc40f869d0e02 0x1f1c11186110caa 0x2d410a852f0a62) (w 0x1bdc01f83f70116 0x14fc44d86f2807f 0x44e201849e8217 0xfc05a810b12bd)) (q (w 0x113420487a8807f 0xfe01f86d0816b 0x13f41b78481122d 0x252c36c86e10ac2) (w 0xa3c146827b0d96 0x1bda085c70104f2 0x1c6c25641258b1a 0x1b643078179026f)))) (q (q (q (w 0x1e5411084dd0656 0xea4224852b06d2 0x14c41ff84d10046 0x21d21cbc03f0406) (w 0x123c07f816b0726 0x1564215894b08ba 0xf9c23284810c7a 0x169c33580bb0142)) (q (w 0x203c308800b0bb6 0x52405985310442 0xfec1a4803f0406 0x1bec4ae83970dda) (w 0xeec373810b024a 0x1c044af853f0de6 0x13743f244498dee 0x1fc42ac832b0db2))) (q (q (w 0x20c365894b102e 0x1bb425f844900e6 0x49437d895d072e 0x1c0429f86f30216) (w 0x1b9c1dd895f0a62 0x42e37386f70b16 0x12b21cbc2fb047d 0x120431e44498e3a)) (q (w 0x257c406803e88b7 0x1e0a085c10b091f 0x1b82258c27904a6 0x9ec36586d9035a) (w 0x14aa0d6c28f051a 0xea4268857708b6 0x163437d895d0406 0x116e01f858b0e02))))))) (q (q (q (q (q (q (w 0x116c1a4841707c9 0x1c8c05089610166 0x6b434d86110bb6 0x1bc4298895f0b16) (w 0x2a21f2c6f70216 0xbec3708267022a 0x176c39183e505a6 0x184421b842d0c2e)) (q (w 0x6b434d88230c12 0xfdc29685310b16 0x42c378808b0dee 0x2a64b083d512be) (w 0x1b2c0ffc2bf03fd 0x208c21a84370e02 0xfdc05486e70962 0xfc37b86f10116))) (q (q (w 0x1b9a054c10b12be 0x42e3738291035a 0x20b21f2c5890df5 0xdba216c5790e1a) (w 0xe9c34f445b90c2 0x19544a186ed0806 0x1bc4416869b0c22 0x14bc298809d05d2)) (q (w 0x11ec08580b3042a 0x2a429d870312c2 0x12e61f287008963 0x12e40f884d111c5) (w 0xff437f83e3015e 0x258423d803f0776 0x1b9c054853b0e06 0x134421644cf8962)))) (q (q (q (w 0x250c2c486ed0df6 0x1bc434d86110caa 0xfc2978531099e 0x1c0c4b0847b0216) (w 0x1c0437380a90a76 0x110424c442d8962 0x13441d2804f1232 0xf8c25c80af0a1e)) (q (w 0xfc1dd83fd0dfe 0x14ec381896108f6 0x10b425886e70152 0x14ac0fb86d8885b) (w 0x10ac2aa84dd09e2 0x100c26883a50932 0x250c2c486ed0df6 0x18442d186550d5e))) (q (q (w 0x1c0421686f10d36 0x14b429886e70962 0x11ec085803f0a5e 0x2a429d870312c2) (w 0x2094373403f891e 0x90429d8703048a 0x153c0d6403f807e 0x42e0aa80d68153)) (q (w 0x42a0d6c021009d 0x14c43e5410b8042 0x10b6416884683ef 0x123e027882d109d) (w 0x10636580410db1 0x12c6147828d04f6 0x100446d89470f01 0x12e601f86bf0de2))))) (q (q (q (q (w 0x5560fe81550bc1 0x16a41698139062d 0x6c0bf85ad047e 0x1b640eb89570316) (w 0x16942c686fb02aa 0x87c2d186230c1e 0x1bb402882430a62 0x1b8209cc03f0d7e)) (q (w 0x13641cb88b504ca 0x1a3425b84f502fe 0xe429385b90a06 0x14b4298819f03fa) (w 0xe607f805109ba 0x6c0bf81170e09 0x75c4ab818b043a 0x24407e80390db2))) (q (q (w 0x4e43658143086e 0xea401083610686 0x1b1419c86ed080e 0x1c6c4ae80510972) (w 0x185c39485a70b4a 0x1824308860f0df6 0x163419584dd06f2 0x13040fb81b5043e)) (q (w 0x90c10a85310f8e 0x153c01f86bf015a 0xd243a4882a8037 0xba41f08301105a) (w 0xe637b847b080a 0x2b436884b10036 0xe43d9803f0d7e 0x1afc4af8961015a)))) (q (q (q (w 0x258200dc6e7007e 0x1afc00d82570fc2 0xac42ad401b807e 0x4e638386ca8073) (w 0x1e6a0aac4810ae5 0x53c02741f7815a 0x9543f4421d82c2 0x258429d870305e2)) (q (w 0x6e01f86bf0036 0xfe27680350355 0x621f0c42f0b25 0x1f8225bc35300b2) (w 0x14f438144b984ae 0x13b61478226899f 0x147e0ba832f0f31 0x14b609981410b39))) (q (q (w 0x14be21b80911071 0x1a42298c44b0219 0x83c3a3453d851a 0x1c4c3bc45ad8a92) (w 0x24a43d145b98e16 0x1c0a318c55d0bc3 0xcbc0c2466b8b0a 0x1a3642e87d0830b)) (q (w 0x19ae373866b0ded 0x22b2348c2510f25 0x1b16379869b815a 0x12aa37fc5850ded) (w 0x1b9a382c32f118a 0x7c40cb47538dfe 0x1de612b822e832f 0x1b0e13f827b0d85)))))) (q (q (q (q (q (w 0x229a3c0c7e10de5 0x4641ec47838982 0x1e661d483668f27 0x1a323d1c535105d) (w 0x13443cc468d841e 0x1ea64b1855c8f33 0x65e3c280ab032d 0x1a323c2c179044d)) (q (w 0x3b429847cb8a86 0x1f9626386ec8a63 0x20621b5c36b09e9 0xb1c35344f58762) (w 0x14c615985308fff 0x13d2405c07f113d 0x1cda03fc21100fe 0x13f42b044f58e16))) (q (q (w 0x79630281e48ac3 0x1fea302c44b124d 0x75c0b783170eda 0x340604737848a) (w 0x70e0e184b48edb 0x12b2406c1d70d0d 0xc2d9481189ba 0x205e3df86d0902b)) (q (w 0x175a332c6650ff9 0x93c11b481f8bca 0x209616988489047 0x1afa044c0890ed9) (w 0x5142de476d8492 0x20be260868e9057 0x1b4441cc2430db9 0xf1625f83c4908f)))) (q (q (q (w 0x21261d683ed1271 0x65e01284d1032d 0x1d92427c6ed0df6 0x6243fa476589a2) (w 0xfa420286f3068a 0x156c221863c8313 0x152437082ad0aba 0x35c05581ac90b3)) (q (w 0x346207874901a2 0x222410d82170d2d 0x85e1f68241065e 0x1b1234bc6730d41) (w 0x1ca431d81891112 0xcbc255866f0cee 0x1e2436c81730982 0x110c3cf41898482))) (q (q (w 0x22b409480c30912 0x103c1d2869f0ac6 0xd438746c58d36 0x84c0d585070066) (w 0x1ad43a386010ade 0x1374347866f0cf2 0x122420c84430ab2 0x344379804d075a)) (q (w 0x1a7c23286c50fc2 0x5cc376840f074a 0x21642b181890982 0x1e2436c82310d96) (w 0x253c15686e10482 0x3ec1e041898da2 0x1ca40e284b281f7 0x1fb41e2864d0302))))) (q (q (q (q (w 0x8bc1f6834500e6 0x1bcc0c1884f097e 0x92c30a85ef0fc2 0x90410a81890306) (w 0x12ca0c0c6fb0d7e 0x196439488490ad2 0xd143f6864d0313 0x1bfc1f484050de6)) (q (w 0x159442241c58d7e 0xd1410b83ed0fda 0xd240e287f30de6 0x1b7435f834d097e) (w 0xc2c2bf87010302 0x1bfc18983110b06 0x7140cb86ec838b 0x211c37d86bf0482))) (q (q (w 0xc2c2bf87010302 0x1bfc18983110b06 0x159c29c421780e6 0x1fca118c3ad1092) (w 0x196411886f3080a 0x864255866f0e36 0xcbc0e283490436 0x1b7435f834d097e)) (q (w 0xc2c2bf87010302 0x1bfc18983110b06 0x34c056834a838b 0x34e20780250eca) (w 0x85c06981c50dd9 0x211c37d86bf0482 0xc2c2bf87010302 0x1bfc18983110b06)))) (q (q (q (w 0x606229855881a7 0x1c020e2c63d06de 0xeec46142178afe 0x218a10cc0b30482) (w 0xcc0bd800f0012 0x90410c822e8013 0x34c12286dd042e 0xeec059809e801f)) (q (w 0x5ee117894f058a 0x21aa10cc135112d 0x1ed210dc60f062a 0x10c41e3423188ae) (w 0xc2e22985608497 0x5cc34388790be1 0xc4600b800f03ae 0x1fb2189c19f09fd))) (q (q (w 0x4d441543c187da 0x10c627c8038878b 0x151c27fc5330cc9 0x21405d45338a8a) (w 0xae44964539827a 0x151e10882208a8b 0x1b6436e82510f11 0x7de12a81f68acb)) (q (w 0x1e622b3c53f0fe9 0x14fc42445ef8046 0x181615986048c2b 0x136a332c2c70c61) (w 0x90c17c44db8a96 0x1e2602988148ecb 0x1a323ccc24511b1 0xa3439b468d8036))))))))) (q (q (q (q (q (q (q (q (w 0x2619980088e6f 0x14ca251c01b0945 0x6c16e45338a82 0xb6e26082da85bb) (w 0x136a297c3eb0a5d 0x12fc38244db89c2 0x1c1600d87ca89c3 0x1b02004c0810011)) (q (w 0xd82040c2b30562 0x100c1a4479f835a 0x45403785c08f97 0x1fd625d84b28fdb) (w 0xaa636c82a91259 0x1b7435f8545042d 0x2056222836e8a8b 0x1d6c19b84f30ebd))) (q (q (w 0x38407b85bd0b2a 0x99c0cc819b01be 0x92c3ad40f78f9a 0x19dc27984e50caa) (w 0xce401981770ebe 0x5cc2ce8599011e 0x5fc28581c8811f 0x84c04741c98332)) (q (w 0x13040b980f70a6e 0x9e442c81330282 0x72430b82c50d96 0x1b8416186d903ae) (w 0x160c37d894f055a 0x12ac0bb8710811f 0x38407bc4c102e6 0x1f34133819b01be)))) (q (q (q (w 0xb14365827910b2 0xb0c36c82ad0dc2 0x23c38c4133929e 0x75c13c866f0cf2) (w 0x23e4a782c30db2 0x17341d783b101ed 0x22bc42c81330c32 0x253c16186d90982)) (q (w 0x122420c80f68267 0x1a7c3f0804d0426 0x103c36280d10266 0x22bc19786ed074a) (w 0x1b84007808f0956 0x158c0b984c1055a 0x1bec4a782c30db2 0x2342047c6ff0b06))) (q (q (w 0x19f432d84b30ad2 0x1c4c43d83c081a3 0x12fc1f6834501a2 0x1b4434d884f0de6) (w 0x15fc3808583011e 0x1b7435f82510d7e 0x1bc2047c53b0a8a 0x85404786bf0e5e)) (q (w 0x233c31e860c811f 0x23c12886be81a3 0x3de08e80b0811f 0x1640bf850706e9) (w 0x18ec2b384b306a2 0x19dc23684710e52 0x12ac27086150cde 0xd1419783ad030a))))) (q (q (q (q (w 0x103c20286ed0de6 0x18f208ec4c107d2 0x1b2c0ac88070a62 0x89c37080730122) (w 0x152434641338fa2 0x157c18580e6830b 0x61437080e78562 0x2c0c781d70db2)) (q (w 0x1bcc1a583ad06c2 0x160c37d83a501a6 0x158c183866b0de2 0x72604786dd0036) (w 0xc5c0a085b10a59 0x62c0bf823f05a6 0x1b2c36c81d7031e 0x38426c836a8283))) (q (q (w 0x1524107826704ca 0x67c01c86e105b2 0x6c38080d30282 0x13742c1808f0dba) (w 0x1e8435f80ad0d96 0xcd419786ed0392 0x219c25584dd0656 0x169438d862302ee)) (q (w 0x182430785a30c2e 0x15fc38080a90266 0x13042c186fb01a6 0x1bc43688175023a) (w 0x6c2b183070cd6 0x2a635f808f0dba 0x34e1a2801b0311 0x202c44285af0031)))) (q (q (q (w 0x1934337835300b2 0xcbc1a280d30c6a 0x101437686f3097e 0xc1c33583e9081e) (w 0x23c37886dd0ac6 0x6635f80a90306 0x193425b880b0b5d 0xd14069817d0c6a)) (q (w 0x1fcc379888907da 0x1bb41a484bf065e 0x60c04786f10dba 0x6435f80a904ae) (w 0x1afc0548257032e 0x201a00cc5830df6 0x1b8436c86cb09f2 0x16613d828d051e))) (q (q (w 0x234a054c5830df5 0xc1c35f866b0816 0x34e10b80190ac6 0x73c16484f90a4d) (w 0x30c11a82f70396 0x1d8404b8749019a 0x1bec1d280d1129e 0x19ac227840b0b06)) (q (w 0x640478563060e 0x6610b80d30d7e 0x23e36c84d10f29 0x64066c0b31181) (w 0x47627d852a81a7 0xe62099c1850dc1 0x3a0a0c5a90c92 0x93c3d5400f8a76)))))) (q (q (q (q (q (w 0x65e3b382268313 0x22f434341c98106 0xb0c353424b83ae 0xbde1628754851f) (w 0xdba185c1750fa1 0x21a418543378f16 0x92a1a8c175099a 0xc4436c436b84fa)) (q (w 0x235c36e894f0586 0x85c00c86f10dfe 0x246a188c6d10dda 0x158c2678311089e) (w 0x8c43654375842e 0xdd436e87c70a2e 0x6400b86f307e6 0xdd610b86ed0da2))) (q (q (w 0x1b64365813d0495 0x5c124828f058a 0x199436c424b84f2 0xd4428b81d70d96) (w 0x253c12586dd0f8e 0xdd437082d90152 0x92437983f3089e 0x1bb400c86d1002e)) (q (w 0x85c2b184cf0622 0x39a054c0d30dfe 0x1f740bc86d909f2 0x250c02c86570c26) (w 0x85c2c183ad0df6 0x34e00c82450dda 0x183426e834f0959 0x145c113860f0e36)))) (q (q (q (w 0x1b6436581790106 0xfcc13c82b10566 0x85c00c82450dda 0x1b7406986f11176) (w 0x34e10b86f30152 0x39e1d6895b0419 0x1a3444284f31155 0x183c38d84bf10a6)) (q (w 0x9940cd81790fa2 0x5e43e886090c2e 0x83c13d82450db2 0x1bb437986dd0dc2) (w 0xb642c186fb11d2 0x1b8407386f10a92 0x1bcc05486dd01a6 0x1bfc10b80190dda))) (q (q (w 0x34e1fe88d28153 0x85c054800f0de2 0x92e00b836a81cf 0x2cc12788c3045d) (w 0x4f4073824b0da2 0xb0c36c82c50d96 0x85c15c82ad0dc2 0x149a13dc0190dda)) (q (w 0x1e4402582030a26 0x23bc1e5839f0712 0x1b4413d844f07fa 0x158c18380e70496) (w 0xae405486ed0166 0xb0c36c82ad0dc2 0x85c16286cb027a 0x39e2c186fb0032))))) (q (q (q (q (w 0x1bfc073894f042d 0x1b2c0b7851681cf 0x9ee15882b30db2 0x1bc36c81990b81) (w 0x99413380bd058e 0x51430b85db0d96 0x1824308813d026a 0x1524107820d101e)) (q (w 0x5c13d86e105b2 0x91405483d5042e 0x22c37683f904f2 0x39c36e80190de2) (w 0x1c6c25f84aa817b 0x5e419782270c1e 0xac436c808b048a 0x1bc413c86ed0032))) (q (q (w 0x9ee10b80e70dba 0xebc25684f3087d 0x5e419789430792 0xb2407a808b07f2) (w 0x1bb42a7819f0336 0x1b8424586dd0de2 0x7960dd81e4851f 0x36c40783170026)) (q (w 0x1b6416386cb027a 0x188c1338265051e 0x168c30b86550e36 0x83430486110c1e) (w 0x1b8416c8549041e 0xfe404580bd04f6 0xc1c37887530b06 0x1b7412286ed042e)))) (q (q (q (w 0x4e13c801901ce 0x4c05480d30dfd 0x253c3a94013842e 0x4c10b80a9860e) (w 0x2f636b83648027 0xdba02ac05501fd 0xae405440d3867a 0x1cfc31e40a9842e)) (q (w 0x1b42073c2b3100e 0x1b743e38179011e 0xd8c268894c811f 0x23443f383430656) (w 0x2c05086590caa 0x65c2ea86090c22 0x1b74047808b0fba 0xc24187856d0152))) (q (q (w 0x64059830705a6 0xe941f4800f042e 0x158c26785830df6 0x1bdc20186f3075a) (w 0x9ee37880130b0a 0x66427285090b8d 0x224052886d0e1e 0xddc21085390ff2)) (q (w 0x188431187130bb2 0xeb40eb83170c3e 0xa3e00c8085027a 0xa3c368824f02f5) (w 0xb1437086d90d96 0x253c13c82ad0586 0x3c10b801910b2 0x1d120bdc5830df6))))))) (q (q (q (q (q (q (w 0xa3e02b873703a6 0xa3c36c84f91281 0xc5c05381850dc2 0xd3409e85170a72) (w 0x160c37d82170026 0x22c2d186230bb6 0x1f9c19c869d0856 0x643ee86110caa)) (q (w 0x29c1474185875a 0xa3e0cb80bb062e 0x18f40d5802f0c09 0xc54099880709ba) (w 0x1ffc36c828f025e 0x10ac19c81850d96 0x17fc311869d0fce 0x183c2d185db0caa))) (q (q (w 0x22c02c87dd0c22 0x9ec0bd86dd011e 0xe9420186f3075a 0x641f485850dee) (w 0x1bec10b8013069a 0x4ce378800f0b06 0x14e213dc34306c1 0x18442ed86f10b3e)) (q (w 0x14ac1958810851f 0x2c26881f106d2 0x2bc16d80b70da2 0xfbc379823f0142) (w 0x176c2d2871b051e 0x3c1a686110c1e 0x1b2c2b5830d027a 0x22c1d2808f01ce)))) (q (q (q (w 0x1b8405486dd0dfe 0x1bec09982d305b2 0x4c10b86f10b06 0x1643ee40e78032) (w 0x1bfc1d2808f01ce 0x4c00c80a90dba 0x3c2c186fb042e 0x134436840a98de2)) (q (w 0x39e0e881d70a56 0x11d4147c63d0ab1 0xae637985df0932 0x4cc05483a502f6) (w 0x85c37885830df6 0xfbc15c417b8026 0x1bec00983a502f6 0x6410b81330b06))) (q (q (w 0x6120bdc6ff0de2 0x20820c2c01907de 0x39c36884dd09a2 0x61c36842b98e6e) (w 0x12ec2688503096a 0x1b6427c852b0a4e 0x74400d800b0572 0x18f423a83e2830f)) (q (w 0x3f215cc3a501ce 0x1b441df81e10fda 0x12ec26881bf0956 0xae436c84f90a56) (w 0x61c28b80b70142 0xc5c0e881850de6 0x22c0548133027a 0x169c2ed86090e52))))) (q (q (q (q (w 0x188c307871b0c22 0xe9404787dd0b46 0x160c37d80590026 0x3c00d82170dfe) (w 0x64378817b0dba 0x15bc1f78532816f 0x14a423a85030de6 0x74407384d10c7a)) (q (w 0x119439b83170da2 0x128424c86d9025e 0x2dc36584570ffe 0x168c35a86550c46) (w 0x23c3ee86090c22 0x22c02c848b074a 0x5ec36e801b0dfe 0x6400781330152))) (q (q (w 0x160c37d82170026 0x155c3eb400f8de2 0x8c36840598c7a 0xab418282348153) (w 0x85c2b183070452 0x2de00c80b30162 0x1b7404784490ff5 0x12c1e5832b016e)) (q (w 0x16413c84dd0242 0x18343b087910932 0x3441d2894f00e6 0x113c20485830df6) (w 0x3c00980b3060e 0x6600c80f5042e 0x1664a480d30795 0x1d8200cc0190dfd)))) (q (q (q (w 0x160c37d80d1020e 0x4c0078409042e 0x644a586cb0aba 0x85c2a7800f0776) (w 0x75c368400f8dfe 0x6622a836e8027 0x13e4327873f0d81 0x13b2040c0810abe)) (q (w 0x10bc44e408f8122 0x346107885e816f 0x692073c02300d9 0x41e359860102e6) (w 0xdbc22a803d01e5 0x143c384804f01e7 0x5ee46086d08267 0x7440eb80a900d9))) (q (q (w 0x39e0f880e68153 0x15d4430847f0265 0x2c2099c6fb0aee 0x11fc11f81858166) (w 0xba40dfc577030f 0x85e169858b0dee 0x85c15cc00f0e05 0x15d423f88de842f)) (q (w 0x115439942d98aee 0x143c38442db8e12 0xe7c22a8579093a 0xdbc1b8875a860b) (w 0xc462c586f6861b 0x253218ac0a1072d 0xf4342841301ce 0x1b2c16c8709073e)))))) (q (q (q (q (q (w 0xc1c059836f030a 0x11fc17488610776 0xf62ba850f0aee 0x472073c0030e89) (w 0x24a208ec3a303fa 0x1204380836f055a 0x1b7a0c2c6dd0aee 0x7f637a86db0f6e)) (q (w 0x1b8416982170309 0x61610b82d303fa 0x1c020fec43701f9 0x115437c4217842e) (w 0x1794392433d8d9a 0x8fc05085390bae 0x10ac36586d9010a 0x156c2ac82c50586))) (q (q (w 0x15dc02884810c7a 0x1bdc37d814912ba 0xd3e174812505d2 0x23942ae884b06dd) (w 0xb4c16a834e86cb 0x61610b81850dba 0x6021a7c2c506c9 0x21840e2418189ee)) (q (w 0x6160c286f286cb 0x1bcc1b5c2e90ded 0xb4c0c2837587ee 0x11942cf85d4830b) (w 0x4f404283978aee 0x4f404285d48733 0x15dc4b086cb08ca 0xfbc1d683d5069e)))) (q (q (q (w 0xb4c11f80a10df6 0x14e440f81fc869f 0x14621d1c149010a 0x2c411f43bf8d26) (w 0x1bdc22ac47f087f 0xb4c1ea85770b1a 0x1eb21a7c34f0166 0xdba236c2c50bc2)) (q (w 0x11c62ae884b1252 0x117e27b845f0ab1 0x61410b834f0db9 0x156c225863c830b) (w 0x253c37b434f8aba 0x6164128184896f 0xdaa05dc59f0175 0xacc3a144cf85a6))) (q (q (w 0x1b840bc808089b3 0x1f74106842b086e 0x2ec2eb870b0b72 0x914169858d0df6) (w 0x133c10b81850116 0xdd418786f30612 0xb4c1cb408185a6 0x22c1f7801b075a)) (q (w 0xc3c0c282450102 0x114c27e85588103 0x3fc02987ec8177 0x16ac2f5853901fa) (w 0x16ac0608085027a 0x2043814185810a 0x21407e4081801e 0x83c40c4217827a))))) (q (q (q (q (w 0xc3e2ec85388613 0xe5e37982e912d1 0x126a267c3f70ded 0x2052270c88d0826) (w 0xb6e384873305b6 0x11ec1748301105a 0x162c37b86cb0de6 0x4ca276c5890df6)) (q (w 0x11dc07945098e86 0xc04416870905b6 0x1bec3a185090606 0x1b2c2c585890dee) (w 0x142623d88b881e7 0x13b2079c0f30e01 0x14a605986d1121a 0x1bdc27683d5030d))) (q (q (w 0xc141b741878b16 0x162c37b8861030e 0xf842aa41878d96 0x17ec35585d90112) (w 0x20418b86210c46 0x2da044c1d70a86 0x6ac18685b30672 0x1804328819b0332)) (q (w 0xfbc35986af020e 0x1e0a05bc17309e2 0x66c0b885fd0ce6 0x75c1e2875b0b6a) (w 0x165a083c13509e2 0x9a410984ad0672 0x17f430b867304ca 0x41c0cc81a50bf2)))) (q (q (q (w 0x4d405b8555085e 0xdc427881730112 0x150c02883ef03ae 0xb6c23b836f0102) (w 0x1bdc0c38301105a 0x1b6429484ed0b16 0x1b2c15586e10582 0x226079870107ca)) (q (w 0xf205bc4c50d15 0x1b8417d88610032 0x199a00cc6cb041a 0x106c23983310aa2) (w 0x19541eb87e71146 0x6430486110cb2 0x122c00786ed068a 0x22c27683ef075a))) (q (q (w 0x62079c6dd0036 0x3cc09a80a70c16 0x1b7404584ed07de 0x11ec08940f387ca) (w 0xbec01e4107874a 0x41c0ae882c807b 0x41e36586f305d2 0x154401e80d10dc1)) (q (w 0x184432a88a30856 0x22c08383ad0032 0xf9407986dd0036 0xb6016806c8033) (w 0x6618880890031 0x1c0201ec02306c5 0x166c4a740198032 0x34623680188113)))))))) (q (q (q (q (q (q (q (w 0x1b2a079c58d0d91 0x1cca068c6dd01a2 0xd94416847702ba 0x41e22b845f06de) (w 0x44e2a5854d09fd 0x41e00c81070df5 0xdbc089875111e9 0x126c24e83e90742)) (q (w 0x153c174847b105a 0x1d6a0b8c4570916 0x99c0cd8199083e 0x228c1bb811304ca) (w 0x5c437983ad07de 0xc5c0978135028a 0x153c04086d903be 0x185c32a86230916))) (q (q (w 0x83c30486110b46 0xb1c08386e1041a 0x22c00c87af0462 0x2a2083c6cb01a2) (w 0xf9c1a481010206 0xc5c050851d0852 0x52439181550902 0x1b6437b863d12ba)) (q (w 0x157416380810df6 0x168c31185db0ab2 0x1ed4370820d0c22 0x44e08380d10032) (w 0x29405383770bc5 0x21dc1d6831700ae 0x1bcc0a488010e46 0x83c04086d90dee)))) (q (q (q (w 0x176c2d186230c2e 0x133c30886550116 0x1b84089820d0c12 0x642ae87b5058e) (w 0x64383810701a2 0x34617d84708033 0x1b2c08381250031 0x11ec16d848e8033)) (q (w 0xf9436589071182 0x90405986dd0da2 0xc4400c82450492 0x1b743dd86ca820f) (w 0x91412081070e02 0x1f2c1f140198032 0x1b640eb8816820f 0x672089c1d1036e))) (q (q (w 0xf0c03c83af0ba2 0x99445085390e26 0x188c30b85e50bb2 0x214040861f0c42) (w 0x1b6203cc5430876 0x44c0db86dd0ba6 0xd22089c1d10dc2 0x1caa09ac3e706b6)) (q (w 0xc3c2f3414588f6 0xbc09a80ff0142 0x4f40e881130a56 0x1552017c43b010a) (w 0x1aac089c0ff06fe 0x4f431080790bca 0x1e62a1843b010a 0xb3409a823310f9))))) (q (q (q (q (w 0xc1c059802f0a56 0x74438080f50776 0x6140dd8264805f 0x155435486b30c2e) (w 0x1e418b802f09ba 0xf5421d813d0102 0x1c04370854300a2 0x28408383e6805f)) (q (w 0x6401785370bea 0xba417d847b0e02 0xc32017c95d0756 0x15540ea80e109c6) (w 0x1aac18b88a1042e 0x1a0c33e86250bd6 0x13441a186d10fea 0xdb41c3883706c2))) (q (q (w 0x10ec042813d0102 0x229c36c40798a86 0x1fd433e87750362 0x22ca083c52b0976) (w 0x41c0b8c51b11fa 0xd0c11987cf0da2 0x1e41b787d507c6 0x1bb40e5806100be)) (q (w 0xfa41fc849f0932 0x1441d586e1005e 0x23744ae82fb0a06 0x1c0400c83bb05d2) (w 0xb3c116407988f6 0xf8c11981710362 0x1bb40e5806100be 0xeac1f483f9093e)))) (q (q (q (w 0x23744ae802f05f6 0x3d41dd830705d2 0x6c36e847b0032 0xc542fa402f80f2) (w 0x1c0437983ad07de 0x1e637d802f0032 0x150c3e281a30e41 0xeb41b880790dc2)) (q (w 0x204312831700ae 0xfbc2d580c10006 0x228c32b85eb01fe 0x1c0421d80850de6) (w 0x1bec0178019027a 0x41e17d845a80f3 0x1f140d1837f0e41 0x1e408386e10a86))) (q (q (w 0x189418b8057075a 0x16ac06080030102 0x195c2f580ff07de 0x1bec01786f31146) (w 0x4f4380843b010a 0x110c0a240038032 0x41c1748303038a 0x1e341b1402f8302)) (q (w 0x147403084990826 0x13842b9882d0a36 0x110c23b88610ab2 0xbc1a583bb0166) (w 0x3d437d8003038a 0x12ec33f40038032 0x15e41682d8805f 0x255203cc5890e01)))))) (q (q (q (q (q (w 0x620a2c0030a2a 0x1bcc1d689610732 0xce400e4171828a 0x17643b780b70182) (w 0x188c05287130eea 0x119418b85d50c42 0x1b642b984c303be 0x4f404080bb0a22)) (q (w 0xc03c8515010a 0x1bcc1d689610032 0x20b40288301028a 0x11dc1b7401d82e2) (w 0xc28a801d121e 0x1bca00ec1710602 0x741f783750a12 0x5b2001c0030a2a))) (q (q (w 0x1204214857704da 0x762ae85590c7a 0xb0c41180130db1 0x3042eb85b90dba) (w 0x20fc03685710016 0x11842ad8383071e 0x4f41dd84810c7a 0x2cc0b584cf010a)) (q (w 0x1bdc21b830701ea 0xc4b486fb12ba 0x1d6a009c1d10032 0x74c0d181a10b96) (w 0x38403cc2c30db2 0x3fc45087fd0dba 0x179438985b903fa 0x2c06085d70bb6)))) (q (q (q (w 0xdc41c1838f00da 0x14421b8085027a 0xd64295414583a2 0xf8c1f38135082e) (w 0x1b741bd8078826b 0x16e407f87fd0792 0x176c06d85e50e26 0x28429c83a30bae)) (q (w 0x5141b78419026a 0x21409e83bb0ab6 0xc1c059816b099e 0x257402886f7086e) (w 0x140c0e880f5003a 0x15dc17d86e10ae6 0x1e600c800312d2 0xfd437680450151))) (q (q (w 0x1b640e981850cae 0x1e427c84f70a3a 0x133c09e80130ae6 0x10dc18380b302d6) (w 0x744ae83d50dee 0x3d400189690df6 0x1c2e740138032 0xf2429c811500de)) (q (w 0x1c4c2ec81fd01fe 0xc5c31086230bca 0x4f404083d50026 0x1bdc21b84cf010a) (w 0x39a009c0190006 0x30407f86a1014e 0x16ac2f5871b0a72 0x74c0ee86570ca6))))) (q (q (q (q (w 0x13e436c88a303ae 0x21409e855909ba 0x25a437b8437099e 0x8fa022c0190006) (w 0x108c24383030256 0x1b640eb817a80df 0x1b8418486dd0586 0x156c037857705f6)) (q (w 0x10dc05984cf010a 0x6400189690dee 0x4c3798045075a 0x1a84376406f8df6) (w 0x1b4432985ef0e36 0x212c0eb88a3105a 0x137427c863d0db2 0x10dc042804500de))) (q (q (w 0x1bec00c89690dee 0xc1dd80b30822 0x116009834b0de6 0x11418b88f70c41) (w 0x4f404080130de6 0xc37b8437010a 0xc37b858d0032 0xeec059887c8007)) (q (w 0x91436e824101ea 0x23c2001c0030032 0xc15c4013810a 0xa5414080408007) (w 0x663808003052e 0x18c2020c58d0df5 0x11600c800304f2 0x64001827901a1)))) (q (q (q (w 0x22407986c680df 0x1b0c13e827f0ee6 0xc13c86e10d12 0xe03780450032) (w 0x1c0a00cc48301d5 0x1662001c00f0006 0x1c74429404582fa 0x13c40bc873d00df)) (q (w 0x12b203cc4d10dda 0x5e442940818656 0x1bc2060c4f10113 0x1cca068c0030312) (w 0x39e0ae870d0ae2 0x214c1a2867b0cdd 0x1c2405a86ed097e 0x15d4281850f020e))) (q (q (w 0x1bc417d83e5072e 0x1b740bc84f10006 0x1bdc36c870101a2 0x15c03c80e6816b) (w 0x83c2c483e50266 0x1bdc05a86e10596 0x1c0406886dd060e 0x1b44380858b0db2)) (q (w 0xc0a386f080f3 0x11dc16d407980f2 0x2d602b863d0096 0x1c6c05a88f90df5) (w 0x137437087d10c1e 0xc378860d09b2 0xcac01e40b582f2 0x13c42984ad0dda))))))) (q (q (q (q (q (w 0x147428d84810696 0x18f42ba85770a1e 0x214c05486ec807b 0x147440481030202) (w 0x18f41a781550902 0x22a2054c45d0ab2 0x2041b140d1882a 0x134401183a90696)) (q (w 0x2a418b40d181a2 0xf4169882d01a2 0x1bec2ac863d0032 0x168c38d86230b1a) (w 0x136437087d10c1e 0x5e4146845d0166 0x1b7405a86f70292 0x17a400186f10f7a))) (q (q (w 0x1bc436c807908ba 0x1bc200cc0030da2 0x1e7442d403d8daa 0xf54378803d0692) (w 0x1bec03cc311007b 0x1c042c487010006 0x764a4801c8153 0x93c483847b121d)) (q (w 0x7437d81250da2 0x6400186f10152 0x2d404e8124816b 0x1bc4059801d0df6) (w 0x7600c80a90006 0x5e41c4802f11d5 0xbe02b83cb067e 0xf2c017847701a5)))) (q (q (q (w 0x80c1d5879d0932 0x1bc113402f80ae 0x102437684f102f2 0xa4c00186f1005e) (w 0x1bdc1f286cb0106 0x2cc46086dd0b16 0x7400c86d90da2 0x1c6c48a402f8e02)) (q (w 0x5e4113806f8c1e 0x1c5c430863d0df6 0xa4c227860d0aba 0x27636e86cb0db2) (w 0x156431e84270cd1 0x1c5c16485771292 0x27437b80410212 0xc1c06686dd0106))) (q (q (w 0xbc36580030de2 0x6600c86d1003a 0x162c1f2803d0ded 0x7600180b31182) (w 0x15da017c00300f1 0x20f41b7403d88aa 0x574399857108ee 0xc44228803d00ae)) (q (w 0x1bc405986cb005e 0x1bda017c0190006 0x1e4169858b037e 0x79201ec0030e02) (w 0x994133831701b6 0x18242d186170c46 0x1b842a1820f0e6a 0x15c0df805105f6))))) (q (q (q (w 0x1e428a8291033e 0x1b74017813d0106 0xc00c86d1003a 0x1c0401e858b0dee) (w 0x254200ec70107ca 0xbe00186f109f2 0x11dc430816d1011 0xac43f880bb06de)) (q (w 0xbc020403d8212 0x1bc400e803d0dee 0x202200cc0190006 0x111c447401d8902) (w 0xbe15880390aba 0x63a01cc3fd0c6d 0x93411b403d82ea 0x574416823e8083))) (q (q (w 0x1b9c07b858b0dee 0xbdc12887010dd2 0x1e401c831080f3 0xbdc38086e90dce) (w 0x1e62c586e68073 0xbdc37b87010dd2 0x2a61608606813b 0x5c33c85f70d0d)) (q (w 0xf3c20486ed095a 0x1b640eb817309e2 0x9040a3809b0152 0x1b9c35f824f0da2) (w 0xbdc38082510dd2 0xe601c809d0656 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224853684854805),(1,5704785945),(4,3837251554845342769157),(7,1040449),(9,12544348967910376710169),(12,1148453642865803289),(13,974901),(14,9408979008708549451930),(21,534850550051423522048869318800),(22,515043509127709532471063355532),(23,139102516633773),(28,77076880200718853722054801),(30,89464347826480609927438344),(31,742798178566701107933872422941),(32,12953567413),(34,218256615186450),(35,33852284353152725176008720),(42,703177749821777115434740514833),(43,140203907621008),(44,1139530566989422793),(49,72544109330920246917562537),(55,169882130227245),(56,130869245464505973024653331),(60,12885925985),(63,27808540860932401333182483),(64,195726291075108),(68,1603340845871177773),(71,93090424349583742737874973),(78,123159597981853),(81,17946403570428333224464582416668008473),(91,195720653414441),(94,881483433638627176448715980836),(96,1603350191720013869),(100,6789194545579070529687),(101,92369782481033),(105,119861063262405),(123,117658549944471),(125,841825826218405933858657837069),(132,16980287676),(133,65289410679056260041703569),(137,63144090313632826490722271018652770324),(141,126940679326662691903455254),(142,1085495067303846033),(143,12349350047),(147,122610177753243),(148,1507487),(155,233653469216804),(156,16980353052),(160,33853465088905123471802384),(163,14832803997),(170,140203706245335),(187,1603338647653130245),(203,1785000614852978234564148115701768),(211,89464347826477860678475781),(214,905319193217540233),(217,139104328581292),(218,3984766966688788135977),(225,13208400242012188041263),(228,1785000614852978234564148384178184),(229,12819243169),(230,16912359521),(236,732891937394493123879929782280),(243,1044950024864473233),(244,97318390276254),(248,132503030800542),(251,118210453528729),(252,9408708773487171707040),(254,703179261901438377002587602964),(255,139101174309021),(259,1080969475564863656),(260,8855234388183685071007),(261,1148535565274251415),(268,1783461189653897241),(269,765078378748003943949980147720),(270,106114550341785),(286,104465953972377),(293,1480776852012206212437657061163033),(302,117110136447129),(314,16912474225),(317,7969930299079092404295),(327,139104395952346),(340,102816485154860),(366,65965170613400374609662248603109982212),(369,4648863265240255807504),(371,106115691405456),(378,140200686117008),(379,139102516584605),(380,3984789486336393781289),(389,11363487115820214427689),(393,131957301805101),(411,16980328645),(414,9298154421375527026716),(424,180758892957202289276500647944),(437,140202162503776),(475,124824948407826153923051539),(476,15052948535398095282194),(479,126941380519152061321445424),(480,1531271707766628372),(482,1765446791144415257),(488,65289853400927224284315801),(498,16107151425),(504,108858161438793),(528,1022641234502095135462077472788),(534,140199075192976),(536,139104395681965),(543,117660496150680),(548,169881794805796),(561,9298154428528259072029),(563,124826276785104381853261853),(567,119687567279481713177509904),(593,2535603285634474602737641789472788),(594,32644834448723071877038148),(599,13134568226420125245481),(600,4362575925),(603,16980082784),(604,14429790361),(612,13134590746618426368036),(621,1891573973083709485),(634,1032469801304868079467978063892),(642,1544801750316892210),(651,26598766346961997491544072),(655,1785062519713698308935518165213204),(663,12544222867120810532893),(670,90673421260580225223573545),(675,11363464596172608536595),(688,1139531665762648237),(690,139098488995884),(712,3099395317541934088196),(713,3345258796717459880927393157022775789674954756),(716,26642366468),(718,217706389553168),(719,1556503),(720,37783101079348539480678408),(721,3449141),(722,3481897),(723,3514653),(724,213858098855952),(725,3547417),(726,15237582626913455136821),(733,126033542186047456325828627),(734,215507366297616),(735,1603343593308004393),(737,765081099126245985893602328601),(738,7261394825205866711036779169038352),(740,124826092376219787238793261),(743,387326062171930628),(749,3514649),(750,3121509),(757,3547421),(758,12953493677),(761,3449129),(763,3547433),(765,3416365),(767,3481901),(768,3547437),(769,17114710203),(777,3547445),(778,1540282755446382665),(779,3383611),(781,106115490078874),(782,130306423758996),(786,3547457),(787,3187015),(789,3219781),(790,3252549),(791,3187055),(793,117110136479901),(796,3481929),(797,3514697),(798,139104396091610),(799,216061149134924),(800,217710416576588),(801,732891937394506636878170759173),(802,98967321255961),(803,869298094524965024),(805,477431043424034834),(807,1139541012483276844),(808,3449173),(810,3514709),(812,3383639),(815,218256615301124),(817,72845197015620544632070284),(822,869297544030847129),(824,13171245513746675957780),(825,3449189),(826,37783433354957087375392828),(835,89463204128345290954842120),(839,1603340847951487017),(840,12147957821),(842,17833316239953692046000132),(843,231454446100553),(844,13134590733973237112868),(845,14429888665),(849,742796666782169733297973993489),(850,139102516633757),(854,1139543211641413805),(856,106114751766686),(859,1603338647653392420),(860,1724943535851765830),(862,954846687443263509),(871,16107503721),(882,869298094726381728),(884,117110941851805),(885,103366240968852),(898,37781957421751665206665252),(903,477431043624943620),(906,11843224074871466770452),(909,3481957),(910,2924853),(911,169881795100708),(915,12147957908),(916,3383655),(917,8191345281054069211292),(918,828759099802067089),(920,14295670937),(922,11363757331797856657428),(924,2535603290470436036533449065406484),(925,11363464596172608782381),(928,93089501971846011145265193),(931,1860053724232826930),(933,2793781),(934,17114579137),(935,13208400242012188237897),(939,1878069771069923369),(940,14362804376),(942,119310501748822),(945,119310501748820),(946,486424497843773481),(948,106115221594285),(949,114852565098906732856778781),(950,83567246254121),(952,703187724824866011978448142348),(954,3416421),(955,106114751733918),(956,99517144965268),(957,106114617516182),(958,2924885),(959,169881526370340),(960,12349284438),(961,195721458720809),(962,11363464596172608741396),(963,140200686035094),(964,2804112281281264459785),(966,16980279493),(967,140200081875097),(969,846786653651262990050518360095),(971,140200283406486),(972,119997251354087041779662873),(973,106115422945430),(975,534852968530387177594783252633),(977,37178453918277118739259428),(978,139102986444957),(979,139102516682909),(980,139102516773052),(984,140200350539951),(985,16912228417),(988,12617998511),(991,12617949353),(992,1139543209493790893),(993,106115490029737),(994,2535603290470436162648534027829268),(995,12079931429),(996,13171245515396144840740),(998,94905362591999278646181930),(999,1085478023464296593),(1001,132504104607902),(1004,139102986444981),(1005,122607426191521),(1006,93090424327065744601022489),(1007,1139531116543770772),(1008,14429913241),(1009,169890452144164),(1010,13422633001),(1012,118210252177561),(1013,31435318319780686702387225),(1015,12544222866020493598749),(1019,309521885896180460146058035245),(1021,93089686457301145810575380),(1022,12544339963460102823956),(1025,37782916828102025781076004),(1026,101166882300009),(1030,89463204168882085647687688),(1033,13209017239559184572486),(1037,139104395952333),(1038,11363757331797655191572),(1043,7969961814928219381896),(1044,122060287959193),(1046,17114325136),(1047,195720317870121),(1048,309517654655811795198910308388),(1049,12953575568),(1050,15906611418),(1051,8892375600152220139696),(1052,98960409042985),(1053,7121289985950198530201),(1054,1085498365838729361),(1056,106115624067225),(1057,999917878962077849),(1062,106115624018070),(1064,106114550341789),(1065,195720318099492),(1066,12953567385),(1067,132503030833310),(1074,31435318265738591692161032),(1075,195720317935657),(1078,3209940648153760006148),(1080,120960776314901),(1081,16980123829),(1083,12544222869320035377172),(1087,1085473625686343840),(1088,1139516820946264224),(1089,31434580337419501097484308),(1091,15237560108915654041650),(1093,93090424327067394069930009),(1096,9335119974268373172288),(1097,17114341557),(1098,84631817532119607540916232),(1100,1085473625686319264),(1104,703177749821822150881258446868),(1105,12544200349122673451028),(1106,1603340846676647977),(1107,1603350193800323113),(1109,477429394827739140),(1110,12147957910),(1111,1603340298195673129),(1112,990910679573168328),(1115,7969930299079226622021),(1119,693275741697817783197606526996),(1120,117659892261016),(1123,32644834466741869238435908),(1124,16108085439),(1125,1607849945540132934),(1126,139104395632813),(1127,1139531116745236628),(1130,120960574455877),(1131,382846104058011673),(1133,139104060399829),(1136,7121289985950198505625),(1139,118211795796121),(1145,231454446256164),(1149,869298094726381744),(1151,17114292408),(1152,8892375593004522053808),(1153,12953542840),(1154,99135754527531525246361668),(1155,17114267823),(1156,11363757328498919055380),(1157,4169234405776414842900),(1160,124825944730198607066185798),(1161,139100771778741),(1162,195720653479981),(1165,139102986395829),(1166,13171538285659498971196),(1167,1607852145100079154),(1168,240186664894157130813128720413),(1169,83568588398613),(1170,11363757331797655265300),(1172,16980222140),(1173,1139531666635063469),(1175,93089501971846010809688084),(1176,16913399917),(1177,117110606307481),(1178,16980123835),(1179,12953551035),(1181,12953567401),(1182,12544763301824874299460),(1183,990910679572783257),(1185,12544168821175697711129),(1188,16980353237),(1192,16980476117),(1193,1139531116745236680),(1196,76472674928264495027863593),(1200,1753207)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2296178,get4 s2296178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2296178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27401c805707c9 0xbdc37486e70e02 0x8bc0a3809b07a6 0x133445340398136) (w 0x26e3be83c080af 0x16ea04ec36d0a01 0x6435f40a98426 0x5e4141821e816b)) (q (w 0x232c43340bb841e 0xd42066c01b0982 0x38c08d40d1802e 0xf14436846f05ae) (w 0x143425983470b52 0x18ac31686270c5e 0x5fc2c8833b0c52 0x69c0c583790022))) (q (q (w 0x2454255803d115e 0x83c00d84c1036a 0x1ca42d1828302f2 0x183c38d85a50c12) (w 0x75c06880030176 0x6ac1bd84a881a3 0x1c7443340e389e6 0x3ae146878481cf)) (q (w 0xccc30488ab1221 0xa644418225065a 0x1ae42b740f382f2 0x40e278891c8203) (w 0x2132083c833064d 0x1a5208ac0ab05de 0x99c3e680db01be 0x584173411b8a92)))) (q (q (q (w 0x1e0a092c3290642 0x6c2d641038206 0x4d61c583408267 0x151a093c427024d) (w 0x1cb4216414580ee 0x20b411b414784ae 0x95c0a381f502c3 0x5b604a872682d7)) (q (w 0x5c626e832b0951 0x5ee1e9861d067d 0xca419182ef0eed 0x6160f983208303) (w 0x190a04dc09b0d31 0x5c0e4418783b6 0x7c083418987f6 0x62e10282e6820f))) (q (q (w 0x6120cec3230652 0x6740ad885105ce 0xa9c2ae4185854a 0x68e20388268343) (w 0x144a0dbc0450c81 0x200c3a041bb839e 0x15a0dfc4f10e3e 0x95437241c58e36)) (q (w 0x1ddc18c823c8393 0x776037873a83a7 0x79629a85370f89 0x195435787fd0aa9) (w 0x79411286110b46 0x79621d8091053a 0x24ba0f9c083117d 0xa2408d41f58532))))) (q (q (q (q (w 0xb7c28581008237 0xa1411241018a92 0x85e12a887e841b 0x872116c2990f09) (w 0x8c610b832105da 0x97c10e80c90ef5 0x8ce17382708193 0x8f61078285043d)) (q (w 0x1f4a12fc2c31265 0x8c6118814f829e 0x17c2132c1730d31 0x10ec3fb42698eae) (w 0x9fe38f822484db 0x222015c0ab0055 0x247c42942818e36 0x96612c87688513))) (q (q (w 0x147a13fc80304fd 0xc2c369428d875a 0x1a9437042958dc6 0xae620486f68557) (w 0x1bda0afc15f0ded 0x102c37b42c1889e 0xb3624886f68597 0x1bda0aec15d0ded)) (q (w 0x114437b415982b2 0xb6e1cd86f685b3 0x1bda16fc4530ded 0xe7c37b42e9889a) (w 0xc1623d86f685ef 0x1bda184c4770ded 0x11fc37b430d88f2 0xc4623e86f6861f)))) (q (q (q (w 0x1bda18ac4930ded 0xe9c37b4319874a 0xcce1d586f68663 0x1bda1a0c4950ded) (w 0x100c37b4347881e 0xd4620286f6869f 0x1bda1acc3fd0ded 0x59437b435b892e)) (q (w 0xd8e22086f682cb 0x1bda1b2c4430ded 0x11d437b4371888a 0x54e0a986f686eb) (w 0x1bda0a8c1510ded 0x59c37b414d829a 0x58e0b186f682cf 0x1bda1bbc4a10ded))) (q (q (w 0x126c37b43798932 0xdfe24e86f686f7 0x121a1c1c49f0ded 0x122c230438b8916) (w 0xc2e121830a871f 0x8c20c0c2530301 0x924125423184aa 0x34612180d08497)) (q (w 0x6fa0c4c2470311 0x14fc08041bf82de 0xb7c1b2836e8203 0xd1c0b28376872f) (w 0xe6e160855c8733 0xc821cfc2c1079d 0x59c3e983a19066 0xe7a1d1c89902a6)))))) (q (q (q (q (q (w 0xc64295439f8596 0xdec0348378874b 0xe9e1b1836e80d3 0xea617b82e906f1) (w 0xde21d5c3a706f1 0x8c0c843c58fb6 0x4a4419877707a7 0x210a1f0c24f046e)) (q (w 0xd821f3c30506a2 0x8c410b43f58662 0x5bc2e181f4842f 0x822118c24703b6) (w 0xbdc1bb4209809a 0xff649186f087f7 0x100e19d862d0c81 0x8ba118c0830461))) (q (q (w 0x1fa2117c09904b6 0x59406a80211066 0xaa06ac0ad04aa 0x394133402b8092) (w 0x1e2402982d70b26 0x12bc07180050332 0x1c6c01e81a50356 0x183c30b85a50bfe)) (q (w 0x1e8c185820f0c12 0xe92002c1750486 0x150c39c405389a2 0xe9642087d281cb) (w 0x10160a98167009d 0xde2203c8570a4d 0xc141ef4409869e 0x1ac417a83208817)))) (q (q (q (w 0x1c3a17ac15302ce 0x46a070c0df01c2 0x59c0c0440f8c2e 0x22ac1ec44119066) (w 0x23ec08f87d287b3 0x47e12682a11132 0x1562209c15d009d 0xcc445b44158582)) (q (w 0xd144658852882f 0x183a20dc5270a06 0x104419042818502 0xc8220fc2530402) (w 0x60420881530eee 0x78401e442f84a6 0x5941934015802a 0x9420680d68883))) (q (q (w 0x7be0f7821c804b 0x110e15c831906ed 0xe0a0b8c1710ab1 0x15da222c1630662) (w 0x67c164444d905a 0xdac034882c8593 0x544027436b86a2 0xd64205415182c6)) (q (w 0x64406481068817 0x1604381410784ae 0x9d4381444f8df6 0x1146141890a84eb) (w 0x3221c5c4230715 0x74c08340c983de 0x326064818104ae 0x1ada083c75d0dd9))))) (q (q (q (q (w 0x83c1064181897e 0x59416580d683a7 0xcb427984a481af 0x836107845083df) (w 0xdda228c33309a5 0x80c21644538666 0x134c0ca4203828e 0x115625c86f2832b)) (q (w 0x22b2228c33108a1 0xd941bf44578156 0x5ac381445b8612 0x1b4406486e7001e) (w 0x65628a819482d7 0x1c0c12b842d003e 0x117606486e7001e 0x974039820d0db9))) (q (q (w 0x19c370845d004a 0x1b64378819111fe 0x1c0c216801f04ae 0x9606486e7001e) (w 0xcd41be893d0215 0x2442a685930d96 0x8343a380730126 0x19543378051041e)) (q (w 0x19e430081ab0cee 0x19e2758179122a 0x3c381825711fd 0x1c02049c0c90dce) (w 0x31c1b085890f1a 0x8ec0a3806b0ef2 0x95c0ca80670dba 0x1c0c216801f03be)))) (q (q (q (w 0x941d683bb001e 0x1b9c04986e104fa 0xd2c4b086d90192 0x5ac368845507aa) (w 0x961c983be803f 0x1b9c00782030e05 0x1b4400f86fb0192 0x91400c8702803f)) (q (w 0x4a43bb4067801e 0x134c031406b84a6 0x93c28a8907069a 0x1afc03386dd0da2) (w 0x1b9c0078703003e 0x1b44127812903d2 0x1afc37380670dba 0x7c437d4063803e))) (q (q (w 0x1b74127812900c6 0x1afc36886e700ce 0x94c0944063803e 0x1b4403187770da2) (w 0x1ae03586d080c7 0x162049c1230851 0x1d6407783ff003a 0xb3c47f81290072)) (q (w 0x1efc09488ff03d2 0x1bc436e824f0072 0x3c00180670e06 0x18c376806b0dce) (w 0x16600f86bf0da2 0x16409483d3009d 0x93c0078703120e 0x1afc37380670dba))))))) (q (q (q (q (q (q (w 0xa3a031c6d1003e 0x7600e84d31292 0x13ec28d815506dd 0x1740c984d30362) (w 0x3bc00e82cf0322 0x18c02781930eb2 0x1efc48388ff0252 0x1bc436e824f0072)) (q (w 0x3c00180670e06 0x7c35f86d10dce 0x15f41ac401d80b2 0x14041c683890796) (w 0x9b437881bb0a4e 0x1c0c2a084bb09a6 0x1b2c36c86ed0e02 0x1b6414587c3056e))) (q (q (w 0xa4370806504b2 0xf8448180411182 0x21cc38081931126 0x16400f82530322) (w 0xb42014c01d0da2 0x23fc193832102be 0x3dc193403985e2 0x122202ec253046a)) (q (w 0x12fc1bf841b013a 0xccc16886ed05b2 0x20cc172831b0f9e 0x1bec20f805d05de) (w 0x6c12987030af6 0xf54278819f0a9e 0x94c01c86dd02f2 0x1c0a01cc19f0a9e)))) (q (q (q (w 0x17417880638afa 0x129a01cc3d50072 0x1b740bc8253100a 0x107400083b880bb) (w 0x1abc492855500ee 0x19e433987470c26 0x83c2a1805d0cde 0x13c401c89030dc2)) (q (w 0xeec00d82530d7e 0x502000c6dd0536 0x16c1b981310af6 0x4041aa83530172) (w 0x64c0c884bb0016 0x198432e85ab0c72 0x20c00d834507ba 0xba41d340398afa))) (q (q (w 0x176178806300b7 0x2072032c45103cd 0x134c02285270fc6 0x12ec080859d0976) (w 0x144c05280a70326 0x1bcc37683450072 0x11941f483590572 0x1941bf808306ee)) (q (w 0x59c20882bb0d96 0x1c0c370805d00c6 0xbc417682e500a2 0x436c893b1066) (w 0x94c02c801f0d7e 0xa436e86d1003a 0x5e433880888003 0x8c376841509ba))))) (q (q (q (q (w 0x1b2c36c80830322 0x10bc13c82bf057a 0x1b84107883304a6 0xbc4227402385ca) (w 0x2420786088073 0x83c0bc84bf044a 0x9e415e86d90106 0x7fc08486ed0d96)) (q (w 0x1b8401180390f9e 0xbc417280510e06 0x1b7412982d31066 0x1afc000893b0e02) (w 0x1b4400e8059003e 0x13bc0db40018052 0x220c1d783b109c6 0x12ec19784a30cea))) (q (q (w 0x2614385430dda 0x8e14181791105 0x10ec20f82bb0d95 0x1ab43808009086a) (w 0x134c19780230db2 0xf4a01cc6ed0976 0x22022c83304a6 0x1140c980390856)) (q (w 0x1b8410782530e02 0x1f02004c6dd05ca 0xcbc01186d9057a 0x94c3e786ed097e) (w 0xb94370820f1066 0xaf4227842e8073 0x1bec36e820d0db2 0xb9437080090072)))) (q (q (q (w 0x1bc41fe893b05e2 0x1b4401486dd0002 0x600e8059003e 0x1e5a004c1d30dc1) (w 0x111c1e5401d8416 0xe618c83788053 0x10543ac822902f5 0xf2a022c2c10736)) (q (w 0x11642ac405986b2 0x196199837e80bb 0xc8c19081530fa5 0x1ae0d681a280cf) (w 0x1aa03bc13506d1 0x2641e64089843a 0x40643b870e8173 0x42e10a86450d7d))) (q (q (w 0x70a091c14d0825 0xebc3874129838e 0xd641ef41318762 0x556156839a828f) (w 0x20b5c0830459 0xaf436c417b8306 0x47608e86d88323 0x11320c9c2a30db1)) (q (w 0x7ec36c419580d2 0x1ca440986148347 0x6c629f83450cb2 0xde20dbc8810db1) (w 0xf2c18283df06ae 0x5441c141bb8582 0x71e23587928387 0x77e1b782df0679)))))) (q (q (q (q (q (w 0x79e10782851241 0x3b4087803b0465 0x7a6151815f06e2 0x7c62a084f10aa9) (w 0xe0a0ffc3190731 0x77a101c1ff0846 0xa8c192420b86e2 0xc141b541fb83f6)) (q (w 0x70e18c81c2841b 0x15e2112c2e906dd 0x20f436c423b860a 0xdbc16f881a849f) (w 0x8e107802284af 0x77212cc3970ab1 0xdd41bd41dd8506 0x9b646686d884bb))) (q (q (w 0x1b8213ec2c30db1 0x14141eb428f8c06 0x7be1ca81ee8547 0x4c2138c2a704e1) (w 0x1dac3a384e309de 0x5f400d8543041e 0x4c632886af0c9a 0xed4038866107b5)) (q (w 0x1c610980df00ea 0x195c309813103a5 0xdea06fc43b0792 0x17b436c413186a2) (w 0x76600881d882fb 0x1b62109c2b50db1 0xaec36c42af855e 0xac615886d8856b)))) (q (q (q (w 0x1b6215dc4f90db1 0x67c16842bd89f6 0xb3e0cf82ce8587 0x1b620d7c1af0db1) (w 0x67c02142d189fa 0xb1e16386d88087 0x1b6218dc19f0a01 0x7b436c41eb83d6)) (q (w 0xee01d86d883db 0x1b6219ec8570db1 0x1ab436c43578cda 0xdae35886d886d3) (w 0x1b620fcc1f90db1 0x67c10343738c66 0xbe01786d8840f 0x2721c4c92b0db1))) (q (q (w 0x191c36c409d833e 0x8260cf8208872b 0x1b621ccc4310db1 0x101c36c43a78ac2) (w 0xbd617a86d8876b 0x1b620cfc19f0365 0x7ec36c41b383d2 0x7ee12f86d883d3)) (q (w 0x29e053832d0281 0x1f61d8807d0785 0xd9a0a0c4c70e9d 0x1b212fc0610696) (w 0x1d94370406d80ee 0x492196c4dd00ef 0x7920a7c323029e 0x62c09241e589e2))))) (q (q (q (q (w 0x2c01e4125829e 0x62e1508124829f 0x622150c86d017d 0x1b820c4c13f0532) (w 0x5bc0c443678176 0xb9c0b3819c8313 0x13c409b865282cf 0x1124484413782f2)) (q (w 0x5e409b89430a6e 0x4de278832f0116 0xe6a0cec37501a5 0x66c31f43b984fa) (w 0xb5c16a85bd006a 0xc5c35181ab034a 0xc8216ac6250c02 0x6dc10e82ed03d6))) (q (q (w 0x77a0f5c2550322 0xd5a0efc54f06ca 0x6ec1a442d782ca 0x19a0ddc40b06b2) (w 0x10140f4406782ce 0xc860c9827282cf 0x8f21dfc36b0649 0x1b2a11ec6e102ea)) (q (w 0x57c365437386e6 0x76c0b7803e82bf 0x10ec048827e807f 0xb64365427f853a) (w 0x9761b2825c87a7 0x1b2a1eac2b50d95 0xb6449f4097812e 0x23403d870e85b3)))) (q (q (q (w 0xf6e0ac86ca87af 0x8b21eec61303a5 0x5e40f243df8122 0xf86184836e83cb) (w 0x11020b6c16d0d95 0x1e341af43ff8fa6 0x101e449870286bf 0x82a207c00f0dcd)) (q (w 0x114164420b81ea 0x1bc41cd81bb0572 0xdbc22d812305f6 0x20b402584f70576) (w 0x1144a886f0808b 0x58c1cb837e808b 0x11641680450377 0x11400181bb0d7d))) (q (q (w 0x1cac4484045905a 0xe5c02485150ab2 0xe5c1bf812305f6 0x15dc416804b008a) (w 0x114199844c808b 0x1141668558808b 0x11602283090c7a 0xdbc18483650329)) (q (w 0x12627b8045808a 0x12402282df0ab1 0x96427b83e10e9a 0x1260428420808b) (w 0x20ea029c20100a5 0xbdc1b7412382ca 0x11420787028377 0xbdc1e283fa84b3)))))))) (q (q (q (q (q (q (q (w 0xb7e0cd870e859b 0xf16056835107c5 0x74a1f0c2470001 0xa0604181790502) (w 0x1bb415c80810051 0x74c307871b0502 0x1b7437081790106 0xd943ec83690d7e)) (q (w 0x1e9c365841509ba 0x96412b839b054e 0x7fc16589528103 0x96412b83650102) (w 0xf7c3a583c08103 0x10c08742818122 0xa9c0044043857e 0x90432b83290c26))) (q (q (w 0x5e404882810782 0x1b7437986ed0de2 0xccc21380430d96 0xc343e9836d06ee) (w 0x5940ff825d06f6 0x9641b487d90102 0x19a021c25706ca 0x22033c259054e)) (q (w 0x90432b80670c26 0x5e404882810782 0x1b7437986ed0de2 0x1f6404083690d96) (w 0x95c1b2825903fe 0x9643d2804306a2 0x1022004c25706ca 0x68412c404386ea)))) (q (q (q (w 0x1bca033c25706ca 0xc6409983ad0086 0x1b84141888b0c12 0x1b741f0836900ce) (w 0x95c1b282590fb2 0x2435f80810de2 0x1bb2021c0450e06 0x183c38d80430302)) (q (w 0x19c37082831116 0x1b74378817907c2 0x1f6404080090d7e 0x95c1b2825906d2) (w 0x10e46b80008013 0x116307871b0301 0x85402287c70001 0x1b4415a88e0808b))) (q (q (w 0x68c04887c70d96 0x11405d8221043e 0xa1c02186bf042a 0x11610780090e02) (w 0x1c0c10688870de5 0x150c1078045081e 0x1afc00d80090e02 0x6c437940458086)) (q (w 0x1c0c10684bf00cf 0x7940f44081881e 0xdec19983e905ce 0x1854379418186fe) (w 0x1c040c0846506ea 0x33c1bb41818012 0xa94119810d0666 0x60436580ed030a))))) (q (q (q (q (w 0x114370808102ca 0x11602186bf0cb2 0x13c40bc844907bd 0x12fc1f380668103) (w 0x1bb402186bf0692 0xfb441486f280cf 0xb5c37080df07d2 0x2040338703081e)) (q (w 0xdc421186cb0122 0x1c0402186bf008a 0x10e376832f0012 0x1b2a022c3750789) (w 0x1b9c1e481b30876 0x1afc09b800307f2 0xf0437086f3008a 0xcbc00487010e6a))) (q (q (w 0x11632686090dda 0xd9a033c3750261 0x43420782b5054a 0xdc418484270e06) (w 0xe4c25f89048103 0x1bcc1f6808106fe 0x1b2c0ac837100ce 0x11403983fd0122)) (q (w 0xeec02186090c6a 0xf3a021c6ed065e 0x2354432404586c6 0x1afc05a801702ea) (w 0x1cc02283e90596 0x1c0c1b184bf0dce 0x19e3798345081e 0x65c09780650899)))) (q (q (q (w 0x2d41f9801702ea 0xc2437382910d7e 0x102c03386f306c6 0x1bb402186f10692) (w 0x24380840f0e06 0x194165819480cb 0xc2402186f106c6 0x1132032c40f0e06)) (q (w 0x1c0c1848347088a 0xae401c4067881e 0x1afc00186f106c6 0x1b9c184806500ce) (w 0xd8201cc40f0e06 0xc378834b01a6 0x60c37380270d7e 0x1fec195877e804f))) (q (q (w 0x1b2c1a5808306c2 0x97c0ae80610976 0x110c1bc8305004e 0x103c38183190572) (w 0x5d400487010522 0x1b9c35f80030de2 0x5d44388196804f 0xdba030c3f3002e)) (q (w 0xa44030812f07f6 0xc1437980030de2 0x9c37680090e02 0x103c38180b50072) (w 0x1e62030c6bf0dce 0x5c0ba82190436 0x544364065899a 0x183c2ed85a5017e)))))) (q (q (q (q (q (w 0xfcc26680170c22 0x19c185828e80cf 0x143c0328197010e 0x5c0ba82910372) (w 0x1b9c2078703016a 0x1b82032c6bf07e6 0xa8200ec30b003a 0x176c1f98197010e)) (q (w 0x16940c781d50c22 0x5c26681750c1e 0x74401d802c80cf 0x183c2d2818f101a) (w 0xd6c032804f003a 0x145c36580610682 0xc1418786f307e6 0x9840ba80090e02))) (q (q (w 0x1afc00b82150306 0xe401386ed099a 0x1b9c2078703016a 0xdfc0978066805b) (w 0x1afc00487010522 0x183c2d28015005a 0xe401386ed099a 0x1b9c2078703016a)) (q (w 0x5601c86f30376 0x9e1ac83a906dd 0xb401380150039 0x1afc00186f10072) (w 0x1c0c05a818304c2 0x89410a86e7081e 0x1b9c35f80030de2 0xba416640158072)))) (q (q (q (w 0xeb429386f103da 0x1d9438284dd09e2 0x2438086030dc2 0xdbc17b86f30dce) (w 0x1c0c00081750072 0xe1c3cf401d881e 0x5440e183fb061e 0x1c0c1a3801d0a1e)) (q (w 0xdbc17b8015081e 0x8fa00ec34b0072 0x47419e882d0156 0x33426e84f10a56) (w 0xcb42914027868a 0x135c01385030c06 0x1c04373801d0dda 0xbdc37980150012))) (q (q (w 0x40c1803906de 0x8ea00ec40f0e06 0xe3428785270396 0xbdc1c1837902a2) (w 0x741a8830506de 0x103c3818039002a 0x89c0438598803b 0x1c3a013c29b028a)) (q (w 0x82c365402d915e 0x18616c86ca8073 0x1b82032c44b0d95 0x19140b540678516) (w 0x93411c40818dba 0x42c1fb81f2810f 0x9341d140b58d7e 0x33e27285c8819b))))) (q (q (q (q (w 0x1b2a06fc25b0315 0x1e438040ed8222 0xc7a03cc2150aca 0x1e1c178836b0186) (w 0x18c10982510f1e 0x1594380872700f2 0x105c3764063842a 0x31c1d683c1078e)) (q (w 0x22b4379834b018a 0x1bc403982510fc2 0x58435786510132 0x4d41fa407984a2) (w 0x8403586630696 0xcf429584d7068e 0x15541f284dd0666 0x584025816300f2))) (q (q (w 0x103c373870308ae 0x10ec00f818304a2 0x1a4436580990de2 0x1b842a18727012a) (w 0x8542b287010552 0x7e200fc17d00c6 0x153c2c3827505ea 0x1bec1f286e70426)) (q (w 0x11616580448043 0x1b9c00b82691019 0x14bc3f781068097 0x1ae04181f480c7) (w 0x1c0a03cc2010245 0xac42ae40c3860a 0x31e17d8702818b 0x1c0a083c2af0d95)))) (q (q (q (w 0x594101410d8f62 0x2402088c3470632 0xcc070411d85ee 0x42c4a489588247) (w 0x83c08482790306 0x3f409180fe825f 0x4c622c83a68247 0x1761b782d100b9)) (q (w 0x3c38182f90031 0x4d626e86bf048a 0x111c09a80c50dc1 0x2cc02e88db00ba) (w 0xf8a02ec0030de2 0x1c0a057c0af0622 0x10f408940c58612 0x2cc18380148227))) (q (q (w 0x162c38083e5048a 0x8441db40158e02 0x100c2c8811901ba 0x69c0ec84ab05c6) (w 0x130409484f309ca 0x20c0b7801b10ce 0x1c6c2d286090e52 0x75c001806b0c1e)) (q (w 0x1c0c00a805d0032 0x42206ec245001e 0xc5c06e82630592 0x62403585a30c46) (w 0x12c410a83070d96 0x1740eb80030de2 0x3c3818019002a 0x17206ec149048a))))))) (q (q (q (q (q (q (w 0x1c0c00c801501a2 0x1a943708245001e 0x37400186f1002a 0xc1c12c86fa81a3) (w 0x1aa06ec01501a2 0x17426e816f0e3e 0x5400186f1082a 0x1c0c00c84cb01a2)) (q (w 0x46606e8245001e 0x46436580050555 0x75c25880dd0996 0x1374122801900ba) (w 0xc37880d1082a 0x160078703002a 0xd8c07280910de1 0x2e200ac4b10856))) (q (q (w 0x1a5c35740198596 0x2e61a380d480bb 0x222035c24700d5 0xd1c0e1408984aa) (w 0xfe14c803e81a3 0x33a06ac53f0281 0x83c0ee40cf8a96 0x46614d81be81bb)) (q (w 0x1c2072c28701c9 0x15c43814071814a 0x4d62878702814b 0x1c0a09bc2f10e05) (w 0x1214381414185d6 0x5662408702828b 0x1c0a0b0c3030e05 0xbcc38141638602)))) (q (q (q (w 0x5be17f870282d7 0x1c0a0c0c2fd0e05 0x15e43814185861e 0x62e2ba87028313) (w 0x1c0a0c7c5770e05 0x158c24441958ae6 0x3a607486ca832f 0x1b2a082c1050d95)) (q (w 0xadc3654095812a 0x69e15f86ca8343 0x1b2a0d8c2c50d95 0xacc36541b3854a) (w 0x55e0ab86ca8373 0x1b2a0adc15b0d95 0x52c365403b8076 0x6ee1b886ca8297))) (q (q (w 0x1b2a0aec15d0d95 0xb1c365414d829a 0x43e08786ca837f 0x3c2077c0f501dd) (w 0x3d404f40f181ea 0x70e07a82c2813f 0xe3a0b4c0f502d1 0x3d416741cb81ea)) (q (w 0x3d607a82c883b3 0x62a079c01b01e5 0x23240c741dd826a 0x31c11b41e5832a) (w 0x7d6074827283db 0x7e604b83d30799 0x8061a283f306a5 0x80e0ba87c9095d))))) (q (q (q (q (w 0x43a030c2cb00c1 0x30c1f1410f8076 0x69c2af420b86b2 0x8462158437041b) (w 0xa9c09283e10d7d 0x1f7a092c2410dc2 0x24a0b8c44702e2 0x4dc0c540938256)) (q (w 0x19e03387008257 0x33204ac0950455 0x4dc0c742158342 0x33404e82128433) (w 0x191436882490dce 0x86e00488350d7e 0xb2c082842508c5 0x40a082c383025a))) (q (q (w 0x2ac08281850a82 0x11041ff81a30a42 0x24380838d0856 0x41610b827902ca) (w 0x4b621187e1032d 0x87e082813705de 0x155435786731149 0xe0c37682cb0de2)) (q (w 0x1504199821f01a2 0x41409b883305da 0x1374215821704f2 0x59400487010482) (w 0x2560d0809481a3 0x34636880d10435 0x7c1b780090139 0x1b4406886e71072)))) (q (q (q (w 0xe0a068c21b071a 0x20cc1778333025a 0x622082c165026e 0x5ec068412d826a) (w 0x7c42ee80c081a3 0x30638086ed0dba 0x62635f80030dcd 0x1bc2066c2130199)) (q (w 0xdbc00f818906c6 0xe3418d838d019a 0xc6c066421b8012 0x101210fc38d0012) (w 0x1bc2096c315025a 0x186a021c3630086 0xff407286e10326 0x10941b1809d0222))) (q (q (w 0x34426e842b106a 0x24380821f0dba 0x31c00a86e08223 0x1b9c10d818f0dba) (w 0x1c0406884dd0432 0x560dd84230012 0x44410f80430db9 0xdbc0688015081e)) (q (w 0x30c0a34015871a 0x3460bc88308087 0x4b20a3c0c30329 0x62a096c40502d6) (w 0x65c052416b82c6 0x541c185270846 0x4c609887a88377 0x157210dc1bf0ab9)))))) (q (q (q (q (q (w 0x4dc19342218372 0x8ee10283268473 0x862122c0c3031d 0x41c0fa4257818a) (w 0x24a4032836e83eb 0x5be0b781f484b3 0xe820fac15b009d 0xe540a5815b06d6)) (q (w 0x8cc074804e84bb 0x6ee0dd837681d3 0x882106c1df0419 0x6cc137422183be) (w 0xe9419342338282 0x97e09b815704aa 0x11020e4c1b30391 0x2ac3cd426184aa))) (q (q (w 0x95410b83ff0386 0x85e09b893a8157 0xffa134c1850431 0x772015c02b05ca) (w 0xf9437341818302 0x1b72137c01d03bb 0x9be137816d82da 0x1bf410dc1df0435)) (q (w 0xec01c80ec84e7 0x4340b78073009e 0x184c3708227020e 0x13241018679041e) (w 0xee2658175065e 0x1c02076c21b0ddd 0xec26e80390abe 0x1b74258827301da)))) (q (q (q (w 0xa5201dc3db003e 0xec08381bf0efe 0x1b740ba80ed065e 0xee13984cb003e) (w 0xdec16d80c506dd 0xec1a3803906ee 0x184378403987b6 0x1b7400e86e70072)) (q (w 0x1b4a01cc26f003e 0xe613780390436 0x77c01dc1b10ab9 0x1bea030c6dd0e02) (w 0x2ec307871b0b7e 0x18438082210dc2 0x9bc030801d0072 0x1435f40398da2))) (q (q (w 0x6241b986f080c3 0x18603086dc81db 0x1b72076c6e701da 0x77c35f803b000a) (w 0x3b601c80ec820f 0x574027813502d5 0x12c376410d829a 0x434221404b8fca)) (q (w 0x1afc37883d30096 0x3b401c81dd0312 0xe437381070e02 0x90c0b640398da2) (w 0x92435f86e70072 0xe636886e70072 0x5a2025c24f06dd 0xd8c049837b00d2))))) (q (q (q (q (w 0x82c1ac83a906de 0xaf41c840698186 0x31402f836f01a6 0x110c18c812102d2) (w 0x24e063827680bf 0xa32063c3430f3d 0x1b7437986ed0122 0xd2c26a80bc81db)) (q (w 0x1bec0f1803d0016 0x1c6c37983c10dda 0x74367860f0b4a 0x23c30886550122) (w 0x1b9c01c86dd02ea 0xfa41a380ec8017 0xe436e84b10016 0x5d4047400b8dce))) (q (q (w 0x2e00586f0811f 0x2f63f286b70dd9 0x2c1a880c31051 0x7b2005c6e71072) (w 0x40c2a186e104a2 0xe414b801f0876 0x3b600586f10dce 0xeb404d83ed01f5)) (q (w 0xe4c1c1409b865e 0x140c0e7851902a2 0x30c1a88147031e 0x1a4c0d5809b0de6) (w 0x19dc33986010caa 0x13ac0b982650cf2 0xcc426a806c8137 0x5ac0a881ad009e)))) (q (q (q (w 0x941af406d868e 0x2dc26a834b0ce6 0x75c22b806d0a06 0x7c00486fb09d6) (w 0x1bec04d86ed068e 0x7c0eb82930012 0x2410386cf0d36 0x1b9c01c801f0e02)) (q (w 0x624076800b0de2 0x7437d400b8de2 0x24a00ec5890dba 0x115c37581d901e2) (w 0x26400f80450132 0x2c3738039003a 0x1cc436e401d8a9e 0x1b9c00e80258486))) (q (q (w 0xac41cd401d8016 0xa4195820280db 0xb44370836f041e 0x105426e82cb00da) (w 0x1cc037822c80db 0x12c4380806d073e 0x2c00e80390dba 0x62036c6e70996)) (q (w 0x1c0402282c1066e 0x2c00e806d0132 0x11600486fa8033 0x9400e80190e02) (w 0xe0a00cc00b0dce 0x8fc05880f7030a 0x35437682b90632 0x225200ec6f30df6))))))))) (q (q (q (q (q (q (q (q (w 0x17a012c01707e6 0x63c02fc0c5044a 0x1a0c2d580250dda 0x4f40c58503003a) (w 0x1bec03486f30d7e 0x12c0628194804b 0x12e0b18161009e 0xae4036c3a90755)) (q (w 0x140c05280d50dda 0x187c19987290096 0x5840b18317009e 0x1afc09e802505a6) (w 0x9637d80690de6 0xd52025c04b0315 0xd1410080bf014e 0x1b2037c01707e6))) (q (q (w 0x17e15c831900be 0x1a042d5863b00dd 0x3540ea81e10d06 0x17c26086ed004a) (w 0x1a4379804b0a06 0x1afc09e800b0df6 0x9601c86e70032 0xb4c0c585030039)) (q (w 0x19e43948625062e 0x1bec03487830cde 0x1afc09e802503ae 0xa5c00580190b12) (w 0x643b680390dce 0xee4380401d8dce 0x21b403a80a8804b 0x66c2c880e11156)))) (q (q (q (w 0x38c25481870332 0x17ec3ba85f3034a 0x13c310862300a2 0xb4c0b083170496) (w 0x5cc09e816b0316 0x13ac265829303ae 0x10fa025c1470de6 0x79402681cf0186)) (q (w 0xeec28a804b0a22 0x1140aa86e10eda 0x18401286bf0e02 0x1b9c00c801d0016) (w 0x2e0bd86d10072 0x97200cc01f0d7d 0xdaa00ec3d504aa 0x4dc192802584d2))) (q (q (w 0xe600583d502be 0x1e0a022c2330dc1 0x1f74025c60f0e36 0x2c09b8854809b) (w 0x1afc085804c80a3 0x1c04378829b00a2 0xe436e81790da2 0xcfa026c00b080e)) (q (w 0xddc06b838106ba 0xb2c04b825503f2 0x80a028c3d302be 0x16dc316865f0676) (w 0x340d5837d006e 0x16842fe8011002e 0x132c0ed80d111e6 0x36278829b02f2))))) (q (q (q (q (w 0x163c35d804b004d 0x14435f810b001a 0x1b740bc86d10e02 0xeec01c800b060e) (w 0x360058407009a 0x5d426584e704fd 0x8e2013c6fb0023 0x59437d81a304aa)) (q (w 0x9fa01bc00b0d7e 0xe0a01cc4f10982 0x30c1a78379025a 0xc6432a80130de6) (w 0x235c11386ed0c22 0x1bec01c80370c8a 0x1f1c14e80110122 0xde368800b0dba))) (q (q (w 0x1bc401b84070015 0x8e201bc00d0e02 0x1afc0b28255004a 0x39c11340258016) (w 0x1b7414e86450106 0x1b4400584070f8e 0x140c06a86f28073 0x135c1a485250086)) (q (w 0xdda021c6d10dda 0x149c09a840500b6 0x68c02182b90632 0x1ca401c84dd1262) (w 0xa7404182270c12 0x101c36e87c70c8a 0xdc006800b004a 0x3c2012c7010da2)))) (q (q (q (w 0x70c104809304ae 0x4dc19383230156 0x4dc020816504aa 0x94006800b0d7e) (w 0x1b740738080806f 0x9401b84f10da2 0x4dc020800d0e02 0x4d4095400d8016)) (q (w 0xde09b800a804b 0xc9201cc3190375 0x43a020c15f0366 0x85c0064043824e) (w 0xc541df400d8016 0x8640c88389030a 0x2c006813704ae 0x1361cb800c8097))) (q (q (w 0x340258009033d 0x28c32a804880b7 0x13ac1f786090c22 0x1b74378808103b6) (w 0x12636886fb0de6 0x1bec36e82310dd9 0xe141bb82b90da2 0x13402484150626)) (q (w 0x69c153831d0dc2 0x91435f804b00b6 0x2c09b8255049a 0x2c129800d0012) (w 0x3636784a68017 0x2e01b800b046d 0x193a01bc6e70f66 0x6fc2ad855d00ca)))))) (q (q (q (q (q (w 0x12e2c6800a8093 0x12637380370092 0xed40f085030b89 0x1361698161062e) (w 0x4d40a280c70965 0x1340c5818f0a06 0x72c21183e2809b 0x12ac195804d073a)) (q (w 0x1b842ac80db0982 0x1bcc1cc82bb015a 0x1bb40a183bb0df6 0x14bc2c686bf00c6) (w 0x1c6c31181fd0fde 0x168c39485a70caa 0x24430486110c1e 0x5d40248143011e))) (q (q (w 0x20e436e801b0962 0x6437380370016 0x2544017832c8033 0x1b9c01b86f10dba) (w 0x7ec35f402f8032 0xdc00c86f1005e 0xbe09c80368033 0x157426e81b900ed)) (q (w 0xdc373802f0ab2 0x384171402f8dba 0x6c2608129115e 0x183c38d86090e52) (w 0xc401a8117011e 0x7f407f83170066 0x18442d185a70c46 0x75c0478091086e)))) (q (q (q (w 0x71a018c2930286 0xb8c33785370cb2 0x1a8c0e0882f036a 0x188c2fe83170a7a) (w 0xfa420088f30de6 0x5cc0eb89530fca 0x6c149800b0286 0x3aa01ac63d09ba)) (q (w 0xa4039832b0892 0x18f401a840d119e 0x2544131817309ba 0x1afc37d810901ea) (w 0x1b7401886f10b1a 0xdc017800b1072 0x1bea014c6e70032 0xec2ad80650c7a))) (q (q (w 0x96401d402f8362 0xc601b80290362 0xc5a01ac04b0dcd 0x1c9c16980730e2a) (w 0x10dc0a1838b031e 0xb5433c403b8016 0x18f420c882f0093 0x246c2ac86e109ba)) (q (w 0x1bcc1f583ad0076 0xa4c0a1817303ae 0x115c12887e10016 0xc401486f10df6) (w 0xd435f86e70032 0x1afc0148731006e 0x1c6c07181228077 0x194c06785eb0c02))))) (q (q (q (q (w 0x1b841e1864d0cae 0x1c9c489850300e6 0x5cc1c584c1032a 0xeb400583eb086e) (w 0x1f416f404b8de6 0xce43008655034a 0x231c33c8677066a 0x18f420c84c1105e)) (q (w 0x246c2ac86e109ba 0x1bcc1f583ad0096 0x1f84005843702e6 0x75c37886fb08ae) (w 0xc4149800b0286 0xdc01d82410dce 0xd435f80290032 0x6601486bf0e62))) (q (q (w 0x5c2014c27d0211 0x10643ac82290092 0x25242ac84dd0c7a 0xa4149817303ae) (w 0x130408482ad0dc2 0x10a40b080ee8053 0x156431e8159031e 0x42415680291292)) (q (w 0x1bc401a802f0df6 0xc0a482490dba 0xdc00586e7000a 0x5ec36880190166) (w 0x6a407c826a8007 0x660648002800b 0xc8a014c25f0df5 0xa4001402f834e)))) (q (q (q (w 0x95401781cc8053 0x2c0148157026e 0x45402740298006 0x95409b821d0476) (w 0xc637d802f804a 0x2b426d83d90de5 0x240c11a86e10142 0x140c2328519091a)) (q (w 0x4dc12a812b0432 0x76c01f81ab0066 0x196430086930da2 0x245433786790ce6) (w 0xa6401884eb097a 0xa436e801b02f2 0x6600c80030016 0x64014c4070005))) (q (q (w 0x1574032863c8033 0x4840fa40318ab6 0x6cc0c08325031e 0xc437d40338282) (w 0x11201ac1a70063 0x60c085803501ba 0xc00086dd0032 0x48c10886f0806f)) (q (w 0x20c09f8299025e 0x1afc03586110b4e 0x3640fe86f08077 0x1b8415382710212) (w 0x137427981370076 0x169c38d88af0d1e 0x4fc04186110c1e 0xa6426086bf00d6))))))) (q (q (q (q (q (q (w 0x64001800b006e 0x3a201bc0010dba 0x6cc0198181040a 0x161c10786fb0dc2) (w 0x42c278829b036a 0x462019c1830e02 0x60c380810b0872 0x426080370066)) (q (w 0x64001800b0dba 0x21403e81008033 0xa400c4033886e 0xde0e2860e8033) (w 0x1902019c3f70065 0x4e42ae403b85ba 0x1c0400c800307aa 0xc00c81ea807f))) (q (q (w 0x175c2cf81f2808b 0x1afc12383f709ea 0xc0058437026e 0x437881750d7a) (w 0x1c04022803f0dba 0x1160c88130807f 0xfc38080190006 0xbc001403f8052)) (q (w 0xfc00585870df6 0x64c49b402f8d7e 0x56c012804e8093 0x4dc0d183250296) (w 0x6400183d50df6 0x9601f800b0b0e 0x382025c3210dc1 0x138c26084ab000e)))) (q (q (q (w 0x1c6c2a180e50226 0x3f42d186af0c1e 0x18442d387710872 0xfc14e8175044e) (w 0x36409b804b0016 0x89c30885a701fa 0x640008175048e 0x2c21c813f0006)) (q (w 0x94041803f053a 0xe01486dd005e 0x12fc14483bd0045 0x5e400d80030182) (w 0x1c02003c32f0dba 0xc00786e7006a 0x6608486f08017 0xc2a084350205))) (q (q (w 0x7241fe40258536 0x5e405d82270dc2 0x1b8410780068053 0x21fc0ff81b30dda) (w 0x184c01482410216 0x1e0c08186790856 0x1504278854f0306 0x940af83bb0536)) (q (w 0x1bec36e80010016 0x1e001800f0dce 0x1d02012c57d0005 0x1a1a014c29b006e) (w 0xb942fb804103a2 0x83c02b86e10cf2 0x1afc08580170052 0xf4c22186ed00a2))))) (q (q (q (q (w 0x1bec378802502be 0x60c001800f0dce 0x1c36e800b0002 0x1c6c1d8802c800f) (w 0xcd419c813308ce 0x74c01186090c1e 0x130404881790006 0x7dc01986be8017)) (q (w 0x5dc45786f309e6 0x195438d852f105e 0x4941ef86110c1e 0x4260800b0dc2) (w 0x3c37386fb0012 0x1c0436e80070006 0xcac4a483ca8017 0x5e4307871b0956))) (q (q (w 0xb842ce40238982 0x166435181990236 0x19e430b8601000a 0xa640bc88670cde) (w 0x23410780030a92 0xd342c8400580f6 0x4cc4558780804b 0x139401284ab0cde)) (q (w 0x23403d800509e6 0x5e43b1802303a6 0x8e26080030de2 0x219c00283dd0cf1) (w 0xf5c079400582f2 0xa8c1d9800509ca 0x1bcc234834503de 0x1bb41a488e707e2)))) (q (q (q (w 0x130409782550046 0x1b842a4820f0002 0x1bc400c8009054e 0xc00786e70df6) (w 0x1c0436e80070036 0x954015400b8016 0x1afc0ff81650596 0x1b8430986f100d6)) (q (w 0x19e421584390876 0x1b9c3c18103000a 0x15042788299001e 0x40c186fb0006) (w 0x1e36e80070016 0x1b9c00388730e01 0x15f4005c003001e 0x1640cb40198006))) (q (q (w 0x110c1bc80d302a6 0x14c10f82b9013a 0x2400380030632 0x103c00140238032) (w 0x7fc0888052804b 0x10ec02e81f08053 0x37c033800309e2 0x1e40d0800b0a9e)) (q (w 0x6401486ed000e 0x1bc416583d08053 0x96c00c81650052 0x10ec0814029800e) (w 0x37c03380030a82 0x25400586d10a9e 0xa6003825b0052 0x1afc014822f0de1)))))) (q (q (q (q (q (w 0x1a014c025000e 0xae00c8025042a 0xa7c21d81030001 0xc00585410056) (w 0x57c1e98442805b 0xde40ce8058805f 0x21a019c3190572 0x27429380b1039e)) (q (w 0x10143e98033032e 0x10ac221837902a6 0xc2a0854f0206 0xae418c80290166) (w 0xa7c00380230da2 0x9401686f1005e 0x472011c00b0032 0x16445880af0fa6))) (q (q (w 0x141c325403386b2 0xd1410080d500e2 0x1b8401986f307e6 0x10cc08f87290c76) (w 0x40c33786770856 0x1b4426b80170f06 0x150429d84bf02f6 0x6401280290006)) (q (w 0xb437880230dda 0x2c015829f000e 0x14540cf40078df6 0x3c37381a7000e) (w 0xc2bd87010006 0x15ec001400b800e 0x1449a86e08033 0x1b74001800f0dce)))) (q (q (q (w 0x4380800709d6 0x1b9c38088730016 0xc2bd8003001e 0x4142294005800e) (w 0x10ba003c4411066 0x6441cd400b8322 0x1ee40b340238e02 0xa6172823e804b)) (q (w 0x64015c0050045 0xb9401286fa805b 0x4ec02a40258326 0x129a019c8a1008e) (w 0x1b8401981750aa6 0xf40c681bd004a 0x183c2d385a50e36 0x20c00b82270c22))) (q (q (w 0xb435f86ed048e 0xac1838005053a 0x5e00081750fca 0x20cc199804306fd) (w 0x1bec0d1832505ca 0xf4c1ea815f005a 0x1b7200bc005002e 0x5e002801702fa)) (q (w 0x140c065827b0965 0x13741958527079a 0x110c26088670956 0x5d400d82b90306) (w 0xcc0a740358632 0xd0c0bf832b06c2 0x140c25984b50956 0x5441b85270976))))) (q (q (q (q (w 0xc6401a842b06c6 0x6c15c83070346 0x18442d386090e52 0x89c307871b0b4a) (w 0x1afc12381750106 0x1b84015829d0002 0x5f436e802d004a 0xb437d8005002e)) (q (w 0xbc01686fa802b 0x1a00ac017002a 0x6437d81a304aa 0x59416580050046) (w 0x1e001840f002a 0x1b7410984b70e01 0x54c1b581ae802b 0xc00786e7000a))) (q (q (w 0xb4c0708266802f 0xd3c057836b064a 0x1b9c00286ed0de6 0x137c0018549001e) (w 0x228c00b86fb09d2 0x157c367842b02ee 0x137438081910012 0x235c14280850306)) (q (w 0x1b9c00a820f0c2e 0x5e0028003001e 0x5c38080090019 0x184430786550e36) (w 0x540ba823d0c12 0x3c37380050d7e 0x1b8400081830006 0x93404f822a8013)))) (q (q (q (w 0x3c37380050426 0xea006c003000e 0x5dc0998503075e 0x68c18c84c10a4e) (w 0x1b9c0ba80050df6 0x5e3768003001e 0x235c32a871b0026 0x183c26e84e309de)) (q (w 0x39435f86090c22 0x1b740488011047a 0x4004843b001a 0x1b9c00280490dc2) (w 0x88a004c003001e 0x1b8426e820f01ce 0x1c040248175041a 0x1b9c00a808b0002))) (q (q (w 0x1afc0028003001e 0x934010400d8012 0x3c3738005019a 0x10c41940118006) (w 0x68c18c832506fe 0x235c376857b0df6 0xf5421580110dba 0x1b9c004815f000a)) (q (w 0x1afc0068003001e 0x228c00b40138002 0x138c27786550e36 0x184430784dd09ce) (w 0x1cd407288d70c12 0x4c00886dd0116 0x435f800d0dc2 0x640f486fa8023)))))))) (q (q (q (q (w 0x57c002801105ca 0xc00786e70012 0x22401c4009801a 0x2f417682ef068e) (w 0x1c0401381a304c2 0x183c38d8255036e 0x3c3738165047a 0x43e386dd0006)) (q (w 0x740028009003e 0x24001800f0dce 0x3c37382d7000a 0x2600280090006) (w 0x2f41a380b90375 0x20cc177871b0666 0x74c0d182610c1e 0x1b8400e8091004e))) (q (q (w 0x1b9c0b287c706ae 0x7c36e8003001e 0x1c02006c001000a 0x140b2800d036e) (w 0x904001800f0dce 0x334010400d8012 0x1b9c00281830c8a 0x1afc0048241001e)) (q (w 0x460008003001a 0x54380800b0215 0x1b9c002800d0022 0x260048003001e) (w 0x1e00480070de1 0x1afa004c0030afa 0x3c373800503d6 0x2e00487010006)))) (q (q (q (w 0x1c040c885810061 0xc00786e70012 0x173a006c007000a 0x184403f85a71142) (w 0x1b8411e828503ce 0x175c05a80a10052 0x19143f584f50672 0x9b426086dd0f8e)) (q (w 0x10dc04285810df6 0x2c05983f7001a 0x3c37380050e02 0x2400081830006) (w 0x243804001800e 0x103c0028044800f 0x437880070006 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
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
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h60 h64 h81 h91 h105 h122 h123 h124 h125
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u7 := Z300
  have u71 := Z301
  have u17 := (R u81 Z811 81)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u89 := (R u121 (R u91 (R u81 Z1276 81) 91) 121)
  have u113 := (R (R (R (R u121 (R (R Z2945 u89 89) u105 105) 121) u122 122) u123 123) u125 125)
  have u82 := (R u113 (R u81 (R u65 Z847 65) 81) 113)
  have u83 := (R u113 (R u81 (R u65 Z853 65) 81) 113)
  have u85 := (R u113 (R u81 (R u65 Z856 65) 81) 113)
  have u49 := (R u113 Z2488 113)
  have u114 := (R u121 (R u113 (R u81 Z2523 81) 113) 121)
  have u115 := (R u121 (R u113 (R u81 Z2529 81) 113) 121)
  have u117 := (R u121 (R u113 (R u81 Z2532 81) 113) 121)
  have u50 := (R (R (R Z4155 u60 60) u114 114) u124 124)
  have u51 := (R (R (R Z4159 u60 60) u115 115) u124 124)
  have good : Claims4 f s2296178 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u17 17) u33 33),Z1226,Z2253,Z3534⟩,⟨Z451,Z1504,Z2420,Z3791⟩,⟨Z681,(R u91 Z1597 91),(R (R Z2804 u114 114) u117 117),(R (R Z4165 u60 60) u124 124)⟩,⟨(R (R (R Z938 u3 3) u17 17) u27 27),(R u101 Z1932 101),(R u64 Z3272 64),(R (R (R Z938 u3 3) u17 17) u27 27)⟩⟩,⟨⟨Z185,(R Z1311 u58 58),Z2299,Z3615⟩,⟨Z493,Z1527,(R Z2487 u128 128),Z3854⟩,⟨(R u71 Z740 71),(R Z1654 u128 128),Z2901,(R u71 Z740 71)⟩,⟨Z1079,Z2052,Z3331,Z1079⟩⟩,⟨⟨Z293,Z1394,Z2356,Z3665⟩,⟨Z572,Z1543,(R u51 (R u50 Z2651 50) 51),Z3961⟩,⟨Z772,(R (R (R Z1763 u66 66) u97 97) u114 114),(R u57 Z3106 57),Z772⟩,⟨(R u7 Z1143 7),(R Z2138 u58 58),Z3386,(R u7 Z1143 7)⟩⟩,⟨⟨(R u71 Z365 71),(R Z1446 u124 124),Z2377,Z3724⟩,⟨Z609,Z1569,Z2757,(R (R Z4062 u60 60) u124 124)⟩,⟨Z801,Z1866,(R (R Z3209 u122 122) u125 125),Z801⟩,⟨Z1199,(R Z2218 u105 105),Z3445,Z1199⟩⟩⟩,⟨⟨⟨Z61,Z1231,Z2260,Z3563⟩,⟨Z455,Z1508,(R Z2434 u103 103),Z3805⟩,⟨Z693,(R u64 Z1610 64),Z2821,Z693⟩,⟨Z978,(R u101 Z1937 101),(R u64 Z3279 64),Z978⟩⟩,⟨⟨(R (R Z189 u66 66) u67 67),Z1326,(R (R Z2325 u105 105) u125 125),Z3632⟩,⟨(R (R Z519 u3 3) u27 27),Z1531,(R u50 (R Z2564 u49 49) 50),Z3873⟩,⟨(R u71 Z748 71),(R Z1658 u128 128),(R Z2910 u128 128),(R u71 Z748 71)⟩,⟨Z1101,Z2056,Z3338,Z1101⟩⟩,⟨⟨(R u71 Z320 71),Z1411,Z2362,Z3689⟩,⟨Z577,Z1547,(R u50 Z2659 50),Z3976⟩,⟨Z777,(R (R (R (R Z1814 u67 67) u97 97) u103 103) u115 115),(R u57 Z3118 57),Z777⟩,⟨Z1151,(R Z2143 u58 58),Z3403,Z1151⟩⟩,⟨⟨(R u71 Z369 71),Z1471,Z2388,Z3756⟩,⟨Z628,Z1582,(R u50 Z2765 50),Z4077⟩,⟨Z805,Z1870,(R u64 Z3219 64),Z805⟩,⟨Z1209,Z2223,Z3456,Z1209⟩⟩⟩,⟨⟨⟨Z158,(R u57 Z1245 57),(R Z2272 u124 124),Z3569⟩,⟨Z459,Z1513,Z2462,Z3823⟩,⟨Z704,(R u64 Z1619 64),(R (R (R Z2855 u103 103) u115 115) u117 117),Z704⟩,⟨(R (R Z1017 u82 82) u83 83),Z1957,Z3317,(R (R Z1017 u82 82) u83 83)⟩⟩,⟨⟨Z261,(R (R (R Z1339 u82 82) u89 89) u122 122),Z2336,Z3645⟩,⟨(R (R Z541 u67 67) u73 73),Z1535,(R u51 Z2614 51),Z3877⟩,⟨Z759,Z1727,(R u57 Z2922 57),Z759⟩,⟨(R (R Z1125 u82 82) u85 85),(R u57 Z2074 57),Z3353,(R (R Z1125 u82 82) u85 85)⟩⟩,⟨⟨Z334,(R u91 Z1423 91),Z2368,Z3710⟩,⟨Z595,Z1551,Z2692,(R (R Z3996 u60 60) u124 124)⟩,⟨Z791,Z1839,(R u64 Z3161 64),Z791⟩,⟨Z1182,(R (R Z2167 u105 105) u122 122),Z3425,Z1182⟩⟩,⟨⟨Z410,(R (R Z1496 u89 89) u125 125),Z2401,Z3776⟩,⟨(R (R Z647 u69 69) u73 73),(R u91 Z1586 91),(R u50 Z2771 50),(R (R Z4137 u60 60) u124 124)⟩,⟨Z876,Z1905,Z3257,Z876⟩,⟨Z1215,Z2228,Z3509,Z1215⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z1291,Z2276,Z3593⟩,⟨Z482,Z1517,(R Z2482 u128 128),Z3837⟩,⟨(R u7 Z722 7),Z1634,Z2882,(R u7 Z722 7)⟩,⟨Z1025,(R Z2035 u39 39),Z3322,Z1025⟩⟩,⟨⟨(R Z270 u5 5),(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2345,Z3656⟩,⟨Z568,Z1539,(R u51 (R Z2618 u49 49) 51),Z3884⟩,⟨Z768,(R u50 Z1732 50),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z768⟩,⟨Z1129,(R Z2086 u33 33),Z3378,Z1129⟩⟩,⟨⟨(R u7 Z341 7),Z1431,Z2372,Z3716⟩,⟨Z599,Z1557,(R u37 Z2710 37),(R (R Z4014 u60 60) u124 124)⟩,⟨Z797,Z1849,(R (R (R Z3205 u122 122) u125 125) u128 128),Z797⟩,⟨Z1194,Z2193,Z3434,Z1194⟩⟩,⟨⟨Z444,Z1500,Z2412,Z3783⟩,⟨Z657,(R u91 Z1591 91),Z2794,Z4151⟩,⟨(R u50 Z882 50),(R u37 Z1911 37),(R (R Z3262 u123 123) u128 128),(R u50 Z882 50)⟩,⟨Z1222,Z2238,Z3527,Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1227,Z2254,Z3536⟩,⟨Z452,Z1505,Z2424,Z3792⟩,⟨Z686,(R u91 Z1598 91),Z2806,(R (R Z4166 u60 60) u124 124)⟩,⟨Z970,(R u101 Z1933 101),(R u64 Z3273 64),Z970⟩⟩,⟨⟨Z186,(R Z1312 u58 58),(R u101 Z2304 101),Z3616⟩,⟨Z494,Z1528,(R u50 Z2560 50),Z3861⟩,⟨(R u71 Z742 71),(R Z1655 u128 128),(R Z2906 u128 128),(R u71 Z742 71)⟩,⟨Z1092,Z2053,Z3333,Z1092⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1405,Z2358,Z3666⟩,⟨Z573,Z1544,(R u51 Z2653 51),Z3962⟩,⟨Z774,Z1765,(R u57 Z3112 57),Z774⟩,⟨(R u7 Z1146 7),(R Z2140 u58 58),Z3388,(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z366 71),Z1447,Z2380,Z3733⟩,⟨Z611,(R Z1579 u27 27),(R u50 Z2758 50),Z4063⟩,⟨Z802,Z1867,Z3211,Z802⟩,⟨Z1200,(R (R Z2219 u105 105) u123 123),Z3446,Z1200⟩⟩⟩,⟨⟨⟨Z141,Z1232,Z2262,Z3564⟩,⟨Z456,Z1509,Z2435,Z3808⟩,⟨Z694,(R u64 Z1613 64),(R u51 Z2824 51),Z694⟩,⟨Z992,(R u101 Z1938 101),(R u64 Z3280 64),Z992⟩⟩,⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z1335 u82 82) u89 89),Z2329,Z3633⟩,⟨(R u91 Z525 91),Z1532,(R (R u50 (R Z2565 u49 49) 50) u58 58),Z3874⟩,⟨(R u71 Z749 71),Z1712,(R Z2911 u128 128),(R u71 Z749 71)⟩,⟨Z1102,Z2057,Z3339,Z1102⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1418 u27 27) u60 60),Z2365,Z3706⟩,⟨Z583,Z1548,(R u50 Z2660 50),(R (R Z3977 u60 60) u124 124)⟩,⟨Z787,(R (R (R (R Z1817 u67 67) u97 97) u103 103) u115 115),(R u57 Z3123 57),Z787⟩,⟨(R u71 Z1163 71),(R (R Z2164 u105 105) u122 122),Z3408,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z370 71),Z1472,Z2389,Z3762⟩,⟨Z629,Z1583,(R u50 Z2766 50),Z4078⟩,⟨Z807,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u64 Z3220 64),Z807⟩,⟨Z1210,Z2224,Z3458,Z1210⟩⟩⟩,⟨⟨⟨Z159,(R u57 Z1254 57),(R Z2273 u124 124),Z3570⟩,⟨Z460,Z1514,Z2465,Z3828⟩,⟨(R u7 Z710 7),(R u64 Z1624 64),(R (R (R Z2858 u103 103) u115 115) u117 117),(R u7 Z710 7)⟩,⟨(R (R Z1018 u82 82) u83 83),Z2011,Z3318,(R (R Z1018 u82 82) u83 83)⟩⟩,⟨⟨Z264,(R u91 Z1373 91),Z2339,Z3651⟩,⟨Z546,Z1536,(R u51 (R Z2615 u49 49) 51),Z3879⟩,⟨Z761,(R u50 Z1728 50),(R u57 Z2924 57),Z761⟩,⟨(R Z1126 u85 85),(R u57 Z2076 57),Z3372,(R Z1126 u85 85)⟩⟩,⟨⟨(R u7 Z335 7),(R u91 Z1425 91),Z2369,Z3712⟩,⟨Z596,Z1553,(R (R (R Z2694 u114 114) u115 115) u124 124),Z3997⟩,⟨Z794,Z1842,(R u64 Z3172 64),Z794⟩,⟨Z1184,(R (R Z2168 u105 105) u122 122),Z3427,Z1184⟩⟩,⟨⟨Z440,(R (R Z1497 u85 85) u125 125),(R Z2406 u39 39),Z3778⟩,⟨(R (R Z651 u69 69) u73 73),Z1588,(R u50 Z2772 50),(R (R Z4144 u60 60) u124 124)⟩,⟨(R u50 Z877 50),(R u37 Z1906 37),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u50 Z877 50)⟩,⟨Z1217,Z2232,Z3510,Z1217⟩⟩⟩,⟨⟨⟨(R Z163 u3 3),Z1302,(R u37 Z2278 37),Z3610⟩,⟨Z485,Z1518,(R Z2484 u128 128),Z3839⟩,⟨Z728,Z1635,Z2886,Z728⟩,⟨Z1032,Z2048,Z3324,Z1032⟩⟩,⟨⟨Z287,(R (R u91 (R (R Z1391 u83 83) u89 89) 91) u123 123),Z2348,Z3658⟩,⟨Z569,Z1540,Z2647,Z3889⟩,⟨Z769,(R Z1734 u33 33),(R u57 (R u51 Z3010 51) 57),Z769⟩,⟨(R u7 Z1132 7),Z2117,Z3382,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z343 7),Z1432,Z2373,Z3718⟩,⟨Z602,Z1562,(R Z2722 u49 49),Z4026⟩,⟨Z798,Z1852,(R (R (R Z3206 u122 122) u125 125) u128 128),Z798⟩,⟨Z1195,Z2194,Z3437,Z1195⟩⟩,⟨⟨Z446,Z1501,Z2414,Z3784⟩,⟨Z670,(R u91 Z1592 91),Z2795,(R (R Z4162 u60 60) u124 124)⟩,⟨(R u50 Z883 50),(R u37 Z1912 37),(R u64 Z3266 64),(R u50 Z883 50)⟩,⟨Z1223,Z2241,Z3528,Z1223⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z1228,Z2256,Z3545⟩,⟨Z453,Z1506,Z2427,Z3801⟩,⟨Z688,Z1603,(R u51 Z2807 51),Z4167⟩,⟨Z973,(R u101 Z1934 101),(R u64 Z3274 64),Z973⟩⟩,⟨⟨Z187,(R Z1313 u58 58),(R u101 Z2311 101),Z3619⟩,⟨Z497,Z1529,(R (R u50 (R Z2562 u49 49) 50) u58 58),Z3866⟩,⟨(R u71 Z745 71),(R Z1656 u128 128),(R Z2907 u128 128),(R u71 Z745 71)⟩,⟨Z1098,Z2054,Z3335,Z1098⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1406,Z2359,Z3668⟩,⟨Z574,Z1545,(R u51 Z2654 51),Z3964⟩,⟨Z775,(R u51 Z1773 51),(R u57 Z3116 57),Z775⟩,⟨(R u7 Z1148 7),(R Z2141 u58 58),Z3390,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z367 71),Z1469,Z2382,Z3746⟩,⟨Z615,(R u91 Z1580 91),(R u50 Z2760 50),Z4075⟩,⟨Z803,Z1868,(R u64 Z3213 64),Z803⟩,⟨Z1205,(R (R Z2220 u105 105) u123 123),Z3452,Z1205⟩⟩⟩,⟨⟨⟨Z155,Z1234,Z2264,Z3566⟩,⟨Z457,Z1511,(R u64 Z2452 64),Z3816⟩,⟨Z701,(R u64 Z1615 64),(R Z2830 u39 39),Z701⟩,⟨Z994,(R u101 Z1939 101),(R u64 Z3284 64),Z994⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),(R (R (R Z1336 u82 82) u89 89) u122 122),Z2330,Z3635⟩,⟨(R u91 Z529 91),Z1533,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3875⟩,⟨Z754,(R u50 Z1724 50),(R u57 Z2919 57),Z754⟩,⟨(R (R Z1123 u82 82) u85 85),(R u57 Z2067 57),Z3351,(R (R Z1123 u82 82) u85 85)⟩⟩,⟨⟨(R u71 Z330 71),(R u91 Z1421 91),Z2366,Z3707⟩,⟨Z584,Z1549,(R u50 Z2663 50),Z3978⟩,⟨Z788,Z1818,(R u57 Z3124 57),Z788⟩,⟨(R u71 Z1165 71),(R Z2165 u105 105),Z3410,(R u71 Z1165 71)⟩⟩,⟨⟨Z386,Z1476,Z2394,Z3763⟩,⟨Z635,(R u91 Z1584 91),Z2769,(R (R Z4111 u60 60) u124 124)⟩,⟨Z810,(R u101 Z1891 101),(R u64 Z3221 64),Z810⟩,⟨Z1212,Z2225,Z3463,Z1212⟩⟩⟩,⟨⟨⟨Z160,Z1288,(R Z2274 u124 124),Z3585⟩,⟨Z478,Z1515,Z2466,Z3830⟩,⟨(R u7 Z716 7),(R u64 Z1626 64),Z2859,(R u7 Z716 7)⟩,⟨(R (R Z1020 u82 82) u83 83),Z2022,Z3319,(R (R Z1020 u82 82) u83 83)⟩⟩,⟨⟨Z267,(R u91 (R (R Z1388 u83 83) u89 89) 91),Z2341,Z3652⟩,⟨Z564,Z1537,(R u51 (R Z2616 u49 49) 51),Z3880⟩,⟨Z764,(R u50 Z1729 50),(R u57 Z2925 57),Z764⟩,⟨(R (R Z1127 u82 82) u85 85),(R u57 Z2080 57),Z3373,(R (R Z1127 u82 82) u85 85)⟩⟩,⟨⟨(R u7 Z337 7),(R u91 Z1426 91),Z2370,Z3713⟩,⟨Z597,Z1555,(R (R (R Z2695 u114 114) u115 115) u124 124),Z4001⟩,⟨Z795,Z1843,(R Z3183 u58 58),Z795⟩,⟨Z1187,Z2170,Z3432,Z1187⟩⟩,⟨⟨Z441,(R (R (R Z1498 u85 85) u89 89) u125 125),Z2409,Z3780⟩,⟨Z652,Z1589,Z2777,Z4145⟩,⟨(R u50 Z879 50),(R u37 Z1907 37),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u50 Z879 50)⟩,⟨Z1220,Z2234,Z3512,Z1220⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z1309,(R u37 Z2281 37),Z3613⟩,⟨(R (R Z487 u66 66) u73 73),Z1519,(R Z2485 u128 128),Z3840⟩,⟨(R u71 Z736 71),Z1644,Z2888,(R u71 Z736 71)⟩,⟨Z1038,Z2049,Z3327,Z1038⟩⟩,⟨⟨Z288,(R (R u91 (R Z1392 u83 83) 91) u123 123),Z2349,Z3661⟩,⟨Z570,Z1541,(R u51 (R u50 Z2648 50) 51),Z3951⟩,⟨Z770,Z1749,(R u57 Z3011 57),Z770⟩,⟨(R u7 Z1135 7),Z2124,Z3384,(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 Z361 71),Z1434,Z2374,Z3721⟩,⟨Z603,Z1563,Z2753,(R (R Z4031 u60 60) u124 124)⟩,⟨Z799,Z1857,(R (R (R Z3207 u122 122) u125 125) u128 128),Z799⟩,⟨Z1196,Z2195,Z3439,Z1196⟩⟩,⟨⟨Z447,Z1502,Z2415,Z3786⟩,⟨Z675,Z1594,Z2799,Z4163⟩,⟨(R u50 Z884 50),(R u37 Z1914 37),(R u64 Z3267 64),(R u50 Z884 50)⟩,⟨Z1224,Z2250,Z3530,Z1224⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z1230,Z2258,Z3550⟩,⟨Z454,Z1507,(R Z2430 u103 103),Z3803⟩,⟨Z690,Z1606,(R u51 Z2817 51),Z690⟩,⟨Z976,(R u101 Z1936 101),(R u64 Z3278 64),Z976⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),(R Z1314 u58 58),(R u101 Z2317 101),Z3620⟩,⟨Z500,Z1530,(R (R u50 (R Z2563 u49 49) 50) u58 58),Z3868⟩,⟨(R u71 Z746 71),(R Z1657 u128 128),(R Z2909 u128 128),(R u71 Z746 71)⟩,⟨Z1100,Z2055,Z3337,Z1100⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1408,Z2361,Z3670⟩,⟨Z576,Z1546,(R u51 Z2657 51),Z3973⟩,⟨Z776,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u57 Z3117 57),Z776⟩,⟨(R u7 Z1149 7),(R Z2142 u58 58),Z3401,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z368 71),Z1470,Z2385,Z3753⟩,⟨(R Z621 u5 5),Z1581,(R u50 Z2764 50),(R (R Z4076 u60 60) u124 124)⟩,⟨Z804,Z1869,(R u64 Z3214 64),Z804⟩,⟨Z1206,(R (R Z2222 u105 105) u123 123),Z3454,Z1206⟩⟩⟩,⟨⟨⟨Z156,(R u57 Z1242 57),Z2267,Z3568⟩,⟨Z458,Z1512,Z2457,Z3818⟩,⟨Z702,(R u64 Z1616 64),Z2841,Z702⟩,⟨Z996,(R u101 Z1940 101),(R u64 (R Z3289 u60 60) 64),Z996⟩⟩,⟨⟨Z247,(R (R (R Z1338 u82 82) u89 89) u122 122),Z2335,Z3642⟩,⟨(R u91 Z538 91),Z1534,(R (R u50 Z2567 50) u58 58),Z3876⟩,⟨Z758,(R u50 Z1726 50),(R u57 Z2921 57),Z758⟩,⟨(R (R Z1124 u82 82) u85 85),(R u57 Z2070 57),Z3352,(R (R Z1124 u82 82) u85 85)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u91 Z1422 91),Z2367,Z3708⟩,⟨Z588,Z1550,Z2666,Z3995⟩,⟨Z790,Z1834,Z3158,Z790⟩,⟨(R u71 Z1175 71),(R (R Z2166 u105 105) u122 122),Z3424,(R u71 Z1175 71)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z1495 u85 85) u89 89) u125 125),Z2395,Z3775⟩,⟨(R (R Z646 u69 69) u73 73),(R u91 Z1585 91),(R u50 Z2770 50),Z4112⟩,⟨Z875,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103) u117 117),Z3237,Z875⟩,⟨Z1213,Z2227,Z3503,Z1213⟩⟩⟩,⟨⟨⟨Z161,Z1290,(R Z2275 u124 124),Z3589⟩,⟨Z479,Z1516,Z2468,Z3833⟩,⟨(R u7 Z719 7),Z1627,Z2862,(R u7 Z719 7)⟩,⟨(R Z1021 u83 83),Z2028,Z3321,(R Z1021 u83 83)⟩⟩,⟨⟨(R Z269 u5 5),(R (R u91 (R (R Z1389 u83 83) u89 89) 91) u123 123),Z2342,Z3653⟩,⟨Z567,Z1538,(R u51 (R Z2617 u49 49) 51),Z3881⟩,⟨Z765,Z1730,(R u57 Z2928 57),Z765⟩,⟨(R Z1128 u82 82),(R u57 Z2083 57),Z3375,(R Z1128 u82 82)⟩⟩,⟨⟨(R u7 Z340 7),(R u91 Z1428 91),Z2371,Z3715⟩,⟨Z598,Z1556,(R (R (R Z2697 u114 114) u115 115) u124 124),Z4013⟩,⟨Z796,Z1845,Z3204,Z796⟩,⟨Z1193,Z2191,Z3433,Z1193⟩⟩,⟨⟨Z443,(R (R (R Z1499 u85 85) u89 89) u125 125),Z2411,Z3782⟩,⟨Z654,(R u91 Z1590 91),Z2793,(R (R Z4150 u60 60) u124 124)⟩,⟨(R u50 Z880 50),(R u37 Z1910 37),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u50 Z880 50)⟩,⟨Z1221,Z2236,Z3515,Z1221⟩⟩⟩,⟨⟨⟨Z184,(R Z1310 u58 58),(R u37 Z2285 37),Z3614⟩,⟨(R (R Z488 u66 66) u73 73),Z1520,(R Z2486 u128 128),Z3841⟩,⟨(R u71 Z739 71),Z1653,Z2892,(R u71 Z739 71)⟩,⟨Z1076,Z2051,Z3328,Z1076⟩⟩,⟨⟨Z289,(R (R u91 (R (R Z1393 u83 83) u89 89) 91) u123 123),Z2353,Z3663⟩,⟨Z571,Z1542,(R u51 (R u50 Z2650 50) 51),(R (R Z3957 u60 60) u124 124)⟩,⟨Z771,(R (R (R Z1761 u66 66) u97 97) u114 114),(R u57 (R u51 Z3013 51) 57),Z771⟩,⟨(R u7 Z1139 7),Z2128,Z3385,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 Z362 71),Z1437,Z2375,Z3722⟩,⟨Z605,Z1568,(R u50 Z2754 50),Z4057⟩,⟨Z800,Z1865,(R (R Z3208 u125 125) u128 128),Z800⟩,⟨Z1197,(R (R Z2217 u105 105) u123 123),Z3443,Z1197⟩⟩,⟨⟨Z450,Z1503,Z2418,Z3789⟩,⟨Z678,Z1595,(R (R Z2802 u114 114) u117 117),Z4164⟩,⟨(R u51 Z924 51),(R u37 Z1915 37),(R u64 Z3268 64),(R u51 Z924 51)⟩,⟨Z1225,Z2251,Z3531,Z1225⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
