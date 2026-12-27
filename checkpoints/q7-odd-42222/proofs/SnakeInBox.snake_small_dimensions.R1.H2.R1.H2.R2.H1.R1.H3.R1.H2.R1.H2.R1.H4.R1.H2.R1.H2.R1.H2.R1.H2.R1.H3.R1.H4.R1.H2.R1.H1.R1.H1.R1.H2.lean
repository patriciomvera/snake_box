import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s2488214 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3457393) (lf 286725) (lf 286725)) (lf 1026913085091496068) (lf 14698586323) (lf 139104396091627)) (node (lf 2214731785) (lf 401449) (lf 1008925627905540248) (lf 135255098540210)) (node (lf 1237015) (lf 12617924778) (lf 1843297) (lf 3358995)) (node (lf 10805829783) (lf 119310502125705) (lf 131407277777095) (lf 3375433))) (node (node (node (lf 4630814725) (lf 3506557) (lf 4630814725) (lf 4630814725)) (lf 57727112241189) (lf 119311307530437) (lf 16175194343)) (node (lf 1812111379) (lf 417827) (lf 53332555816989) (lf 1711438235534458972)) (node (lf 84626873552489231146975240) (lf 1613893) (lf 141302345474265) (lf 3490077)) (node (lf 88521357631641) (lf 1679437) (lf 62129454243913) (lf 3342673))) (node (node (node (lf 40134926082057) (lf 1474612) (lf 40134926082057) (lf 40134926082057)) (lf 128105521160357) (lf 103367511405016791359471638) (lf 141303419363565)) (node (lf 46731190509587) (lf 103915996881045) (lf 139103322218715) (lf 8658067553)) (node (lf 1269787) (lf 125908377215173) (lf 6913024035) (lf 3309867)) (node (lf 12013838499) (lf 15906611405) (lf 132506789388489) (lf 3244383))) (node (node (node (lf 5167521805) (lf 2064508) (lf 5167521805) (lf 5167521805)) (lf 3288686605) (lf 48934106505241) (lf 974947)) (node (lf 117108257235091) (lf 1515577) (lf 9298167940976811278492) (lf 3449251)) (node (lf 10478164982626875817996) (lf 1646665) (lf 130307766132933) (lf 3506487)) (node (lf 29139809902597) (lf 132505178579145) (lf 62129722712165) (lf 3408231)))) (node (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (lf 2751782947) (lf 14698569875) (lf 139104396091597)) (node (lf 5436088337) (lf 925745) (lf 6107586587) (lf 974935)) (node (lf 5838659603) (lf 11946770586) (lf 106390194929471084095537232) (lf 3277077)) (node (lf 14966579351) (lf 8560226109437932765320) (lf 131407143297191) (lf 3490121))) (node (node (node (lf 13221568645) (lf 116558433779736) (lf 13221568645) (lf 13221568645)) (lf 57727649128485) (lf 119311307415701) (lf 16040911023)) (node (lf 12013707411) (lf 12148170899) (lf 53332555767885) (lf 140754468831420)) (node (lf 84628054252200188107194376) (lf 55531042054213) (lf 141302345474209) (lf 3359011)) (node (lf 123705863938201) (lf 6241755205) (lf 62129454227497) (lf 3473749))) (node (node (node (lf 92919001325701) (lf 1736788) (lf 92919001325701) (lf 92919001325701)) (lf 8560118009301034123428) (lf 9076798002144061571270) (lf 132507057856721)) (node (lf 46731190542357) (lf 846776247694688404) (lf 139103053766813) (lf 17248952545)) (node (lf 120407194837147) (lf 125908377182341) (lf 15369789603) (lf 3440941)) (node (lf 15235113123) (lf 53331750395977) (lf 1080992019110232232) (lf 3375457))) (node (node (lf 9887797112474236461060) (lf 1351106279309082636) (lf 53332287234073) (lf 1007699)) (node (lf 86321931657349) (lf 466985) (lf 192420978090074) (lf 3547567)) (node (lf 103914386186389) (lf 48933703852101) (lf 1062977070778040484) (lf 3408193)) (node (lf 6778429477) (lf 132505178546321) (lf 7315742821) (lf 3211625)))) (node (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (lf 96218610196643) (lf 48933972369477) (lf 1135037413930598604)) (node (lf 11879456905) (lf 132503030849705) (lf 14832853147) (lf 8389615723)) (node (lf 118208171548823) (lf 139100905971869) (lf 106390194929471083827036192) (lf 3424537)) (node (lf 2214830105) (lf 745549) (lf 8781695141208057757862) (lf 3260747))) (node (node (node (lf 13221798021) (lf 117658213859356) (lf 13221798021) (lf 13221798021)) (lf 89464347826477860678582280) (lf 972894631594852500) (lf 62129856913489)) (node (lf 12013756563) (lf 1387139475112869924) (lf 53332555702301) (lf 140753999085790)) (node (lf 101715094446217) (lf 46734412128261) (lf 9445746397716005126304) (lf 3375401)) (node (lf 1008894837821505680) (lf 6241755149) (lf 13282160193960349040680) (lf 3408215))) (node (node (node (lf 110511187435657) (lf 1753174) (lf 110511187435657) (lf 110511187435657)) (lf 8560118009301034107016) (lf 9076798002144061472918) (lf 141303419117745)) (node (lf 29139004465157) (lf 974905) (lf 139103322218701) (lf 3187075)) (node (lf 10671579283) (lf 1630279) (lf 1053968771944571042) (lf 3391797)) (node (lf 29139809902627) (lf 53331750363153) (lf 7449960547) (lf 3514795))) (node (node (lf 1302673) (lf 1351139265060569100) (lf 123709622509769) (lf 679987)) (node (lf 117108257235077) (lf 3825639449) (lf 15101321435) (lf 3178765)) (node (lf 121508719730837) (lf 57729796874249) (lf 1892455) (lf 3522881)) (node (lf 125905424130211) (lf 1080987069898653840) (lf 68727060930637) (lf 3457387)))) (node (node (node (node (lf 2483134469) (lf 3391869) (lf 2483134469) (lf 2483134469)) (lf 95668787273890) (lf 12544200349672429731860) (lf 201218144985190)) (node (lf 14027202705) (lf 1466419) (lf 999920078253867162) (lf 14020102025499227553884)) (node (lf 1253401) (lf 401441) (lf 123710025212065) (lf 3195163)) (node (lf 2214797329) (lf 1794253) (lf 1908841) (lf 3490125))) (node (node (node (lf 40134925950981) (lf 131952670539816) (lf 40134925950981) (lf 40134925950981)) (lf 128105521160359) (lf 65427317907527) (lf 111225898279995991998988336)) (node (lf 15944596496403) (lf 1387139475112755220) (lf 68725718556701) (lf 16510730462)) (node (lf 7969822190145161576596) (lf 11953940565911115702276) (lf 6913040483) (lf 3506473)) (node (lf 6644097059) (lf 15906513101) (lf 128108608659625) (lf 3539287))) (node (node (node (lf 900803498022609028) (lf 138553766936676) (lf 900803498022609028) (lf 900803498022609028)) (lf 11745452195) (lf 48934106603593) (lf 9445818464107209818288)) (node (lf 83418980732527781374738436) (lf 974887) (lf 121510330736797) (lf 3260675)) (node (lf 1286173) (lf 127008023060679) (lf 13134550210374361710628) (lf 3522869)) (node (lf 55528894275619) (lf 12396716465226405969936) (lf 15906726059) (lf 3457381))) (node (node (lf 1187857) (lf 11745452199) (lf 123709622493337) (lf 2023603)) (node (lf 117110136348821) (lf 12416614568) (lf 14967070935) (lf 3260687)) (node (lf 8117414157133615939724) (lf 99135754527527676485861384) (lf 108203214782563847118798886) (lf 3342661)) (node (lf 125905424130181) (lf 5704933395) (lf 8389501029) (lf 3342703))))) (node (node (node (node (node (lf 141839281831940) (lf 3482023) (lf 141839281831940) (lf 141839281831940)) (lf 1026919682161262724) (lf 14295916691) (lf 139104127639781)) (node (lf 3288473609) (lf 3288670225) (lf 1794139) (lf 2023543)) (node (lf 1677910035) (lf 12617924762) (lf 53332690051153) (lf 3490067)) (node (lf 14966595743) (lf 119311039013061) (lf 128108608413863) (lf 3408201))) (node (node (node (lf 78582687194285503361908741) (lf 3539325) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 57727649128487) (lf 119311307530389) (lf 16175194287)) (node (lf 82814444134824463330082835) (lf 417811) (lf 68725718605909) (lf 141304224653533)) (node (lf 84628054252200188107210772) (lf 46734412161093) (lf 123709890961569) (lf 3522845)) (node (lf 123705863954589) (lf 5436448837) (lf 62129454243881) (lf 3375445))) (node (node (node (lf 9740061028098951421956) (lf 1638472) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 128104447385737) (lf 103367511432038939215052822) (lf 132507192107217)) (node (lf 46732801122323) (lf 846777897163571364) (lf 123709890977949) (lf 8657969249)) (node (lf 50029725442067) (lf 117111478853765) (lf 7181459491) (lf 3326251)) (node (lf 11476983971) (lf 15906480269) (lf 132506789388457) (lf 3277151))) (node (node (lf 1946263557) (lf 3288637453) (lf 53332287332425) (lf 974931)) (node (lf 99516339626131) (lf 466997) (lf 9298154428528259072156) (lf 3482023)) (node (lf 10478164982626875768844) (lf 44535120453701) (lf 128108474179749) (lf 3522871)) (node (lf 55528894308389) (lf 132506252353741) (lf 68727060930667) (lf 3457383)))) (node (node (node (node (lf 10872832132) (lf 3424627) (lf 10872832132) (lf 10872832132)) (lf 6912548903) (lf 981902380739747986) (lf 139104127590605)) (node (lf 82209907429036952849055752) (lf 3288670225) (lf 104576584825608357357961242) (lf 2023655)) (node (lf 1252047977019793426) (lf 12685058205) (lf 106389051217826615441096736) (lf 3277079)) (node (lf 999887088878043286) (lf 8560262138234951729288) (lf 135805189808295) (lf 3162443))) (node (node (node (lf 13221601413) (lf 117657945423896) (lf 13221601413) (lf 13221601413)) (lf 89462576903014139050622984) (lf 121510330671253) (lf 1080995317913796782)) (node (lf 10403111059) (lf 1466531) (lf 68725987057749) (lf 140754468700348)) (node (lf 88520954929301) (lf 46734143692805) (lf 9445746397716005191888) (lf 3457315)) (node (lf 123705863938193) (lf 7315497029) (lf 57731139051561) (lf 3490133))) (node (node (node (lf 110511187370117) (lf 123159664394326) (lf 110511187370117) (lf 110511187370117)) (lf 8560081976655523119240) (lf 8191327264458147414166) (lf 141303419347153)) (node (lf 29138736029701) (lf 846777897163456660) (lf 123709890928845) (lf 141304224686305)) (node (lf 10537361555) (lf 954875284611965060) (lf 15772475619) (lf 3457325)) (node (lf 8338730055520019054755) (lf 62127843418185) (lf 1080992018976014504) (lf 3408225))) (node (node (lf 112710479126669) (lf 1351139265060618276) (lf 123709622509781) (lf 1007667)) (node (lf 99516339658901) (lf 466969) (lf 192420978090070) (lf 3178761)) (node (lf 121506572230805) (lf 57729796874309) (lf 1044961022799544484) (lf 3440961)) (node (lf 6778298373) (lf 132506252353681) (lf 8389501035) (lf 3228009)))) (node (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (lf 127004935774371) (lf 51132995624981) (lf 1957999)) (node (lf 14026940553) (lf 132503030800529) (lf 14967070931) (lf 8389615707)) (node (lf 86871620378770) (lf 138551150149788) (lf 106390194929469984315408416) (lf 3473689)) (node (lf 53328528777241) (lf 876621) (lf 9076843046387410583718) (lf 3342667))) (node (node (node (lf 1122313) (lf 123155772080156) (lf 1122313) (lf 1122313)) (lf 89464347826477860678565896) (lf 990909030104334484) (lf 62129856716849)) (node (lf 14161240211) (lf 1387139475112869908) (lf 68725987057693) (lf 17181884654)) (node (lf 119309428072601) (lf 55531042021381) (lf 9445746397715736690848) (lf 3408169)) (node (lf 1335331) (lf 100344827939109294114897932) (lf 13282160193960214593576) (lf 3424599))) (node (node (node (lf 110512261177481) (lf 138552827412566) (lf 110512261177481) (lf 110512261177481)) (lf 1400875) (lf 9076798001593970114710) (lf 9445818464107210014928)) (node (lf 46731190509573) (lf 417831) (lf 123709890863261) (lf 3195139)) (node (lf 14698143899) (lf 56630687899719) (lf 1876069) (lf 3424565)) (node (lf 55528088969251) (lf 62128917192721) (lf 109412288176133265261609002) (lf 3539297))) (node (node (lf 1433745) (lf 11879702699) (lf 123709622509721) (lf 13651140118577370775602)) (node (lf 117110136316053) (lf 31339638497305) (lf 123710025195679) (lf 3162383)) (node (lf 6936696433977169445004) (lf 99135754527527676485877828) (lf 61029942616103) (lf 3547567)) (node (lf 125906229436579) (lf 1728595) (lf 8389533805) (lf 3211631)))) (node (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (lf 126455515512999) (lf 12544182333624451366932) (lf 201218077835366)) (node (lf 7674638256168252833928) (lf 434227) (lf 1810525) (lf 1711438235534573676)) (node (lf 13745439023113) (lf 1056817) (lf 123710025179345) (lf 3326235)) (node (lf 6509830169) (lf 1925325) (lf 62129454243941) (lf 3178833))) (node (node (node (lf 22541666230281) (lf 1376296) (lf 22541666230281) (lf 22541666230281)) (lf 128104447402121) (lf 65427317907479) (lf 111225898279995991730552880)) (node (lf 29138736029715) (lf 103915996995749) (lf 68725718491165) (lf 2105473)) (node (lf 7969822186296669536392) (lf 117111747322053) (lf 7181475939) (lf 3522857)) (node (lf 87650737709102135901454371) (lf 14832738501) (lf 132506789404873) (lf 3490139))) (node (node (node (lf 1155085) (lf 1884262) (lf 1155085) (lf 1155085)) (lf 15772016811) (lf 48934106603545) (lf 9445818464106941382832)) (node (lf 83418980840616371454885892) (lf 974871) (lf 139103053717661) (lf 3285391)) (node (lf 18143888187405) (lf 14362935495) (lf 13134568224772871192612) (lf 3359031)) (node (lf 3557105701) (lf 12396716473473078755344) (lf 16040943787) (lf 3506533))) (node (node (lf 1140957193) (lf 16040452267) (lf 119311307448473) (lf 1859795)) (node (lf 117110136283269) (lf 12416614552) (lf 14967070879) (lf 3293455)) (node (lf 8117414155484147122316) (lf 114912455614661) (lf 108203214755541699262988326) (lf 3211591)) (node (lf 125906229436549) (lf 6107619411) (lf 7315693645) (lf 3375473))))) (node (node (node (node (node (lf 1204357) (lf 3539313) (lf 1204357) (lf 1204357)) (lf 1026919682362613892) (lf 14698602707) (lf 139104396091621)) (node (lf 5435957257) (lf 7583703081) (lf 6376104027) (lf 7986798679)) (node (lf 47830433718291) (lf 12617859226) (lf 53332689952801) (lf 3178773)) (node (lf 10671579287) (lf 8560262142083443769540) (lf 131407143526599) (lf 3424585))) (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (lf 57728185999399) (lf 121510330785989) (lf 16040943847)) (node (lf 10134659219) (lf 1482931) (lf 51133398294557) (lf 139104127525053)) (node (lf 84628054252196339615170568) (lf 55530505183301) (lf 141302345474257) (lf 3178785)) (node (lf 123705863954585) (lf 6241787981) (lf 57731273269289) (lf 3391829))) (node (node (node (lf 9740205143287027277828) (lf 117661971955796) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 101716705222793) (lf 103367511432038389123694614) (lf 132507192107185)) (node (lf 15944596496389) (lf 846777897163571348) (lf 139103053766869) (lf 17249050865)) (node (lf 155037179535378) (lf 125907571875973) (lf 15504023779) (lf 3375405)) (node (lf 12013854883) (lf 8707854109071898083468) (lf 128108474212521) (lf 3318163))) (node (node (lf 5167489029) (lf 7315267597) (lf 53332287332377) (lf 974899)) (node (lf 117108525670547) (lf 3825639465) (lf 1826911) (lf 3514795)) (node (lf 88521223397525) (lf 40136939708425) (lf 130307497435301) (lf 3350935)) (node (lf 55528088969221) (lf 132506252353737) (lf 7584194667) (lf 3506535)))) (node (node (node (node (lf 1089541) (lf 3506547) (lf 1089541) (lf 1089541)) (lf 6912532515) (lf 1744981) (lf 1080994218402152652)) (node (lf 11879456909) (lf 7583703081) (lf 14967087323) (lf 2023639)) (node (lf 87421443301523) (lf 16980091061) (lf 106390194929471084095537184) (lf 3375385)) (node (lf 1318945) (lf 8560262142083443769480) (lf 9076870068535266394310) (lf 3195211))) (node (node (node (lf 11074183301) (lf 123155503644696) (lf 11074183301) (lf 11074183301)) (lf 89464347826477860678582308) (lf 990910679573217476) (lf 1974385)) (node (lf 12013723795) (lf 1466515) (lf 53332555767837) (lf 139104060407996)) (node (lf 101715631349911) (lf 55530236715013) (lf 8302034753247350751392) (lf 3522851)) (node (lf 123705863905425) (lf 5167947789) (lf 62129453998121) (lf 3539285))) (node (node (node (lf 110512261111941) (lf 126458199326806) (lf 110512261111941) (lf 110512261111941)) (lf 8560118005452542083208) (lf 9076798002144061571222) (lf 141303419347121)) (node (lf 46730922074117) (lf 466995) (lf 139103322218709) (lf 141304157569248)) (node (lf 120407060603027) (lf 1026932878649892996) (lf 15504007331) (lf 3522861)) (node (lf 1351717) (lf 62128917192781) (lf 1925227) (lf 3440993))) (node (node (lf 112159850864772) (lf 1351139265060618252) (lf 119311441764553) (lf 811091)) (node (lf 117108525703317) (lf 3825541145) (lf 192420910940246) (lf 3227913)) (node (lf 103914654638229) (lf 44535120437257) (lf 1062975421309026468) (lf 3473729)) (node (lf 55528894275589) (lf 1008921229187940496) (lf 68727060930661) (lf 3342697)))) (node (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (lf 127005338443943) (lf 51133264076821) (lf 62129856929895)) (node (lf 11879587985) (lf 97318457376912) (lf 14967070875) (lf 2072701)) (node (lf 117658348617879) (lf 466977) (lf 123710025212121) (lf 3490073)) (node (lf 2214830097) (lf 876635) (lf 9076870068535266164902) (lf 3440973))) (node (node (node (lf 22541666164741) (lf 131951865233436) (lf 22541666164741) (lf 22541666164741)) (lf 92919941079177) (lf 990910679573102740) (lf 62129722499121)) (node (lf 7748434236364146507923) (lf 11363446580124630417428) (lf 68725718556749) (lf 17181884638)) (node (lf 6789122479188201341064) (lf 11953868503918762827780) (lf 9445746396616225063072) (lf 3424553)) (node (lf 2617548835) (lf 14027432133) (lf 132506789404901) (lf 3473751))) (node (node (node (lf 110512261243017) (lf 1835104) (lf 110512261243017) (lf 110512261243017)) (lf 7181000739) (lf 1777753) (lf 9445818464107210014896)) (node (lf 46732801187861) (lf 417815) (lf 139103322218653) (lf 3227907)) (node (lf 14698111123) (lf 179226167279687) (lf 13134568226422340206660) (lf 3473717)) (node (lf 3557072931) (lf 12396716473473078755400) (lf 16040960235) (lf 3391845))) (node (node (lf 1433759) (lf 11879702695) (lf 119311441666201) (lf 2023651)) (node (lf 99516339626117) (lf 3825541145) (lf 15101321431) (lf 3211535)) (node (lf 8117288054694580748428) (lf 99135754527523827993837576) (lf 61029808136231) (lf 3178821)) (node (lf 99517145063557) (lf 5839167571) (lf 7584194637) (lf 3285391)))) (node (node (node (node (lf 2483200005) (lf 3441021) (lf 2483200005) (lf 2483200005)) (lf 126455515504802) (lf 12544200348022960848916) (lf 132507192090855)) (node (lf 1204243) (lf 3557187619) (lf 53332555817045) (lf 1711438235534573660)) (node (lf 48929945346069) (lf 1056801) (lf 123710025113761) (lf 3391773)) (node (lf 6509830161) (lf 1925339) (lf 57731273498697) (lf 3211601))) (node (node (node (lf 40133852274697) (lf 117659824472116) (lf 40133852274697) (lf 40133852274697)) (lf 101716705222821) (lf 103367511432038939215151174) (lf 111225898279994892218925104)) (node (lf 46730922074131) (lf 103915996995733) (lf 105180088500219139439820828) (lf 70926889525345)) (node (lf 7969822190145161576584) (lf 125907840344261) (lf 6778806307) (lf 3195179)) (node (lf 11208532131) (lf 15906480325) (lf 132506789404841) (lf 3277149))) (node (node (node (lf 1140957189) (lf 1966192) (lf 1140957189) (lf 1140957189)) (lf 15771984035) (lf 53332287348809) (lf 9445818463007429755056)) (node (lf 86321931657363) (lf 7986274327) (lf 139103053652125) (lf 3326211)) (node (lf 51129237020685) (lf 15436677319) (lf 13134568226422339960868) (lf 3408183)) (node (lf 2751766533) (lf 12396716473473078722576) (lf 1071986469458690218) (lf 3539301))) (node (node (lf 2214731789) (lf 16040452263) (lf 123709622395033) (lf 1859763)) (node (lf 6641530511650192507012) (lf 12416516248) (lf 14967038111) (lf 3326223)) (node (lf 8117414157133615890572) (lf 119310502125765) (lf 108203214782563847118569510) (lf 3227975)) (node (lf 810740302977712260) (lf 5839151123) (lf 8389501005) (lf 3408241))))) (node (node (node (node (node (lf 1335429) (lf 3359091) (lf 1335429) (lf 1335429)) (lf 1368103) (lf 14430134419) (lf 132507057823949)) (node (lf 3288604689) (lf 401425) (lf 6376087635) (lf 974951)) (node (lf 5838675991) (lf 103366039781530) (lf 53332555800657) (lf 3227925)) (node (lf 14966579355) (lf 7969930299079227113608) (lf 127008828350631) (lf 3457353))) (node (node (node (lf 11074084997) (lf 98966247473176) (lf 11074084997) (lf 11074084997)) (lf 57727112241161) (lf 121510599237829) (lf 16040943791)) (node (lf 10403094675) (lf 12148170915) (lf 68725718605853) (lf 140754468831452)) (node (lf 84628054252200188107210760) (lf 42336097181701) (lf 123709890896033) (lf 3277089)) (node (lf 88521223381137) (lf 5436448781) (lf 62129454227529) (lf 3424597))) (node (node (node (lf 9740205152083120300036) (lf 123159530176596) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 6789194545579406164104) (lf 122610110881991) (lf 141303419347177)) (node (lf 29139004497941) (lf 828761849185206420) (lf 121510733455517) (lf 17249050849)) (node (lf 10671595675) (lf 125908377247941) (lf 15772459235) (lf 3391789)) (node (lf 15235080355) (lf 1712209) (lf 132506789159081) (lf 3342687))) (node (node (lf 5167620109) (lf 7315169293) (lf 48933972287513) (lf 1007715)) (node (lf 117110136283283) (lf 3825639449) (lf 53332690034775) (lf 3522821)) (node (lf 103914654638235) (lf 57729259986953) (lf 1062977070778040516) (lf 3375425)) (node (lf 3557072901) (lf 123709085524113) (lf 68726792478821) (lf 3539303)))) (node (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (lf 1324114368224616482) (lf 51133264076883) (lf 1135039063399416012)) (node (lf 10805715081) (lf 7583703057) (lf 14832853203) (lf 16577781975)) (node (lf 118207768879251) (lf 16980091037) (lf 106390194929471084095471648) (lf 3408153)) (node (lf 18143888220177) (lf 8560262142083443753096) (lf 9076870068535266394278) (lf 3244363))) (node (node (node (lf 13221666949) (lf 1245208) (lf 13221666949) (lf 13221666949)) (lf 89464347826474012186542088) (lf 990910679573217428) (lf 62129856946257)) (node (lf 14161207443) (lf 1482805) (lf 68725987057741) (lf 17248936159)) (node (lf 88520954912905) (lf 55531042086981) (lf 9445746397716005191840) (lf 3227943)) (node (lf 725166411895472272) (lf 7315628109) (lf 13282160193960349040712) (lf 3359063))) (node (node (node (lf 92919001391241) (lf 131955757547606) (lf 92919001391241) (lf 92919001391241)) (lf 8560118009301034123400) (lf 9076770979996205891734) (lf 132507057660081)) (node (lf 46732801155093) (lf 466967) (lf 123709890928797) (lf 3162371)) (node (lf 14698127515) (lf 1026937276964839556) (lf 15772442787) (lf 3375413)) (node (lf 2751766563) (lf 62128917192777) (lf 7315742763) (lf 3490145))) (node (node (lf 2211856) (lf 1351139264657915916) (lf 119311441764505) (lf 811059)) (node (lf 99516071190661) (lf 3825639465) (lf 123710025195735) (lf 3326217)) (node (lf 121508719763613) (lf 48933703852041) (lf 1062977070777794724) (lf 3506497)) (node (lf 99517145063587) (lf 1080978823225868432) (lf 7584194661) (lf 3359083)))) (node (node (node (node (lf 1409392645) (lf 3375485) (lf 1409392645) (lf 1409392645)) (lf 127005338427555) (lf 12544200349672429731908) (lf 201218144985194)) (node (lf 14027071633) (lf 131953275027600) (lf 14698569883) (lf 70926889607261)) (node (lf 117658348609682) (lf 1056825) (lf 123710025212113) (lf 3522841)) (node (lf 6509830173) (lf 181426532859980) (lf 9076870067985174806694) (lf 3457357))) (node (node (node (lf 40133852209157) (lf 1277980) (lf 40133852209157) (lf 40133852209157)) (lf 101716168335497) (lf 1761367) (lf 111225898279995991999184944)) (node (lf 1220629) (lf 1387137825643986964) (lf 51132995575837) (lf 17181819102)) (node (lf 7969714099905612644488) (lf 11953940561512800755716) (lf 1859683) (lf 3457321)) (node (lf 2886000675) (lf 14832771277) (lf 128108608659657) (lf 3490135))) (node (node (node (lf 756688309946753156) (lf 1867876) (lf 756688309946753156) (lf 756688309946753156)) (lf 163834346430498) (lf 53332287348821) (lf 8892402629997261095088)) (node (lf 46732801122309) (lf 319511) (lf 139103053717709) (lf 3252619)) (node (lf 981871590655615122) (lf 179227241136199) (lf 13134568226422340206628) (lf 3506485)) (node (lf 6778298403) (lf 12396644407632368042000) (lf 15906726115) (lf 3424613))) (node (node (lf 11678236816) (lf 16040468655) (lf 123709622493385) (lf 2023635)) (node (lf 117108525670533) (lf 101716973658265) (lf 15101321375) (lf 3244303)) (node (lf 8117414157133615939732) (lf 99135754527527676485877768) (lf 108203214782563847118798918) (lf 3227973)) (node (lf 125906229469349) (lf 6107603027) (lf 68726792429645) (lf 3309935)))) (node (node (node (node (lf 4630683653) (lf 3473789) (lf 4630683653) (lf 4630683653)) (lf 1384489) (lf 12544200349672429617172) (lf 16175194347)) (node (lf 1543675923) (lf 3557187603) (lf 68725987057755) (lf 1711436586065690716)) (node (lf 48929945329673) (lf 1441222253261226016) (lf 123709890961617) (lf 3440925)) (node (lf 10625756950164750401552) (lf 15705260236) (lf 57731273498665) (lf 3244369))) (node (node (node (lf 40134926016521) (lf 123157382692916) (lf 40134926016521) (lf 40134926016521)) (lf 97318121808009) (lf 103367511432038939215151126) (lf 132507192107241)) (node (lf 29139004465171) (lf 99517816152213) (lf 123709890978005) (lf 8658067569)) (node (lf 7969822190145161560200) (lf 112713432342661) (lf 7181492323) (lf 3244331)) (node (lf 11476967587) (lf 13758931085) (lf 128108608430249) (lf 3211615))) (node (node (node (lf 1946296333) (lf 138554572243056) (lf 1946296333) (lf 1946296333)) (lf 128654538793122) (lf 53332287348761) (lf 1007735)) (node (lf 99516071190675) (lf 11437512781245633052694) (lf 8265136760400524181660) (lf 3350935)) (node (lf 10478164982626875818004) (lf 15436792007) (lf 130307497681093) (lf 3473719)) (node (lf 6778331173) (lf 123709085556937) (lf 1941613) (lf 3359079))) (node (node (lf 5435957261) (lf 1450033) (lf 977398781112287384) (lf 1728691)) (node (lf 7822122132367603810436) (lf 12684976283) (lf 1008928926708973726) (lf 3457297)) (node (lf 10805829787) (lf 119311039013063) (lf 108203214782563297027211302) (lf 3342663)) (node (lf 1026919682362613922) (lf 14430150867) (lf 132507057873125) (lf 3441009))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x209e17182eb104d 0x2a431c2e31081 0xd04216486583de 0x1284273850c90cf) (w 0xf34258851290d3 0x132426e839e90d7 0x41c22f844090db 0x7d4005486f8d12)) (q (w 0x68c03b487183de 0x206c3a841a38356 0x21d6260839e90e7 0x1a9a43bc6e10ea5) (w 0x203c3c74879899a 0x21ee00183970daa 0x21f626084d1073d 0xe7a43fc81b0f49))) (q (q (w 0x220e262888189ae 0xaca3b8c6e90ee1 0x200c3ec48858536 0x155c444c755110f) (w 0xc36b86d49117 0x1b4c40a86f48dab 0x1daa36bc00300de 0x24100488d9022)) (q (w 0x20943ad4201800a 0x1f7e41287de8eb7 0x14c2447c4090d01 0x206c40c489187d6) (w 0x1eaa44ac7691127 0x21dc40e48978dca 0x226e0f182b09133 0x87244ec5df0d3d)))) (q (q (q (w 0x7a4158489f8386 0x228e0ed82b09143 0x1bf2452c4b30a19 0x1dfc36fc06f0dbe) (w 0x229e07c82c88dfb 0x11c37988130dd5 0xcc09348a980de 0x22b640386729157)) (q (w 0x1a72457c1ad00ed 0x100c21748b18972 0x225c3ab48b381c2 0x201c4128816916b) (w 0x1c3a403c6730d3a 0x1d463a888b79036 0x1d6245cc3ff0891 0xffc22647598dd2))) (q (q (w 0x7cc0fd800a9177 0x22fe0c8831e917b 0x44a460c76b063d 0x2a461c1850156) (w 0x231e15488c5854e 0x23262a285b90b1d 0x1432465c4030d01 0x1d8a466c4ad032e)) (q (w 0x224c3fe47638dd2 0x23461ff844e919f 0x1f2a469c769063d 0x143440cc8191036) (w 0x1f3e3e887ce91ab 0x10ba46bc895063d 0x136c35548d9899a 0x2376267842e91b7))))) (q (q (q (q (w 0x108633d84210ad5 0x1bd446fc8150f19 0x1854470c06f072e 0xbdc0fb824c91c7) (w 0x11d442848e58b8a 0x23a617b883a91cf 0x2d23ebc8110fad 0x38400548eb8806)) (q (w 0x23be23d884891db 0x2152478c3e50a69 0xbdc420447d88fa 0x23d61f2838c91e7) (w 0x1cf2279c4f30931 0x21cc3b4473d902a 0xaa406f82c491ef 0x23ee07388ea91f3))) (q (q (w 0x1da43a3c81b0e8d 0x1c6640a871891fb 0x13d447fc68d0899 0x240e1fa841a9203) (w 0x19ec2a488ed0861 0x241637087cc91db 0xe341c583b5069d 0x2426200842e920f)) (q (w 0xc1a485c1ef0585 0x7c4005490d84a6 0x1f5640d87d4921f 0x18f42ae89118ffa) (w 0x1d2e401874a9227 0x1d52391c6e90e45 0x1f4441049158dc6 0x1f6440187a8922f)))) (q (q (q (w 0x246e44485589233 0x15aa48ec2110495 0x200c40f491f8682 0x248e334869c9243) (w 0x1a3c2274925883a 0xeec353492786b2 0x60c0d74929877a 0xae2495c52b0a6a)) (q (w 0x1c72496c31f11ee 0x15142b3471d9036 0xab4155800a925f 0x24ce45a82b69263) (w 0xad249ac0ed106d 0x1eac37287570536 0x24e645a841a926f 0x24ee12781bd04a1))) (q (q (w 0x10ba49ec3df0a69 0x173c12b493f8cf6 0xc222e7c26904e2 0x1aaa4a0c30102d2) (w 0x1a344284943861e 0x136c1ff842e928b 0x1a3435a494781da 0x1b1c4a5c4f51293)) (q (w 0x1c863728720929b 0x18f23c6c78d072d 0x15242b4494f9222 0x254e1a0856692a3) (w 0x24924aac66b0d39 0x1b84372881d0f56 0x1e9a370c7530eae 0x1e9e40e86e59022)))))) (q (q (q (q (q (w 0x249613e8277049d 0x255e31182910cb5 0x256642081e310ad 0x15644adc8890561) (w 0x257e1fa843e92bb 0x1a6a4b0c8111039 0x16fc1ad49639132 0xf4c31e496586be)) (q (w 0x1e2c1cb4967851e 0x204c3ba49698da2 0x1da3c5c3370f16 0x10c24b5c09504ee) (w 0x151c2b3496d81e2 0x1da4b8c5ff12df 0x7c42b449738522 0x25de200842c92eb))) (q (q (w 0x11224bcc4f10d61 0x16324bdc4ef080a 0x194a4bec61d0a96 0xd242b5497f8c02) (w 0xd1c1cf498183f2 0xd042db856a9307 0x100421949858a8a 0x26261a3842c930f)) (q (w 0x36436788130e09 0x25403b47058006 0x9324c6c1831317 0x1041eb498f83f2) (w 0x1b44392879b033e 0x224119806f0de6 0x29c24881568da3 0x7fc00382049323)))) (q (q (q (w 0x81641287ae83ff 0x1a6a3d7c4c5130d 0x261e360819b11ae 0x264e2cf820b0459) (w 0x155c4cac6670d35 0xd642db8592932f 0xdda4ccc5450d1e 0x22ba4cdc5ad079e)) (q (w 0xa41a548af834a 0x9342b4856b077a 0x267e4c081f9133b 0x25d62a285b912e9) (w 0x268634f86670aad 0x15aa4d1c88d0e21 0x1f4438a49a5868a 0xe5c36d87908e2b))) (q (q (w 0x8ca3c8c7bd0db7 0x171c32e47bd83ba 0x26a6067841a934f 0x107a4d5c5b90ad1) (w 0xa2418f49ad8642 0x26c6194841e935f 0x26c2481c3291205 0x48a4d8c4ad08c6)) (q (w 0x15724d9c4650336 0x15524dac3290b4e 0x1f5439949b78a72 0x1e9645b87a49373) (w 0x22de39b88030e25 0x144a3c7c78f072d 0x22343c249bb879e 0x22364468734937b))))) (q (q (q (q (w 0x1cd24dfc5b50ad1 0x223411947359022 0x1e6c40986f2911b 0x1b8c39b49c180de) (w 0x270e3a881288dc7 0x1c5a37ac6f500dd 0x204438846e98dd2 0x1c5e2f6869a8e23)) (q (w 0x144a3ecc9210fb1 0xd4c2bd49218326 0x271e467863c938b 0x1e9c20c49c98d36) (w 0x1cda4e6c69f1397 0x19c420c4737922a 0x26de19489b6922b 0x1b5a4e7c2f10571))) (q (q (w 0xa6c15849d18206 0x2756334841893a7 0x21ea4ebc4ab0831 0x21ea4ecc53f0a82) (w 0x15ec2bb820d0c2a 0xcae2d0832b13b2 0x155a4edc0550715 0x19fc21847d98fb2)) (q (w 0x1e9c34e49dd858e 0x133c23b843493bf 0x278e262849893c3 0xb7a4f2c6770859) (w 0x177c35649e78536 0x27ae3a882b293d3 0x26e42ab49ed8252 0x26e629c859f1326)))) (q (q (q (w 0x49c4f7c9a3063d 0x119406789ec93e3 0xacc3a8812093e7 0x1e4e3c9839693eb) (w 0x12024fbc0c713d9 0x27e6219843507fe 0xacc4fdc8b50831 0x94097805693fb)) (q (w 0x31c4fa49ff811e 0x18243534a018536 0x1ece48287b29407 0x241634586210b19) (w 0x1dda376c80f0dd9 0x1b3c0014777901e 0x139c21e46cf9026 0x14c1274a0587f6))) (q (q (w 0x7e42b44a078526 0x282e2ed825e9413 0x283608084e50899 0x1d4e3a989610d39) (w 0xaca4b0c5451209 0x198c4fe47538ea6 0x1344c74a0f8cca 0x28461e7863c931f)) (q (w 0x105a509c3f50881 0x1a8250ac69d0cd2 0xaca3d5c7ab122e 0xa6c4514917816e) (w 0x28661f9841c942f 0x286e1dd83b70709 0x2876247848d0891 0x19741e085d5073d))))))) (q (q (q (q (q (q (w 0xfd420c4a1f8cb6 0x288e0ac84e29443 0x16ec512c6210cb5 0x28a62488302944f) (w 0xe5a37cc7f50df1 0x19dc228478b8f16 0x3543a9444b8896 0x28ae31286b288a3)) (q (w 0x1bc37988130e49 0x28b60e286808e4b 0x4fa517c61f0d65 0x272c34e4a3180aa) (w 0x28ce27a86b89397 0x28d634e88990571 0x112248ac9150565 0x20944564a3789ca))) (q (q (w 0x28e6238852a915b 0x155a51dc4f507ca 0x15240e54a3d8cde 0x290627286b8947f) (w 0xa521c20b045d 0x237c3df46d38da6 0x78436a4397872e 0x114246fc29f053a)) (q (w 0x1be403744518972 0x276e1ac89da8df3 0x29161fa8107087d 0x291e34783590b19) (w 0x15e2524c9d50d39 0xf9c03b4a4b8a72 0x26460b58990949b 0x227a13dc27b1415)))) (q (q (q (w 0x154472489f84f2 0x278e20089e291cb 0x259a503c5c7140d 0x116c52249678d86) (w 0x28061738a009417 0xa195c3230655 0x1b6400146dd8dba 0x8e37380228007)) (q (w 0x1ba36cc6f700dd 0x1bec03746e78de6 0x22e37f808a80df 0x28a379c7030145) (w 0x1cac0dd40a38e02 0x1bee39481ba8def 0xeca0ddc72d0375 0x1e5c1d946ff8f32))) (q (q (w 0xece3ca83b28e03 0x174a245c7bb0915 0x1fbc2e947038fe2 0x1ca640486728ba7) (w 0x19ca395c80b0ce5 0x20940514673901a 0x1bee41286fa8147 0x1e1a2e9c8250ba5)) (q (w 0x200c3f1472d9006 0x1e5640188008f0f 0x1bda045c8030115 0x200c38046f79006) (w 0x1c0e40187028e03 0x1eda3c4c7d10f11 0x1f4437947978fa2 0x1bfe3e886fe8de7))))) (q (q (q (q (w 0x1ca2245c7d10915 0x20443c247299036 0x1cae408872a8f0b 0x1cea3a6c7730e99) (w 0x1dcc011473b8ee6 0x6ee3b981ba8047 0x1b4a373c8130dcd 0x20543c646d3902a)) (q (w 0x1df6407877c8ee7 0x1cba383c80f0e0d 0x203c3f5472f901e 0xe3fa80028f1b) (w 0x1bba037c7c500dd 0x1d9438d46ef8eca 0x1d0e3b287428e37 0x282a36ec7650db9))) (q (q (w 0x1a1c19547658d12 0x1e660aa800a8657 0x16462c886750b29 0xc0a2cac67f0865) (w 0x12fc27947b78cf2 0x10ca279c40102a6 0x1b523ddc3c1077a 0x1a023e2c29d053e)) (q (w 0x1a3c1ae47d18a8e 0x12623f1c44b089a 0x17723f5c40109e2 0x1f1a3f7c6250a96) (w 0x8dc09c47f18dbe 0xb7c0808237826e 0x1b2432e47f5840e 0x178c470480187d6)))) (q (q (q (w 0xfac36485349007 0x92c09882489013 0x61405581168263 0x12cc0cb815e9017) (w 0x1a2c312858c901b 0x20460ef8232901f 0x15ac2b483bd0695 0x2056144863c9027)) (q (w 0x8ba37ec6fd06ad 0x1ffa40dc209039e 0xa1431e48258e6a 0x291624e84ec9417) (w 0x266e02084691335 0xd642c6867b0891 0x29461e688e0949f 0xde2389c72d0e25))) (q (q (w 0x17bc4da472d937a 0x294e06782b2937b 0x38e07a80e30015 0x9c252ac3f90831) (w 0x28a52bc28300be 0x1bea051c3f90206 0x16b41194a598cda 0x14e42bd4a5b8082)) (q (w 0x1274254879294bb 0xca42ac4a5f8dba 0x17bc1e7891294c3 0x2bc3404913850a) (w 0x2446488863694c7 0x20ca532c2050e19 0x155a533c19b0322 0x180c1cf4a6983be)))))) (q (q (q (q (q (w 0x1f742ac4a6b8c16 0x29be3ea878294db 0x29c61ec89690f35 0x1d52539c1db1259) (w 0x19c44d44a758f0e 0x1f6c3ac8897056a 0x1aaa53bc5590fba 0x23dc1584a798622)) (q (w 0x29f630186ac94f7 0x29fe19e85b70acd 0x2a061fb849d0831 0x2a0e1fb84850831) (w 0x2a1620c83a90835 0xb2a543c7f70c35 0x4c1184a8985fa 0x6640944a8b845a))) (q (q (w 0x74c2ab4a8d8076 0x2a3e141823283a7 0xf5a548c6050d4d 0x8ca549c63d1382) (w 0x6d41184a95839a 0x7941194a978466 0x152400541e5806a 0x2a6e0cc86d89533)) (q (w 0x2a760e782090459 0x1b543dec0350f79 0x18542bb4a9f953a 0x2a8e01e81289543) (w 0x15a2552c4050d01 0x74a553c5450b6e 0x17c434c41d38a7a 0x1e4425e4aa9896a)))) (q (q (q (w 0x1e460cc831e897b 0x7443694aab8516 0x2abe30f86b0955b 0x1a02558c53b14d1) (w 0x275a204c4090552 0xf3447149d788ca 0x238e31e863707a6 0x22fa559c45b1441)) (q (w 0x19b420b48bf851a 0x9f410c4ab58aaa 0x2ae62fc8a68956f 0x2382141c28313a1) (w 0x118c20f8a810646 0x1a6c44c82b09577 0x2afe2f681e3157b 0x8c2560c6130aed))) (q (q (w 0x233c31b4ac38416 0x2b1e31386b2958b 0x10c246bc8d70d41 0x13d445c4ac98cf6) (w 0xd04564856a9597 0x2b3e0ef89b8959b 0x2b4615082a30da5 0x77c14285ef1371)) (q (w 0x2b5608286d695a7 0x21ea56bc25d0395 0x2ac21fdc3fb07fa 0x3140944ab18bd2) (w 0x13c42974ad9806a 0x13dc5264adb897e 0xd32526c52f0a6a 0x1e1c3af4add805e))))) (q (q (q (q (w 0x2b7e1f2838e8ebf 0x1432570c1810225 0x1c543e78123141a 0x29de0f18a76941b) (w 0x19b449cc9390569 0xbcc0f18a770cde 0x2446488855494ef 0x97a4b9c29312e5)) (q (w 0x52c1814ae38386 0x5449c4ae5855a 0x844d449398026 0x1c3c439887f056a) (w 0x2b9e06589390252 0x1a6a571c27915c5 0x1e543b64ae9912a 0x66c17889f295d7))) (q (q (w 0xc385810a93e7 0x1cac40e4aed85be 0x2bc61a4800a95df 0x1ab2579c47b0861) (w 0x1eba57ac4330aca 0x19fc2174af78692 0x2236446831e95f3 0x2bc257dc5450b25)) (q (w 0xb1c4ee82a9054e 0x2b0656086b095e3 0x2bf617a828d14b5 0x22de11988b7024d) (w 0x1aa257fc7970fc9 0x64c0914b018c0a 0x2c1653284409607 0x299621f8a650245)))) (q (q (q (w 0x2c1e1a4802d0add 0x48a584c8ad0e9d 0x1e960c884190f4a 0x296a53bc0cf14ed) (w 0xa045674b0b8e6e 0x10f443f87b0959f 0x1ac2586c3f50832 0xa6c44d4b0f8c26)) (q (w 0x2c4e2f786369623 0x35418f88f70565 0x16b431d4b15832e 0xc41a54b17879e) (w 0x2c6e336855a9633 0x25b2528c3d314a1 0x13142174b1d8686 0x2c863368576963f))) (q (q (w 0x10f2591c3ff0859 0x3cc2174b2587ea 0x4fc0528116964f 0x1b9c37880689653) (w 0x2c6658c85669657 0xc7a1a7c3bb069d 0x44a596c7d30ee2 0x113c2248189014a)) (q (w 0x2cbe1e785108227 0x15ac2b4860b0695 0xc842aa4b318a92 0x277259ac3871667) (w 0x2dc21749dd81e6 0x1ecc21e4b378566 0x16841a983768f67 0x126c05b8a0c9673)))))))) (q (q (q (q (q (q (q (w 0x17b42d389c8941b 0x2cee0c988a49393 0x2cf601480310499 0x1a7259fc8190d39) (w 0x237c15948d591aa 0xd042b748df8572 0x2d0e348869a9683 0x2d0a5a2c80311c2)) (q (w 0x78c11645e38bc6 0x2d1e1468b438b52 0x27ea53bc32914ed 0x255434e8a530cd2) (w 0x1b9448a49fb819e 0x27ec411881d0eb2 0x199c34c4915819e 0x271e4e386a093f7))) (q (q (w 0xaca5a4ca3d0561 0x1b6436987c50176 0x32c3e24b4b8dea 0x2d3e4e782b1169b) (w 0x2d4605b849b085d 0x271a4e1c9c3139d 0x13945604b538966 0x14263d985089583)) (q (w 0xc7a3d9c8930f61 0x23825aac28b033a 0x1e3a5abc31f033a 0x1a7434d83af093e) (w 0x2d66349869c875f 0x1ecc34e4b5b893e 0xdca502c693140a 0x235a537c55514de)))) (q (q (q (w 0x3b421a4b5d831a 0x2f406686d296bf 0x24462f6891096c3 0x2d8e23284ab0a19) (w 0x15ea5b2c4f50d69 0x1d8c3c382df0cde 0x2d9e34387b90f6a 0x19b416f875f0af5)) (q (w 0x2d9c2208b698ce2 0x1a1c083846106a6 0x2db60e6856a96d7 0x2d461598b510d39) (w 0x200a5b7c2090dad 0x275a401c28f0be2 0x21fc25586c11246 0x1f0c27649239126))) (q (q (w 0x2dc61b288a893af 0x2dce0cd86c1063d 0x1a4434985fd11c1 0x1a6a5bac69d0d42) (w 0x1e4c5bbc6910bd6 0x1b7c5ba849f095e 0x19a434f4b758d82 0x2de6449887f082e)) (q (w 0x21604280810a21 0x2dee310868b0d65 0x2df627a86c90d61 0xce24b0c5b512c1) (w 0x2adc5234b7f802a 0x2c925c0c5451332 0x152c2c74b8386a2 0x152c5234b858c3a))))) (q (q (q (q (w 0x78c2ae4b878c3a 0x2e2e2da892e9713 0x15625c6c1d90da9 0xaca5c7c2b10cde) (w 0x1b145bd4b91817e 0x4fc0c0813a9727 0x1b3c3ba8334972b 0xac4335869a972f)) (q (w 0x2d625ccc1e90bf2 0x179c34d4b59894e 0x11dc47845e78d22 0x2a963468aa491e3) (w 0x2e6e02084690251 0x18245cec601073d 0x262e0bf898a8c13 0x224c158866b0d3d))) (q (q (w 0xe041ad4b9f90e6 0x2e860fc890e8703 0x9325d1c4b311a9 0x29da5d2c2490122) (w 0x292253bc4670b56 0x1d5c43b8897103a 0x2e9e255869c9493 0x2ea609c80250279)) (q (w 0x2eae2a5861d0b2d 0x23625d6c4f10d69 0x11ec21a48d988d6 0xbd45cd40ed81da) (w 0x18cc2e94b9b8336 0x15412845d394a2 0x20b422b882a8c67 0x116c42548299052)))) (q (q (q (w 0x117c422482b88ca 0x20a6414882b108e 0x20ae29c859b0af1 0x20b629c859b0aad) (w 0x8144af48458bda 0x39c00548478f92 0x1f5c2ad484b885e 0xc34181495f903a)) (q (w 0x1eac20c4a51854a 0x242a3d5c0c90972 0x7e4128490b854e 0x2ec60ea86d4975f) (w 0x2ece02683450711 0x10ca5dac35306e5 0x2ede4c080f70cf6 0x206628988190d41))) (q (q (w 0x10c421783bb0699 0x2eee263839e9773 0x2edc2a384d989b2 0x28525dbc9810692) (w 0x206250ac87f1126 0xb1a40cc4b3032e 0x2ef620188710cfe 0x18841ad84470d61)) (q (w 0x7a415b4bbf920a 0x1b943eb8ab4856f 0x1f6a55ac69f103a 0x102c3404bc18f2e) (w 0x11043cb86729787 0x167429c8a6e8ce7 0x2f1e2f383ae978b 0x27162ce85391389)))))) (q (q (q (q (q (w 0xf461e8819d0a25 0x29725e4c4030865 0x84c2c74a5d8b3a 0xb9c4204bcb8a9a) (w 0x7a42f7882c979b 0xbc052800a905b 0x9325e7c42d085e 0x1f4a02ccba500b2)) (q (w 0x17cc42c47d38eb2 0x2e9630186a890b3 0x25ba57dc5b915f5 0x17142b3496f8b8a) (w 0x263e2e2898e97a3 0x15a25e9c0f70015 0x2c842204bd58cea 0x18e2590c2050fbe))) (q (q (w 0x155a043c089010e 0x21425ebc5390b3a 0x22fa5ecc84907fe 0x12ac48a48bf85ea) (w 0x174a5edc4650d82 0x1f1c27445d38c6a 0x27ac09146358dbe 0x16945b549eb88c2)) (q (w 0xcb40f6855897bb 0x12fc265839e97bf 0x2f8e08b813c97c3 0x1a825f2c071009e) (w 0x82c5ee4be79132 0xf3c2d0837297bb 0x41c22f8b0297d3 0x2fae35e86a09607)))) (q (q (q (w 0x25025f6c3410861 0x78c4ae49418cf2 0x167c29c829b05ca 0x2fbe5ca811692bb) (w 0x2fc607781f5058d 0x204a5f9c73b0459 0xcac5f44bf58cea 0x1d3c3ab87df0f12)) (q (w 0x2fa639b82b08657 0x12e43d24bf7845a 0x168c146822c8f4b 0x1e4c1aa8aa097f3) (w 0xfdc1fc86dd0efe 0x203e2a5880e9543 0x2e1a5c5c6051715 0x12fc3f54b878b76))) (q (q (w 0x29fe2a28a7e8fd7 0x26fa56bc2ab15ad 0x1a345be49bf8a8a 0x2ece2e28bb296fb) (w 0x2f724dbc59d136d 0xa8c0514bdd85da 0x2a3617a8a8c8147 0x2e02555c2f51555)) (q (w 0x263c4cf4b818b6e 0x267e0038b30931f 0x2c82598c67b179d 0x35c49c4b218d0a) (w 0x244e2d689129273 0x2a7a5dfc68b177d 0x118c1954a9f85da 0x2f3e1478b448657))))) (q (q (q (q (w 0x236256bc54f15ad 0x2f405148d987fe 0x2c461728b108147 0x244a40cc6c11031) (w 0x3243d2491383be 0x2f3e35f8bce8f4b 0x2b225fdc4c50d4d 0x2ff64a9834108f6)) (q (w 0x12625ffcac90acd 0x17641844c01829e 0xfd422b89fc9807 0x2042602c4ad01aa) (w 0x1c940cf48118b56 0x13d4239852e8e4b 0x181c2ff839e980f 0x7840e886d49813))) (q (q (w 0xac45a68bc69817 0x2d364398893139e 0x1a82606c49f11c1 0x30462fb8c0f895e) (w 0xc02609c6010d51 0x53c1814c158bb2 0x30662ff8568982f 0x2ad62fc83291569)) (q (w 0xb223fbc06f0fed 0x53c0bc4c1b83e6 0x28962da8a24983b 0x307e32d83b90ca9) (w 0x244a2cac3490b29 0x135435549138652 0x2f605e8a549843 0xae252ac0cf0831)))) (q (q (q (w 0x3443e247518ea2 0x224c4aa82b29847 0x1b2442e4c2590e6 0x197c34d4c2790aa) (w 0x1aa41e086aa9853 0x31c0c8892c9857 0x21742f68860985b 0x33c4174c2f90ae)) (q (w 0x30ce06186d29863 0x102a61ac09100ad 0x1754340859706b2 0x221c40e8996986f) (w 0x235a61cc75510ee 0xb8c1584c3b8956 0x7a44ad4c3d8536 0x20b614d82e3105a))) (q (q (w 0x253e2d383cf129d 0x1bd261fc2e5142d 0x2bc2620c773050e 0x27c16f4c4381e6) (w 0x78c172822e988b 0x3126449869a988f 0x1b7a625c46f1171 0xa045b94c4d833a)) (q (w 0x11437686d8989f 0x314e18682c498a3 0x4fa62ac1db0571 0x64c4fb4c57847e) (w 0x70e0e1821898b3 0x1a6229ec53d0df5 0xca42f684170f4e 0x316e201800a8f4f))))))) (q (q (q (q (q (q (w 0x1e3a62ec1f303f6 0x2cb45974c5f9816 0x31860cd828d05e6 0x36a611cc230571) (w 0x1a82001c0030e12 0xb7a06dc5f10976 0x17c43504709836a 0x31962f88c0e98c7)) (q (w 0x10f2401c49f1005 0xc41a6443d86a6 0x674147831e98cf 0x31ae00a88a898d3) (w 0x14425b6c32116d9 0x2182636c50d074a 0x31be424883709b6 0x215a638c3410869))) (q (q (w 0x216c42888431332 0x29ee53d831e98e7 0x2fa41194c758cca 0xf941c24be98cca) (w 0x6444fb4c778b76 0x24f4047805693ef 0xe7c1c6833f0776 0x2e1c1f2897b18ee)) (q (w 0x11c61ac84710b76 0x31de2f785a914d1 0x31da63cc5a90aad 0x10146004c778cc2) (w 0x31f6236886698f7 0x286c63fc48d073d 0x2e1c2dd83591172 0x2e844c780589903)))) (q (q (q (w 0x221c2aa498f8a8a 0x10bc4948adc9907 0xbc2174add885a 0xc3c46d4c85885a) (w 0x321e2a2868091b7 0x2dc06388dd106d 0x33c17889b29913 0x222e44582b09367)) (q (w 0x133c645c3ff18f9 0x2dd401e8126991b 0x21dc38a881d05b6 0x323e234819b0eae) (w 0x1dac40e8c6916e9 0x324e1478b4a9923 0x325633d84250ad9 0x213264bc689109d))) (q (q (w 0x224c5a8484d8d12 0x2d4632f866510e6 0x27da426c6871099 0x18842c749f78cca) (w 0x66c361831e9933 0x76c1408be89937 0x327e1448c9a993b 0x197c33286bf157d)) (q (w 0x32862ef86a6957f 0x1262651c1bd0431 0x329627c8405029a 0x10e409387131335) (w 0x10e623480410876 0x328221dc48d0d61 0x1b0c4dd47138936 0x31663328c589377))))) (q (q (q (q (w 0x1c5a526c1a31499 0x297a38bc65f0d7e 0x188c03b45e18bc2 0x1004262886694bf) (w 0x16dc2a2895314d6 0x329e200839e9943 0x66c14686c318e9 0x32ae34488509953)) (q (w 0x3284656c68710b5 0x2e4c42e4ca188da 0x32844ac8ca9195f 0x32ac42a8cad055e) (w 0x10e46304ca99076 0x21444b0885d0d86 0x210c234819b06b6 0xf3c3968c9a8873))) (q (q (w 0x11a4020828d0b5a 0x31863628a908e5b 0x10cc190872d10ba 0x27b462c80b718de) (w 0x1034332843907fe 0x11a4020819b0d2a 0x16ac64e4c599086 0x210c0208c5910ae)) (q (w 0x327262ccca910aa 0x210c42d80410b4a 0x316641d8c591952 0x254c0e685df1579) (w 0x19942db8545130a 0x2dc3a94ca98cbe 0x11b463e84310936 0x216c342885117b2)))) (q (q (q (w 0x197c33283411952 0x3dc21a4753881a 0xa0463a4c7d8686 0x66c157875312b2) (w 0x7342b64ca98d82 0x261c63a83210bbe 0x66c32f828d0e5a 0x111c35c472d8d82)) (q (w 0x2352658c3ff085e 0x1a0c658849b1482 0x1884360819b0cbe 0x1514396885d12c2) (w 0x11a44f680b70872 0x210c02086650336 0x49a21cccad1952 0x25645a6870f05b6))) (q (q (w 0x104234843910ae 0x66c3608ca91086 0xabc32f885510c2 0x1de221cc83b18b2) (w 0x26a419b872d8dbe 0x12a401d8041112e 0x294c50789f30eae 0x66c57380cf0aa6)) (q (w 0x26a6332866308ca 0x216c5c98b4710b9 0x26cc41d868705ba 0x1d5c3aa87150dc6) (w 0x26a442b8959056a 0x21240678bdb10c2 0xabc332883b10aa 0x2eb453542dd8872)))))) (q (q (q (q (q (w 0x1b1c34188790873 0x126c21c86a69353 0x33c3638683141e 0x214221cc9a91092) (w 0x10e422d89f3929a 0x10e616e89a91092 0x217423b89770c11 0x16ac2d483211086)) (q (w 0x1d5444385570ab6 0x133443c82b10bbe 0x31da4d4c6610cca 0x33c15a8755110e) (w 0x199442b89a91092 0x1b1c157843912b2 0x1822573c83b05ba 0x1884358865309e2))) (q (q (w 0x1b1c2cc859f10b6 0x18842dd8652968f 0x214427a8a38969b 0x2d3451cc85b0d0a) (w 0x2d1c62cc5570bbe 0x126c573885d07ca 0x198c330868314aa 0x1d5c44b8a771086)) (q (w 0x33c15a8755110e 0x1b1c42b89a91092 0x20ec21c895905ba 0x214215ac665055e) (w 0xad422d8a559296 0x215c4ac89a91092 0xb7415786c70872 0x11ac64442b59076)))) (q (q (q (w 0x10e6424885117b2 0x2f6427a846b0891 0x216c1ae868510a2 0x32724d4c8490d06) (w 0x1d4c42180410b5a 0x23c2573c8490d7e 0x20dc26789e113fe 0xd0456f803313ee)) (q (w 0x6344f649e188ee 0x11ac26784390a5e 0xd6c41b843709ea 0x26a4020896113ee) (w 0x27de42486651086 0x309c4fb85c113c1 0x14044248ae710ba 0xad4430883b05ba))) (q (q (w 0x12d435f8b4493c3 0x21dc40e8a0f0946 0x1d5c0678715151a 0x22424fbc66514a6) (w 0xe7c14a81a309e2 0x163c30385ff04ea 0x15143108b4d144e 0x1a0c1f28a3907ca)) (q (w 0x25845be835a9473 0x169442d8adf8c42 0x20ec2cc8a391086 0x28e62e08a3895cf) (w 0x28e442180411939 0x27dc42e8c2715ce 0x283c24d84b9106e 0xb7428089e1019e))))) (q (q (q (q (w 0x278615a88611076 0x23c421a89ff071d 0x1a7c2ad849b0642 0x167c42d8b4d0bbe) (w 0x20ec330865f0b32 0x198455c83e508ee 0xe7a4fbc8491076 0xddc1a88bab12f2)) (q (w 0x177c32c83c707c6 0x8bc2ab827f040e 0x1042d5862117d2 0x1a0c4fb88431352) (w 0x2afc613885d0cc2 0x1e2416e850110ae 0x1d5444386e30eae 0x25641588877103a))) (q (q (w 0x1994157883b13c2 0x32aa117c2b510c2 0x1a0c2cf885b08e2 0x126c1f28c591076) (w 0x33c53b8a0f1086 0x309c3aa8887045e 0x256455f82b110ba 0x198433289e110ae)) (q (w 0xb742808119055e 0x8be15a88611076 0x2d4439982d90461 0x1042d6846117b2) (w 0x2afc42b87531086 0x212422a86bf051a 0x289c0138c3492f3 0x29407e49e1930a)))) (q (q (q (w 0x323421888ff004a 0x27841af83ff09ea 0xf942e0838f070a 0x2df442849e18682) (w 0x210c4d484610c42 0x115408c89e11353 0x27dc4d449e19092 0x1d5443b8887103a)) (q (w 0x278442b89590562 0x19944bc885d184e 0x20ec16e8501055e 0x25e611782b510c2) (w 0x2aac34e84a311c1 0x197c35f8aa90bc6 0x294c43b881d0ed6 0x11c465649a98cca))) (q (q (w 0x210c4d4885d184e 0x25e422d846710a2 0x20ec15a8861045e 0xb7428081190d06) (w 0x1b1c364885e845f 0x2940b680fc856b 0x23fc64286ab0a5e 0xffc23584cd11b2)) (q (w 0x30e4158416d89ea 0x5b6363816c85bb 0xe7a238c62116f9 0x217e3558c2b098a) (w 0x1a9a46cc5490d01 0x27f24bcc4d70c16 0x11dc49e49a98972 0x260c59149e18996))))))))) (q (q (q (q (q (q (q (q (w 0x101c34049f788d6 0x7a41448c74941f 0x2154361819b1473 0x13e4440842e94ef) (w 0x22062248113101e 0x15144c089310d01 0x1a0c11783ff0b72 0x2aa453b88569553)) (q (w 0x32b44308caf1956 0x1d6448b843494ef 0xe7c411833b1436 0x215c40784f90e2e) (w 0x1d4c1ac85bf0892 0xffc332868308da 0x94416d88aa8ea7 0x15a42ef898704fe))) (q (q (w 0x8bc32f85b90a8a 0x22ae42184690336 0x215c4e481d91925 0x1c440e680cb1156) (w 0x32446478c3d110a 0x1d4c42183cf05f6 0x464157865f10ba 0x29dc65586c1045e)) (q (w 0x44c49f48ab90aa 0x11b41ac8a470936 0x323c40e88430d3a 0x46432f868310ee) (w 0x2a089c3ff0d82 0x13e424c8aa50162 0x17fc4c18213098e 0x2edc4df856b0b1e)))) (q (q (q (w 0x18842de83ff0a8a 0x2c445088568163 0xac406381cd106e 0x16f431081130566) (w 0x8bc33286831156 0x2c642a8a771956 0x26ea089c9830ad5 0x22ae360865f167e)) (q (w 0x1aaa058c0b11959 0xdf421949178d8a 0x181c1cf493f885e 0x2726301856c930f) (w 0x258e45085f912c5 0x1d5c38a82db1365 0x2c4424866514a6 0x152c2cb40b190aa))) (q (q (w 0x3945e949b38c4a 0x29de35f885c9437 0x260400580ad0d01 0x214427a846b11fe) (w 0xaca056c40d17b2 0x199441187590872 0x217221cc0b10d12 0x10e438b88ff96fa)) (q (w 0x161c056843990ae 0x112411782130b06 0x4640b688610d06 0x214427a846b055e) (w 0x10343448bd90162 0x2aa446484389553 0x4640b68861045e 0x1a0c058840d055e))))) (q (q (q (q (w 0x2b221cc68910a2 0x11241ac898f0012 0x11ac27a840d17b2 0x9fc124498f90a2) (w 0x1e5461e8637039a 0x1c5c411881f0eb2 0x263c42b8c2f0b4e 0x16142c0885d0d7e)) (q (w 0x10e430986210b12 0x112443083591086 0x2f6427a816d08d6 0x8bc341868910a2) (w 0xabc08c82fb0162 0x1b1c358422f881a 0x1afc2f98c288873 0x10e443088ff0b03))) (q (q (w 0x207405884f50d06 0x16163328a5310ee 0x162627a86c70d69 0x21742c4858110c1) (w 0x214434185850c42 0x21dc40e80b10d12 0x8bc424866514a6 0x2982058c2f1195a)) (q (w 0x24d4217422f8b56 0x8ba2c0c49b0966 0x65c63a422f8cc2 0xca423184168b0b) (w 0x2db420b45898cc6 0x263e1468b1691ff 0x1da530cac50d35 0x30c5564aa980a2)))) (q (q (q (w 0x199415982b1003a 0x184c27286b6955b 0x2b9e3e88982958b 0x1b0425589df0b11) (w 0x1c4c2aa49df8cbe 0x1c9c5ac819e8e27 0x178c2f886f911c2 0x21dc01f881d0d36)) (q (w 0x19941588be918ea 0xa3417780b10cbe 0x2f642378580833f 0x1c9e21b84ab1092) (w 0x194c04cc0990ca9 0xeb400d8b2a962f 0xa342d48bf6967f 0x2e9a5a2c66503c6))) (q (q (w 0x2d0a5a3c65f0d82 0x8bc3ee873b05b2 0x2d12117c1e3051a 0x17c46064b4385b2) (w 0x207434d869d0bc6 0xac463a8877033a 0x8b25a2c65f0cca 0xac43aa86e305b2)) (q (w 0x1a7216cc28d0cca 0x21dc40e869b1006 0x197c33282b1168a 0x29ac55348038d7e) (w 0x26640e281bd154a 0x215a552c5451702 0x1b1442e8aa51686 0x2144343885b05c6)))))) (q (q (q (q (q (w 0x15aa5a1c83b0d12 0x25ec1cf8b45867a 0x25840de880f0d9a 0x15145c089990b6e) (w 0x16044244b5186b2 0x207433d869d168e 0x309c43b85bb120a 0x215c55f8b1110ba)) (q (w 0xd645a1886116a2 0x20bc32f868308ea 0x1a1c42d82e30162 0x20ec35d868910a2) (w 0xb8c0ed82d88b77 0x11bc4a342d98b5a 0xb6442e4905906e 0x16ec421883b0d8a))) (q (q (w 0x14040ed819e957f 0x1aec42e86cd0b5a 0x21842dd88431076 0x1d64451419f957e) (w 0x309c393869d1046 0x197c332819f0c5a 0x214417180b1105e 0x218441d86bb0d12)) (q (w 0x2d7c41b419f957e 0x21cc3518b368b77 0xc7c0e687690ad2 0x251c41b81970b0a) (w 0x2c4417866507fe 0x1aec344885105c6 0x16e414486c710aa 0x67c343885b0a8a)))) (q (q (q (w 0x31ea2c2c6c510ba 0x2afe3518a6b09f2 0x2afc4ba8a090015 0x15142dc830f15ca) (w 0x19944248b15106e 0x1a2442886bb05c6 0x216c14486c710aa 0x1b1442e819f0d0e)) (q (w 0x2afc2378584957f 0x1a2442880b1105e 0x2afe27c86b88b0b 0x26fc30385ff073e) (w 0x208c3ac8c3d039a 0x1c9c366869d0c42 0x1aec32f86830a02 0x1a1c42d868910a2))) (q (q (w 0x161443080b1105e 0x2f84312858e966f 0xffc056842f0426 0x2b62dc854510a2) (w 0x10145a1c4c31801 0x189435c4b5189ea 0x114441b8b51073e 0x15ac1de80ad1092)) (q (w 0xacc0e680b70ad2 0x1a6c4118759187a 0x215461384f50be6 0x197c3328683166e) (w 0x16e42a286bb05c6 0x216c3448851033e 0x2b62c288610d0e 0x1d6437288ff1879))))) (q (q (q (q (w 0x12ac5a38823103a 0x11bc239884910aa 0x20bc33180ad08aa 0x151434488510162) (w 0x67c343885b0b72 0x30ca056c58510c2 0x2cfc2ad458583aa 0x1d543a5888704e2)) (q (w 0xa24158819d032e 0x19940f485ef1472 0x217447fc2e30cc2 0x2b442b86bb0d8a) (w 0x19944b188609473 0x215c35d82e30cbe 0xe7a4b1ca39015a 0x25ec4078907067e))) (q (q (w 0xd6402a875313b6 0xb8c058882f0d06 0x1a24428868710b6 0x309c056819f0d76) (w 0x258c42a86c710c2 0x21245ec84309473 0x169c2aa83210652 0x16fc51c4b378cc2)) (q (w 0x28e60cf868710b6 0x2dc51c8b371085 0x20743ac87d70566 0x218461787171046) (w 0x215461386c70d92 0x1a24171866512c6 0x2124b1c0ad10ae 0x1f0402183d1148a)))) (q (q (q (w 0x24e43bf877d0dde 0x1f2c1b9837906ae 0x2c433186650f06 0x76406185e08087) (w 0xacc20b855517be 0x21cc43f87d5187a 0x21742d383cf0086 0xca44ef88610d8a)) (q (w 0x11cc424884310aa 0x258c22a846f08ea 0x67c10f80ad10ae 0x198c33086650d76) (w 0xb8c34380b1105e 0x2c3a042c68910a2 0x177c535863909f2 0x7343b685690f2a))) (q (q (w 0x16e41448c75063e 0x65c16c83cf1076 0x251c65088371086 0xb8c058882f0d06) (w 0x1b0c042868910a2 0x2b6343885b0a8a 0xd141cf8ca50015 0x84c4ed886d1252)) (q (w 0x266455285b7101e 0x13e435a419f86b2 0x282426e834a86af 0xd5c53586a7125e) (w 0x210c16c883b0b72 0xa2458a8837033e 0x1a0c2a280ad1092 0xb8c058882f0cca))))))) (q (q (q (q (q (q (w 0x1a24428868710b6 0x20da056c6c3010a 0x23fc42b419f90da 0x216c65786c3015a) (w 0x260c42440ad8d0e 0x16e406186250ad6 0x20ec36986b309f2 0x7340ed81d50d6a)) (q (w 0xacc37a801d0a8a 0x208c3b8875918d2 0x199434187270d3a 0x216c058882f0cbe) (w 0x21434488510d0e 0x218417188030d82 0x1d4c42445e1815a 0x1b4c59b80c31086))) (q (q (w 0x31a415986f5016e 0x20743b887590fae 0x7b40ec883b1046 0x215c61789590e2e) (w 0x216c15786650bc2 0x1b0434488510d0e 0x218417188030c5a 0x742c241d9815a)) (q (w 0x13e4358401d8dea 0x73460489be8b0b 0x1a744118759187a 0x2c4417865f0e4e) (w 0x216c31085850d82 0x1a2442880850d0e 0x1d6445045e18d06 0x160238bc8230ddf)))) (q (q (q (w 0x1a745a3884917b2 0x215c38b86c10cbe 0x2c441786650bc2 0x2b4430868905c6) (w 0x301a056c1d910ba 0x189431488af10fa 0x1ac20ecc4f50872 0x214056885509ea)) (q (w 0x10e6341868910a2 0x2b6c41b84511091 0x301c1db839f0986 0x189431488af0a66) (w 0x197c33286bf0872 0x76443084f505c6 0x214404280ad10aa 0x20bc343885b0d12))) (q (q (w 0x21720ecc6830162 0x1a1c42d81d908e2 0x1a2442880ad10aa 0x7665b28854815b) (w 0x10e635884470b19 0x10e4312886d1285 0x16e41448b15106e 0x199434182d91076)) (q (w 0x1b0c237884905c6 0x11d4421847310aa 0x20bc3448851015a 0x1a1c42d85450162) (w 0x16e441d42d9810a 0x1bd41908aad0ad6 0x6743ac86e5082e 0x22ac411881d039a))))) (q (q (q (q (w 0x21842558b471006 0xb8c331854505b2 0x212422a868710b6 0x215423a884308de) (w 0x1a2442880ad08e6 0x162216cc0b1105e 0x218443f87d50e26 0xca44ef822f0086)) (q (w 0xf3c16c88570b4e 0xb8c34386610d86 0x11bc4248455010a 0x11cc42a84751086) (w 0x20bc3448851015a 0x16d45df40438162 0x214343885b0a8a 0x1a2442880ad08ea))) (q (q (w 0x10c42e80b1105e 0x162437787ac845f 0x218430486a70936 0x1614117885713be) (w 0x1a0c021885d0c42 0x1a1c42d82e30cca 0x210c2378849010a 0x2b4239885508ea)) (q (w 0x2c4417868910a2 0x2161e383788087 0x2b601980b70269 0x2a058c7d90d35) (w 0x307c1cf422f805a 0xde61a4896c85b3 0x2d221cc06b02f9 0x3ec00544718296)))) (q (q (q (w 0xc41c4458181ce 0x7d45dc4585804e 0xa045394589858e 0x19962008c008bc3) (w 0x1bbe06f80ef0015 0x18141a58031137d 0xac2389c3bb1716 0x12743b947179846)) (q (w 0x1c5a3a9c50d18da 0x65436c47179816 0x12b406a8a208efb 0x1f66140831e8f07) (w 0x1c92401c1971745 0x1ecc50940818102 0x6d60da857a8f67 0x21f61fe809f0881))) (q (q (w 0x2ff2455c3ab172d 0xc3416148af8b82 0xd042e083848587 0x14e42cf8ab891ff) (w 0x1c5c14f8b909273 0x125e24b840a8e2f 0x23324a3c3e90719 0x151c2ee496388ae)) (q (w 0x19ac333888a92db 0x2666078800a9117 0x21b24a3c5c7128d 0xc3c35586a9182a) (w 0xd042e2838a93bf 0x115c4244a0980aa 0xb1c5f888649443 0x7a415c486581e6)))))) (q (q (q (q (q (w 0x2ee401884309473 0x11c62038470948b 0x112539c8e71085 0x320a552c6ed0666) (w 0x1c92556c7a90cce 0x6f455b40898112 0x210a56dc5930b1a 0xa946294b0f8b4a)) (q (w 0x2cfe174883a966f 0xe7a5a3c02b0699 0x3544424b518f5e 0x2d9610589c496bf) (w 0x292a5b6c8bd0591 0xfe44fe4a4b8416 0x1aa42648b9c96fb 0x223a5c8c6ab1856))) (q (q (w 0x444225488f855a 0x2e7623189ba8897 0x260a5d1c3450add 0x1543f14ba7898a) (w 0x37c203810f0276 0x253c4de4bab85ee 0x1c124a7c5ef0512 0x21c2382c1d503ce)) (q (w 0x1bbc16582c50552 0x231c163490b9216 0x2f4e17b890a977f 0x20525bec0c316f9) (w 0x20562d385ef079e 0x242e42088f31215 0x1f5c3728b1b082d 0x2ff62de885a97d3)))) (q (q (q (w 0x162616381f70b11 0x219607988650806 0x2bc2603c5b910b5 0x16e42b54af183ee) (w 0x2c7e2008b1e981b 0xb1a4e4c5471391 0xb1a60fc2a901be 0xfc5b74c238cfa)) (q (w 0x30e61058bf8986b 0x23b2629c91b1879 0xe841ec4c5981e2 0x261462e843098eb) (w 0x17e45f34c778682 0x31045ab4be79142 0x2df614f8b7c98f7 0x3072641ca2909bd))) (q (q (w 0x30ac6414c1d8992 0x2a443898b8a9913 0x32361878b908e27 0x3102647c0350251) (w 0x182c3564c4196ee 0x204614088109923 0xa9423888710591 0x324e0078b2a88e3)) (q (w 0x1c3a648c4dd1921 0x3346474c9d8e3a 0x38e0718836991f 0x20ba015c02b0695) (w 0xa94161434b85ea 0x25460f989508587 0x95a650c1990de9 0x512558cab103a6))))) (q (q (q (q (w 0x20ea244c48907f2 0x2bfc2be4ca590e2 0x2bfe22c83531426 0x20ec654c2ef1081) (w 0x32b6251869c9957 0x32be1fa84590879 0x20ea658c4b50ee5 0x171c47a4cb38b4a)) (q (w 0x32d633a85dc91eb 0x1aac35484c10c11 0xb0c47c88bc996f 0xa2458948f9861a) (w 0x293e3478a4e9973 0x329265dc15d082d 0x8c5364ca595ca 0x8e03181eb006e))) (q (q (w 0x29b60cc803d13e1 0x83a65ec0410461 0x82436a41b7836e 0x32fe25a88e0841f) (w 0x240a26ac4d51285 0xa6c529490388b2 0x294e54188e09287 0x2a0e0c880c90245)) (q (w 0xa3c660c195063d 0x30c14f82b2851f 0x70e13c81c29987 0x26ca5a3c3bf168d) (w 0x1a2c51549b38d16 0x2afe3468abe9457 0x2fc25edc2f117b5 0x1a144e24bf185ee)))) (q (q (q (w 0x251e0298946938b 0x32ba58ec47b1639 0x15146064caf8d0a 0x30761878c1c981b) (w 0x276a634c6c318d1 0x1b0c4c749db88ea 0x2d963448b64931f 0x292a3ecc2ef0fb1)) (q (w 0xba461c4a4b8b3e 0x331617788a29873 0x200a663c6cb196d 0xbdc43248038d82) (w 0x324e03d8c9290cb 0x2bfa4a7c6c3129d 0xbc45a74aff8d0a 0x32063478c80969f))) (q (q (w 0x281261dc6c11875 0xcb40114a05893e 0x30de1ce8c368047 0x276a331c6631541) (w 0x115c3c149db8b7e 0x292e3438a4a8f07 0x1782550c2f11859 0x11b464045e185de)) (q (w 0x30ce06b8c32985b 0x30da011c0c50045 0xfd43314c378a96 0x242e485882e8cc7) (w 0xfdc2454c819076 0x3326198841e8917 0x125a665c0890c79 0x6444d740b38166)))))))) (q (q (q (q (q (q (q (w 0x8cc1b6863c892f 0x1f5439a87950aba 0x77c3b4876b0eda 0x1245dc4ccd8bde) (w 0x9f410d4ccf80aa 0x334612e8ad70bba 0x2c7a61ac0391869 0xc40054b1f816e)) (q (w 0x321e643835c99a7 0x33561a480f10869 0x335e2e389731275 0x335666a88b30015) (w 0x316648f8c591599 0x266266cc3410b8a 0x45c09b499981c2 0x30662a38c1899b7))) (q (q (w 0x237464280e50015 0xa044464cdd899e 0x302c05d88de99bf 0x1f444fb48df969e) (w 0x15da4bdc3ff12f6 0xbc446f45778a7e 0x27de303856691bf 0xf6e373879b07b5)) (q (w 0x337a453c30b114d 0x14e45994ce183be 0x128c1fb89ca99c7 0xffc643897a87ef) (w 0x17ac3c9497b88d6 0x321e35089cb8bfa 0x229a672c49f1395 0x181c2b748a7854a)))) (q (q (q (w 0x114c461849899cf 0xa240f48aa088a7 0x33ae156800a99d3 0xb224e1c0c71385) (w 0x52c43842418482 0x33b607c88a702ee 0x1d5c38a81070245 0x33c6663885c99df)) (q (w 0x24ae1f289471255 0x20e247bc8f70fb1 0x9456648398512 0xe140498057004e) (w 0xe7a012c3410716 0x23f413540938676 0x2e8c005433b9936 0x160247ec951117a))) (q (q (w 0x7dc2b58acd0a92 0x26125d1c3410b8a 0xd7c2018cf3917a 0x219a67acc8b10ce) (w 0x11dc33d854717c2 0x33d42ff8be099ef 0xf942e088ff12a6 0x216a47fccf708ee)) (q (w 0x152450d4c2d985a 0xd04210891f0866 0x286c5e4800a99eb 0x2edc67a81f11793) (w 0x1ab267ac3410b8a 0x19bc2ad4cf9861a 0x33f64e4888299f7 0x20c267fc7351871))))) (q (q (q (q (w 0xf0427148318616 0x34062e3865a89c7 0x339a681c0d50571 0x7541584ce7867a) (w 0xae2682c6d50f8a 0x3414683c0d703ce 0x2c6658c85689a13 0x72a015c3bf0055)) (q (w 0x14c04d42118422 0x26e3498cac80a7 0x252a1dfc4b518c5 0x7345444c638d92) (w 0x1b6a544c2d70456 0x1a8450a86910756 0xeae449809b0d3a 0x1b6e54689a31555))) (q (q (w 0x268e083868914c9 0x122e34984a30915 0x238425a85f70d41 0x20ca2fbc09b0bce) (w 0xc2c418883518c6 0x1c0c34386189063 0x2d8456885430e56 0xb22209c0cd0826)) (q (w 0x27440d9883381c6 0x324c13781cd0026 0x2aae12981230252 0x150c09082db0e55) (w 0x1bd456886d31152 0x14ec29f8c7285b7 0x324c009826e8a87 0x1cac16a8c638242)))) (q (q (q (w 0x150c38186190d0e 0x2aac233840f05b6 0x17343488ae30826 0xc043c989cb04a6) (w 0x128c25582a51062 0x1b7c3fc86f5096a 0xc0c0a080a285b7 0x12ac152883105b6)) (q (w 0xb6c31a876485b7 0x207c10286e90e9a 0x310440b8823103a 0xa2425584a3096a) (w 0xb22207c281050e 0x334595826f039a 0x1d343748aab016e 0xdcc454441384a6))) (q (q (w 0xb5c2d886fd024e 0x2fa433681bb041a 0x9bc1d383ad082e 0x1b4c0d98833039a) (w 0x208c3a686e915a2 0x1bd440e86e50f0a 0xc0412986df0fda 0x20c418181410146)) (q (w 0x33222d8c817054a 0x208c20985b1019a 0x20c4180881d0dca 0x7344194413854a) (w 0x2cac369826f0366 0x7ac2ad45b18dea 0x15ec40385b30822 0x205c3ef82d705aa)))))) (q (q (q (q (q (w 0x318c343881d0fae 0x1c0c30c85b1019a 0x17343488ae30a86 0x1d34374881f0f26) (w 0x94c3fc87ed1046 0x122c4e588170146 0x1f1c27588210282 0x1b7c3bf846706aa)) (q (w 0x107416b8a5883d7 0x208c37488170242 0xb7a208c81d0dca 0x31ca0dcc6610372) (w 0x6ec2ad8207041a 0xeb4208811d0372 0x6cc41981cd04de 0x1d6c56886d31152))) (q (q (w 0x20743eb88230e9a 0x28c18082530dea 0xa9441883030282 0x1bfa08ec467102e) (w 0x7ac08e833100ca 0x272c209846707ba 0x1e840a084eb0916 0x1b7c18183010f8e)) (q (w 0x19641082a51062 0x20da08ec9450d71 0x26c64341bb8616 0x4720f5c0650dbe) (w 0x2a045b081b304f6 0x1bd427287c709da 0x1b943e78b630dbe 0x9be232881d1042)))) (q (q (q (w 0x3104198c5fd0d41 0x9bc18043dd8136 0x19603281bb054a 0x105c09380cd16e1) (w 0x41c3448ab30882 0x1b9403283f508b6 0x208c40e82050dd2 0xa2420783dd102e)) (q (w 0x20da032c281050e 0x6ec419826f994a 0x51c41b440f854a 0xb6c03c80770823) (w 0x103c12c83030e22 0xb6e15281bb0602 0x17420e802104d1 0x17f4334887b019a))) (q (q (w 0xb6c46b869d03d6 0x94c051840f0366 0xa9418183010282 0x1d1c3b6876b0ece) (w 0x224c5bb809b10fe 0x6ec032831f0ed2 0x2d8c1d589d683d7 0x7ac16dc4650956)) (q (w 0x224c04d876f0f9e 0x7ae032831f0ed2 0x1f0c3b984b50755 0x26c3b284e90f7e) (w 0x21ba1d5c45b1126 0x1e3c3bb833706c6 0x28542fe85f9019a 0x12ac61d89230a26))))) (q (q (q (q (w 0x7ac1fa845b0756 0x1dbc3e78767040a 0x1da44498b770136 0x2a220f5c065063e) (w 0x46436d89f1016e 0x87c18f876b0e6a 0x73c36e43638076 0x22c16b805d0456)) (q (w 0x119c20a83d50242 0x28c3ce803b06c6 0x5043c9877311c2 0x1d9c15288310606) (w 0x1dac39a87110eda 0x2ddc04d84b5063e 0xc7c3b4889303d6 0x82c2bf405d80ca))) (q (q (w 0x185c23383550b5e 0x1fa43f98a9f06c6 0x1dcc3c788e10ef6 0x17f42fc865f0cce) (w 0x28c02e88d70d3a 0x1dac39a87670fbe 0x5040f58b770136 0x1da444988310606)) (q (w 0x1761528065063e 0x1721b1cc2714a9 0x26c3b787cf05b6 0x19418f87691126) (w 0x1f0c01d86f880bb 0x1d9408384e913e2 0xc7c22d8767040a 0x12d42fe88d685b7)))) (q (q (q (w 0x224c04d82da8757 0x7ac032831f0ed2 0xdac54b42db80ba 0x1e3c3bb83370082) (w 0x28542fc89cb0dba 0x12ac61d8513017a 0x17422d8c8f05b6 0x1cd4388887f03d6)) (q (w 0x26c3b787cf0ed6 0xc7c3b4889316ee 0x28ca02ec0650756 0x184c42a88510d1a) (w 0x1e54595807f0c72 0x9b413580190eda 0xa940dd830104a6 0x2f618f87690e8e))) (q (q (w 0x1d940f5c39709d1 0x17cc61d80bd05b7 0x26c5bb83ab00ba 0x1d9c3b482051126) (w 0x274202ec065063e 0x11c09082d70a7a 0x1eac20e8467066e 0x1c6456886eb0912)) (q (w 0x1b7c37a86e70ef2 0x994131806300ce 0x1b940af816304c2 0x208c40e86e90e46) (w 0xf7425c80c9102e 0xa04143805d0972 0x1074233878a808f 0x22c4031866913aa))))))) (q (q (q (q (q (q (w 0x21fc44981630136 0x1da42fc85eb0e3a 0x11c18f83ab11ae 0xbac02e84b90192) (w 0x9b400c826a808f 0x208c051874d0daa 0x32c4350405d902e 0x19602e809b16ee)) (q (w 0x272c04d848b1041 0x94c0d980650147 0xc0c180840f0282 0x1f0c27582a50376) (w 0x2a6c65086df0df2 0x2f60c8819b0332 0x6402e8ad10e11 0x9b41358a9b1942))) (q (q (w 0x205c411875b0e9a 0x2ddc65f86a080bb 0x1760cc805d0136 0x2d8456881b9100d) (w 0x328434984a3019a 0x1b943b282db14a6 0x205c40e875b040a 0xfd418a819b0332)) (q (w 0x336344810708b6 0x17ac066809b11c1 0x504129805d0bfa 0xa940dd83030602) (w 0x1a2408381910332 0x11c18c8315017a 0xe441ca80cc80bb 0x1d9437c87c309d2)))) (q (q (q (w 0x66c0cc8817040a 0x9ac00c8068817b 0x207c4ca401984da 0x9ac3a2874b0df6) (w 0x19415081cf0412 0xc040a082530146 0x13ac15281bb0606 0x1b6436f86f50f86)) (q (w 0x82412b40658df2 0x19ac25a82df0032 0x272c5bb869b0d42 0x1d943dc87630e9a) (w 0x1f0c3a086f109d2 0x1be403786e70dbe 0x2f404d8689020e 0x66c0cc819100ca))) (q (q (w 0x17402383150632 0x11e25a83308033 0x268a02ec1fb0591 0x22441fa845b09ca) (w 0x21741b1825900ee 0x5ac0b288550016 0xc0457280b701ea 0xa941858303028e)) (q (w 0x1dc269843880cb 0x96412e839f0346 0x28e17e82c480d3 0x2154034840f043e) (w 0x51c1808c1702b2 0x1a6152830b0606 0x1e92032c11900ca 0xd8c1fa845b020e))))) (q (q (q (q (w 0x1aec032883710aa 0xc7418b86bf0d82 0x25cc02940198032 0x19619e83c480a7) (w 0x1e4205ec2f5189d 0x178c1df88e1179e 0x13dc52f40cd8136 0x3d636486b50d66)) (q (w 0x24e40ef8bf30fb9 0x250c41e41658b3e 0x1d6440b82050eca 0x252c35a84e51046) (w 0x14c23f416b8d92 0x3d40d1806b1012 0x188c35a84f71296 0x20dc1f186c90d66))) (q (q (w 0x1acc30f8bad073e 0x22c434e849b0d92 0x464413840d02d6 0x14fc16d40538032) (w 0x12d43a78205115a 0xa6c1fa83f7110a 0xd8c42d80cf122a 0x209c341868b1082)) (q (w 0x68e28080190232 0x1ac42b80651085 0x20ec41b85f717ba 0x1e4280836310b6) (w 0x2eb407a83eb073e 0x1b2435986210c3e 0x1a7434d849b0bbe 0x209c029816b1162)))) (q (q (q (w 0x68c42e80190232 0x14c22d836280a7 0x116c67740538a02 0xd8c032c0cf1286) (w 0xc74035c5011082 0x6408c882700a6 0xc7465f891480a7 0xd8c035845b0332)) (q (w 0x6408c88271082 0x14c34886930a02 0x1dac40e80cc80a7 0x64420894310ee) (w 0x6408c88270d7e 0x2f6c42a405380a6 0xd9c1aa406b9082 0x1aa066c57f0af2))) (q (q (w 0x32da00cc01900a6 0x214c41e884f061a 0x30aa029c2b51296 0x2182035c6c5061a) (w 0x1ac430416b8032 0x1aac4ef8c8280d7 0x1ac43086c5061a 0x210400c840d054a)) (q (w 0x14e42e801900a6 0x2182035c4ad02bd 0x68e00c894b0d8e 0x1aac18085d910e9) (w 0x1b1c1868c2b0d52 0x68c0dcc2a510a6 0x324c09441a38032 0x1d1c38883a104da)))))) (q (q (q (q (q (w 0x1dac12e839f13d2 0x2dc07189910ed2 0x11c40a38c9f0512 0x94c5288837182e) (w 0x51e152830d0602 0x107c6348b9d18d5 0x1b943b487cb0252 0x1ac38f871d0e22)) (q (w 0x21540a380c9095a 0x46452888c30282 0x19b42e94147843e 0x22a400a841b0cd2) (w 0x4a42768511165e 0x82637c87c31502 0x14c0b581a3028d 0x29c0df822e80a7))) (q (q (w 0x14c17e8b370586 0xc341808a510232 0x2152029c16b054a 0x68c02980a78336) (w 0x2152029c84110a2 0x6e44144147929a 0x20fa0d1c861028e 0x21840d1883d129a)) (q (w 0x103408c805308ca 0x77c11640198032 0x245e140538b52 0xc4461041a3838e) (w 0x20d41868cc68373 0x21345c98c96845f 0x6440648a6484c3 0x1ad40dc84e5045e)))) (q (q (q (w 0x98422d83f50d8e 0x1b145c841b9886e 0x99642e8311045f 0x139453280c9106d) (w 0x116c1fa86c50d6a 0x6e41328a6710ba 0x245a0dcc43704c2 0xc344ef8cc71912)) (q (w 0x6e433c885d0d8a 0xe7a0dcc40d020e 0xc341808c2b0bb6 0x1acc1528a51092a) (w 0x17641cf42618d6a 0x30ac35586a91452 0x98433c830d0602 0x2a0c64e806a84c3))) (q (q (w 0x9b2064c19b0192 0x1da44f887471926 0xe842ef8c9f0512 0x66c436839f19f2) (w 0x21c417e4265906e 0x9740718b370592 0x20dc5728c1704ca 0xc040a082530192)) (q (w 0x21541528a51061a 0x41c13086bb0d8e 0x21040dc845b0232 0x13b200cc01902d6) (w 0x13b459740c98fe2 0x38e0948a811152 0x18ec28886131481 0x98667888548373))))) (q (q (q (q (w 0x62132c05f1151 0xa34104401985d6 0x1c543a780cf05e2 0x66c3ab87cf112e) (w 0x3363bf80cc8413 0x326597803d0191 0x314a150c14702d5 0x7a429d832906e2)) (q (w 0x3244104885707b2 0x305c180839f04a6 0x1b9c3cd82f11286 0x82618785cd0106) (w 0x2174006828d01c5 0x824155822f0016 0x1d4c41b830f15ca 0x13b4035851118da))) (q (q (w 0x1b7c38c87c7028a 0x27b418f80830dea 0x1dac3e787210536 0x40c44b8a8110ee) (w 0x250c3ab87150246 0x332006c2f1019e 0x1e447086df0a7e 0xe7c42d80770742)) (q (w 0x184c30f86210c46 0x1acc42e84f909fa 0x3435d86c30d6a 0x225c0918a8105ae) (w 0x1d3c3ab87df0e2a 0x10c14d894313da 0x1a3400c80cf05e2 0x3642882a102d6)))) (q (q (q (w 0x336232814710a1 0x5ac06680a70019 0x192006c16b13e6 0x36006801905e2) (w 0x20dc42a86c709a9 0x66c0c8816b0033 0x182c497400d801a 0xa0445440659252)) (q (w 0x252c42a40a78106 0x33e1448c26819b 0x8aa071c6c91475 0x291c42841038e6e) (w 0x101427c8452828f 0x8260f489b482d7 0x15fa117c6c510b9 0xd740b542a18ebe))) (q (q (w 0x1a9c1ab860882d7 0xfa44d342b58d1a 0xb6e2f688d68587 0x2d0a18ac2051705) (w 0x7b45c6431789e2 0x1a607c806883db 0x1c54091810706c5 0x1a442088850eae)) (q (w 0x215400688490232 0x2f64235890086ab 0x2124080810710a2 0x48c14489ee86cf) (w 0x3442a836706aa 0x6ab 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,25389360826428660365017092),(6,696345),(12,16979329052),(14,382835107867828240),(17,31435797993676145474871301),(18,574473397201542202150809305240),(21,116561655931021),(33,974901),(35,1711438235534270541),(41,89464680070537569198481446),(44,574464631308560197744541761668),(46,8449455562006669197445),(50,9445872504003868008653),(52,959366236969566304),(53,85837312243812533516058644),(55,3317776),(64,432363708048670729),(66,99139628415845147576139784),(67,111225898279995991998603281),(68,432390096663314456),(69,128451320029296518781566984),(73,1053962173867958469),(76,77380144857966264442298513),(77,1711438235534319701),(81,6936791021115155873940),(83,39585707008004),(86,6789122479188200300553),(88,316950433490412307462155419684),(89,117661972979867),(94,1441220606745190425),(100,479138842564766387994735985492095540600841),(102,17181630560),(103,17247764529),(109,14020102025498623320093),(113,1085491220020125897),(118,8117526769666905841817),(122,135256105296016),(129,93391585816761683868418056),(137,70730720768154582065520804),(142,15973728342),(152,70124191552762045392953493),(163,8781695141208057782358),(178,37782732347130697788760102),(181,74357424399485929612968088),(182,9335065929424987127960),(207,139103926198300),(209,74356981650602712045510819),(218,886400735277397600362400358435),(219,1324114368425951271),(220,500954135129225663820854935069766642434080),(221,12685058076),(225,11476992167),(233,13134568226422339739683),(236,140753998897248),(242,732891939054749633958316810245),(245,477434343435485260),(246,1787984580960362514),(255,125356406538405),(256,125355601207443),(258,3383639),(260,107598567396306945705582645),(263,1787951594671849476),(264,68310876637340193592213667),(279,17249050736),(283,65288230010875998232559764),(288,70426865801589313030660244),(304,139100838297696),(306,2656511306543061344260),(311,846776246821257244),(317,16040419490),(321,1807965585501633830916),(327,11806492730052581761041),(336,93998336402091404224413734),(346,1153060609002799319),(347,1387164214124494868),(353,77380144848939819975647377),(364,77380144857965164930744496),(365,316950433158339382337901821984),(366,2596457946922069666590644496646180),(394,124828933210828237672472661),(395,123709756686493),(405,6267544373110663585739529358196754),(408,1711438235534327885),(413,279807093454546115384802836505),(421,10201014313),(423,1026942225304035460),(426,388751861504008284159831384084),(427,140753998930135),(433,123702575104086),(435,123700695474199),(444,8449581680390569140357),(448,119311374540937),(459,192971404951628),(471,119697676243873787523448929),(473,126941195970631135958433804),(479,14020102025498623385677),(488,106390194929469984315351057),(493,504455940260069392),(509,3911101602428839280644),(516,1108009767845404819),(520,10671579164),(528,8560320693827207323812),(541,1153056760510783707),(542,846786653983331405525146026057),(549,8191327264457341788313),(552,316950433490308698279225212957),(574,119310501748832),(587,11806492730052581761049),(606,32040076413534074370097180),(620,128657693253789),(625,9298226487771967160476),(633,123709756711071),(644,21270041497080665636292930020198449222),(699,108203214782565496453390406),(704,117110136389781),(706,8560226109437932511365),(708,4381527900321481439729077982666900),(712,1071984270166769830),(714,8449599694786998206597),(733,8117540287062857687068),(743,11069388543305382641676),(752,576489892113285140),(753,1711438235534499947),(755,1711438235534450789),(763,14020102025497818079248),(772,139104396091610),(793,70125113957525223174865049),(817,487303126885849985665942617435662641807364),(818,999920078253891741),(825,2474746155116704740840080767598614),(871,213857293451268),(872,402911604345648235855564701204001295966236),(873,216056316706820),(874,218255339962372),(875,18692905762820),(876,3244048),(878,224852409729028),(879,3350544),(880,93394242494713510052266004),(881,3481897),(882,3449173),(883,3186704),(884,3547417),(886,3252489),(887,99516675203221),(889,129660319644891343849947155),(890,3211280),(891,128451984121095870547787811),(892,3285008),(896,128452353245149422426816524),(898,25389397733427606867582994),(899,3252501),(900,93696104703964225900666902),(904,3449113),(905,77380587593332083373277384),(906,3514649),(907,14648101934000496779293),(909,3350811),(910,3416349),(912,3514653),(913,3547421),(914,432363708048670736),(915,968358040913584221),(916,15385134061506068627506),(917,15532708014095745040434),(918,2662416),(919,3252519),(922,3449129),(923,2531625),(925,3547433),(926,3219755),(929,3350827),(931,3416365),(933,3481901),(934,3547437),(936,1265542285173751828),(940,3547445),(941,3383607),(945,3547447),(952,3547457),(953,216061149134924),(955,3252549),(958,26575380509),(961,12544222867120810532893),(962,3449161),(963,3481959),(964,3514697),(966,3252585),(967,217710416576588),(969,224307486343244),(970,3481969),(971,3514711),(972,120407396147332),(979,21270183535850635891957489159732084809),(983,1139531116543770772),(985,115154538146259426014183446),(987,16577429658),(989,1067470223769706644),(990,89464347826477860678475781),(994,218256615301124),(999,3514721),(1000,1108014716319056050),(1001,2892085),(1002,3416421),(1003,3449189),(1004,1441222253059842080),(1007,3383655),(1009,8191327264458147430550),(1013,123709756711066),(1015,129758144553130),(1018,51511966255614090670908775577913065522),(1019,3006480),(1024,8892393620598513074321),(1025,4612235510914550005789),(1027,316950433490457340159290130482),(1029,14362566807),(1030,10478313637148706947092),(1031,129208187412678),(1032,10920927395334351822856),(1033,70126147164364328548991108),(1034,13577380161131719172169),(1036,4612172460519364100125),(1037,10920940896786378416136),(1042,3023145),(1045,108203214796077944535818278),(1046,62129320009781),(1052,131952670023720),(1058,13134644792563942072356),(1059,106692057435979169445617686),(1061,66498890031626628634001540),(1062,15436791927),(1068,1135032458007126116),(1071,1153060608532979900),(1073,1474617),(1074,65289853472984818926297241),(1075,8449599696438547857609),(1076,871548476862213607912668135453),(1077,871548477452536439868466921501),(1078,139103926198429),(1080,99517145063570),(1081,3416373),(1083,3449141),(1084,1153060608667295957),(1085,3911115109376611991556),(1086,103367511405016790553763859),(1087,3416405),(1088,42041825413934464455968212567708975256),(1089,139103926198485),(1090,169328549208084),(1091,3481957),(1092,2924853),(1093,37178453918299658727628836),(1094,316944084194618862312706277384),(1095,135255098613907),(1097,3416445),(1098,3121473),(1099,3514709),(1100,3121461),(1101,11363649243757330972713),(1102,1711498158918287452),(1103,15436439719),(1104,1387164214325846066),(1105,1387139475112869929),(1106,871548477895258300936769241117),(1107,117110136406173),(1108,324281164477046788),(1109,32946327961800136819097604),(1111,72846488526425624830746772),(1113,990910679572750483),(1114,2793781),(1115,17281748935912820717339926705188552712),(1116,9076798002144061595846),(1117,9076798002144061595798),(1118,125906229436562),(1119,11806492730051575128089),(1120,1891582215998275616),(1121,10403119255),(1122,99517815996548),(1123,12148170884),(1124,9076870067985375895718),(1125,1108009767442727059),(1126,106390194929471083827077149),(1127,3121521),(1128,9076770979996407218326),(1129,1873567817488793632),(1130,316950433490362762368092143648),(1131,38690238400125902027882528),(1132,1108011416508842147),(1133,140754468642973),(1134,8302007727800892760212),(1135,1788098380413870105),(1136,58280156692496),(1137,7464243680950011142627150703312944),(1138,8449514108801221181593),(1139,119310501748822),(1140,101716973527080),(1141,7859114700806403817619),(1142,69219378967641615043338372),(1143,119310501748820),(1144,77380144799410671918325920),(1145,101716168220724),(1146,72846082639502610793832584),(1147,1391682657158766624),(1148,1139536612155629721),(1149,7859128224799693914259),(1150,8707908163812030062738),(1151,8892362091552025682101),(1153,12544240881519320178708),(1154,1139528917520162844),(1155,574473094970082794893887996036),(1156,990912329042010260),(1157,103365434834968),(1158,103366039650347),(1159,1031417234474549380),(1160,2596457948433448315573356393431088),(1161,38689795646745686332481577),(1163,139104395952316),(1164,2924885),(1165,11400556267445663858724),(1166,70124191579785292424700040),(1167,8560320698775009566884),(1168,871548476862218111511825719321),(1170,8818588603513530818696),(1171,8523368657784919367830),(1172,140754468577477),(1173,42540184482971304553892697756367290520),(1174,38687692501721560006262804),(1175,1062977070912282820),(1176,1466500),(1177,1535756613347213332),(1178,117108257234972),(1179,1535758262815981588),(1181,8560118009301034098824),(1182,77379554481080115515695264),(1183,8117526774615044055188),(1184,135801095823509),(1186,2023510),(1187,8892303531561723437201),(1188,17181688023),(1189,17181712599),(1190,16980386007),(1191,4169419077552741883940),(1192,1062977070777671843),(1193,8707908163813708046537),(1194,1711438235534327859),(1195,9445818460806795616425),(1196,125356405497893),(1197,1607815856854024228),(1198,463926291520200745),(1199,14056905428458348773412),(1200,132506655170758),(1201,106390194929471083759968285),(1202,128107467563177),(1203,13577312604388730871825),(1204,213862125879372),(1205,131403519107230),(1206,1071986469458714794),(1207,8707921674610912297129),(1208,1085496718383685828),(1209,132503030800542),(1210,1062976521021759651),(1211,990912329042010308),(1212,1153060608197435597),(1213,609135718633605776069736595634),(1214,9076883580983483097286),(1215,77380587593335932066791632),(1216,8560320698775009304709),(1217,1053968221517553861),(1218,1040457422299799716),(1219,1085497818029531354),(1220,8449599696438547857613),(1221,97318457319579),(1222,122607426191521),(1223,13577312605487772540969),(1224,121506639339669),(1225,89464311135656095007449124),(1226,1711438235534458979),(1227,940942028977764203123557834788),(1228,117108861247637),(1229,99136086609449551411879961),(1230,4706086072897311371056559204647076),(1231,76473118411316372855619747),(1232,940942028867007175288410570788),(1234,8560320698774203957381),(1236,2535519103596072214991466532151316),(1237,8707903660214080315556),(1238,12544673229832528240660),(1239,1441222257086496800),(1240,102762421346442267177754644),(1241,129208120033446),(1243,13134568225872584286281),(1244,32644797613768523796258852),(1245,106389641527147773028802592),(1246,13134590742770135670820),(1247,1085497268072390820),(1248,2760720),(1249,217894373831218552184621965320),(1250,13208332683068834390054),(1251,316950433158370914134779363376),(1252,1139539913710534820),(1253,224308761567322),(1254,309521886043754414385807376404),(1255,1387137824704372756),(1256,153136132769579012),(1257,169328549208100),(1258,12544339963460102823956),(1260,3800475185030400983044),(1261,8523364146487770816665),(1262,65289853454972069885542553),(1264,9445746392767196111008),(1265,1139532766214004890),(1266,1112510068736827588),(1267,11437512781245834379286),(1269,1764750391690348047077743024848916),(1270,217894373831281602579136675848),(1272,316939248491340398847466848264),(1274,138665304511891020929669693448),(1275,8892375604550803497156),(1276,67707963425188350933532820),(1277,14020102025498287956060),(1278,227807566732857310913233305620),(1279,92369782481033),(1280,1955499002945884831752),(1281,1153060609002799309),(1282,316950433342788808128879845446),(1283,8892235968219517862033),(1284,69218973125754597615673497),(1285,111225898279994892218925097),(1286,39189255943439759636216547539563014862769781735449),(1287,1108009767576944787),(1288,911162558709718157058575507504),(1289,103367511405016791560798230),(1290,126035239624308497970798660),(1291,169328549208105),(1292,12544736280227109961748),(1293,117108861280405),(1294,9076793500193768792262),(1295,77380144830936419401334960),(1296,116554742833239),(1297,9298154428528259072029),(1298,9445818460258449359024),(1299,9445818460257040015536),(1301,17181794535),(1302,1108009767241310371),(1303,140753999110379),(1304,65289410679062857581273236),(1306,316950433490340223476616691732),(1307,9076770979996205891679),(1308,1387164214325846036),(1310,13134568226422339821604),(1311,8449410519962276364451),(1312,16510730335),(1313,89464348038151441211490312),(1314,68916741670855888258506900),(1315,8781695141208057897161),(1316,93394242494713510253731860),(1317,1612349146651205673),(1318,77379554481080115247038621),(1319,71939646596774211337511113),(1323,11068532855527891509265),(1325,732894658104826098746225098777),(1326,108203214751036998446268454),(1328,316950433490434828759296966704),(1329,1108009765093695635),(1330,19608019702233996458672799008914849812),(1332,13134568226422340206633),(1333,139104127590618),(1334,316939249118565734946703589393),(1335,2190757759251544668352068463411268),(1336,33853834064321745101848592),(1337,119307279974472),(1338,2941237),(1339,16107184253),(1340,1153060607593193629),(1341,38687692501722660323229728),(1342,1139539913710731452),(1343,1062976521022054601),(1346,12544182333624451440660),(1347,222108798763110),(1349,89464347826477860678582277),(1350,10330573020586223763473),(1351,89464347826474012052168712),(1352,1153060609002873052),(1353,61147084234342491280370081818067992592),(1354,89466598545432033873960968),(1355,89464347826477860678557704),(1356,125909316288644),(1357,26575380505),(1358,10920940896786848227363),(1360,4722605200040591073305),(1361,693273021061321329719944314897),(1362,982954919705807997295122317321),(1363,1062976521022021796),(1364,905319193217540233),(1366,12581233460404688822340),(1367,1153056760712224990),(1368,107605392691615868580618281),(1370,309521885896220996392001904713),(1371,131402915176610),(1372,13134644787616005505065),(1373,841831266827361102804048576528),(1374,316950433490412281070654734372),(1375,15973703895),(1376,7261736537760703932805946683416646),(1377,89464348038151441681293320),(1378,17180778591),(1379,140753999061167),(1380,1022435876964696212),(1381,9076811512942943707334),(1382,70126147119328882098208916),(1383,486445391383298089),(1384,26374201348),(1385,508963389520150569),(1386,3209886604958231560196),(1387,129203757678755),(1388,693273020434064477219677478917),(1389,74357498236005667501834405),(1390,633901773084911534334780522696),(1391,1085494519159070920),(1392,88520887820434),(1393,15704875175),(1395,74357387496987284068671666),(1396,1445725857519714412),(1397,3023169),(1398,51509978373941334535538124302714028036),(1399,14056968488198980911154),(1400,69218973125745250625986708),(1401,7859258841836089974932),(1402,626466878999102131233380147348),(1403,9335083946022519603333),(1404,990910679572963476),(1405,9076838541686392299686),(1406,10920981438528873594905),(1407,272378244514514779922241994774),(1408,1153060609002873020),(1409,84628386433218297735618580),(1410,84931392655893696445202454),(1411,8707908163812835106949),(1412,11400637341584805478450),(1413,765081099126245985893602328601),(1414,292182262422707962826025648148),(1415,109958210052137),(1416,169331569106985),(1417,111225898279995991730724912),(1418,316941969644381728381832921117),(1419,9445818464107210014865),(1420,71335183677961896250147016),(1421,13134568224771864559652),(1422,959382182840967301),(1423,1139531116745236501),(1424,1022571721747150195846537592854),(1425,990910679707459780),(1426,103367511432038939215175750),(1427,8117540287063797440665),(1428,534854781291756143354450206856),(1429,342288965916794884),(1430,1589841040964452384),(1432,8375812720143709257879),(1433,13134969048988400787554),(1434,59155027327946957275708018381730652258),(1435,139100570427540),(1436,812122821726039217393512292360),(1437,871548477895258300936769216537),(1438,8560176560494236450949),(1439,1376313),(1440,8707908163812835532964),(1442,8560320698774472695972),(1443,125357748953229),(1444,881506399244266231986234236964),(1445,93089354384372175548317700),(1446,9445818463007362646217),(1447,1788098380413829145),(1448,9335106460721517985940),(1449,2596457948433374528594861323845661),(1450,11806492721256488837137),(1451,792320314680017686342433964080),(1452,1711438235534319645),(1453,1711438235534368859),(1454,48663987168981027150823472),(1455,1387155418232823837),(1458,13208332683068834390057),(1459,103669226418631031602331670),(1460,292185285143062841674640441366),(1461,31435871731112846224048153),(1462,8449455562006669197458),(1463,184669026407022596),(1465,11806479210457606783001),(1466,208915598680080),(1467,208915800236139),(1468,126035128867282862048190532),(1469,17181843687),(1470,3394597273062768812051),(1471,11953940565911115702281),(1472,8523427204579470934178),(1474,9076883580983483097254),(1475,1085496718316462281),(1476,107598382910851808959569961),(1477,1139543212379906244),(1479,881506399096678750455733854244),(1482,7969822189595405746312),(1483,25390246441303525124358148),(1484,114859316634268655239495733),(1485,10330613570576129925140),(1486,106389641527147772827476000),(1487,126035128867282859900444708),(1488,125905424130194),(1489,8449581680389965389993),(1490,1153060608600219836),(1491,9335106469518751998149),(1492,7969822190145161576581),(1493,67103352950425198752112787),(1494,140753998979291),(1495,70126146975193350909526149),(1496,1787958191607398404),(1497,8449545644995675234437),(1498,812120101642945084477869203524),(1499,8560320691625230835845),(1500,68916741670855888258367620),(1501,1053963823135424669),(1502,7859263336088862007444),(1503,828761848245551236),(1504,2924887),(1505,74357276816523391701237906),(1506,267426182052135879721362178116),(1507,119697676243873787523407969),(1508,8117526766915845070980),(1509,9076870068535265927331),(1510,12080062489),(1511,14020088508101127929905),(1512,8707894651363880632489),(1513,103366241099929),(1514,1112518865903722660),(1515,13134568225872584187940),(1516,14160674900),(1518,463918595274252313),(1519,107598235323386771469148165),(1520,128657961754837),(1521,534854781291756143354450165896),(1522,534854781291796676850608128145),(1523,38690238368600704636330034),(1524,1042378157802076468892043608100),(1525,14020088508102336061532),(1526,8449581680390569533588),(1527,534854781291724614308432330888),(1528,815249400431583365),(1530,74659729681894429093560452),(1531,257508455088413780173075562532),(1532,89464680079544767983435812),(1533,1153060608667246805),(1534,132506788896870),(1535,71335183677956398759051412),(1536,999920078253867165),(1537,130307899932826),(1538,29319661241960341157855261),(1539,128108473950310),(1540,132507057823962),(1541,1787958191875989522),(1542,1040457421158686884),(1543,14020102025498287939661),(1544,14020102025497818177613),(1545,1153060609002922172),(1546,130307900014770),(1547,120409141166237),(1548,1085496718383685796),(1549,8449455562006669320340),(1550,1139531112986681484),(1551,828761848245592211),(1553,1022418282630906004),(1554,126035239624308495823052820),(1555,17247895648),(1556,1711438235534549100),(1557,140754468577468),(1558,8892326057257448579174),(1559,138554573095021),(1560,83568588398613),(1561,1769961386357833749),(1562,328785315403808777),(1563,4990059617109847447536477695950994),(1564,1333127619021185060),(1565,37782916796572979830325280),(1566,20669964324),(1567,20669964329),(1568,14020102025497079808049),(1569,69218973125745250625945753),(1570,93696104703964225967661075),(1571,89464348029142592689324040),(1572,1878071421747282028),(1573,9076798001594171441305),(1574,27448320033),(1576,324272368384024580),(1577,3837377684774584754212),(1578,1387139475112796180),(1579,534845714089895152849112998036),(1580,574473397201542202150675054745),(1581,117112149655684),(1582,1031441426817654949),(1583,32039854976023652339064850),(1584,139104396026076),(1586,14020102025498623483981),(1587,1026932878649893029),(1588,1441214009675546641),(1591,121504357056540),(1592,8449599696438547783828),(1593,747653619948109896),(1594,12397135317034517200912),(1595,69823915664425224804671636),(1596,107598567396306946577735716),(1597,96718788413088096477347896),(1598,8117540287063193264261),(1599,128657827537100),(1600,103357582999576),(1602,990910679573217413),(1605,1031445275377049801),(1606,140754468872349),(1609,41783321010185),(1610,8707894648615906992292),(1612,9076883579334148505766),(1613,11806425167262078337049),(1615,1441214009675546649),(1616,26306945049),(1617,95668787273893),(1619,128657156366540),(1620,12080062505),(1621,12080971833),(1623,12618036868861838139465),(1625,92366024007753),(1626,1112519965683835050),(1628,13577380161132323209317),(1629,841825826218405933858657837069),(1630,732891938021731965830582026265),(1632,11806492698715963498513),(1633,1387155418232823827),(1634,169328347856937),(1637,61147084234342491280370066422287794200),(1638,6510970429578235045221745908121641),(1639,564565947767651419570452988041),(1640,71335294362929935181709475),(1641,108312969625746),(1642,8449599696438547464345),(1643,72845197051654290124554376),(1644,69218973125754595669475481),(1645,534854780406303417868022333576),(1646,8302007727800892801181),(1647,38689463402659586714632200),(1648,38689463605329816619057160),(1649,13134969048988400803941),(1650,1837537374759559261),(1651,8892375604549394178212),(1652,4722875445156432289817),(1653,12013813892),(1654,66498779238556251968503965),(1657,8523427203479959412882),(1658,69219120717728183072661661),(1659,1031449124338835657),(1661,13134568224770857787428),(1662,9335083947122031624356),(1663,1896077572442497060),(1664,77380144857950869198864553),(1665,11363577186163292930077),(1666,14648101934000496590852),(1667,1387155418232823813),(1668,14648101949943616806930)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2488214,get4 s2488214 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2488214 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8340198bfd049d 0x1c5416f8127040e 0x1b543a787570eb6 0x1b6414d80431a0a) (w 0x9321c8c27f050e 0x81c0e688570b86 0x224c16f8c3d1732 0x1da4019875b10e6)) (q (w 0xe4418f89f10ece 0x10c14d80bb0196 0x2174034884105f6 0xd9c43088490232) (w 0xe461aa800d10aa 0x21c4135814b1219 0xc2c15288a7039a 0x95c03d826c872b))) (q (q (w 0x178c0ea873f0db2 0x210405d8c3d1a0a 0x1d1c4398893072a 0xc7c4f887690022) (w 0xd541c882890be6 0x21541b388611092 0x255c526407b801a 0x118442183e50b8e)) (q (w 0x133c42e8c2706c6 0x115400688551092 0xe94030808a86ab 0x47c05d8b4b10f6) (w 0x178c0ea81e70d26 0x210461e869b110a 0x21cc44983950d42 0xc7c3b4876d0e8e)))) (q (q (q (w 0x1ec1aa82890be6 0x3441d884910c2 0x32e442c863680c3 0x22245eb407b8512) (w 0x215c2fc81e91142 0x16f42e1884310b6 0x261c400408b8b8e 0x2eb407a861f0526)) (q (w 0x9744c1411f8d66 0x23742168cdd1282 0x194a1aac677099e 0x187c2ff86b70a36) (w 0x27ac05b84331306 0xc5c1aa84771086 0xe46267811f0cee 0x281c42d8bd71085))) (q (q (w 0x3d635980f50c42 0x10cc29c83210ab5 0x19dc345894110b6 0x9ac103825301ea) (w 0x1d6c3a5888705be 0x7a4450874f0eaa 0xd8c1c888570bf2 0xd9c35f86bb0636)) (q (w 0x344248855099e 0x29dc14d808b0086 0x3d610380f48637 0x1a442082fb0635) (w 0x3443088490232 0x33b2030c0611076 0x16c2e740698616 0x1d540a5874b02ea))))) (q (q (q (q (w 0x7c461e8a1b0016 0x81c1068059039a 0xc6e5db80691082 0x1104221848709d1) (w 0xc6c16f87610f2e 0x328436f873d0f8e 0x10c0cc81190632 0x133c03488410536)) (q (w 0x634006884910aa 0xc66421835308c2 0x1a34345885110b6 0xa6c0458367023e) (w 0x63447880691082 0x21540068849099e 0xb7c34580f48637 0x16743ad888710b6))) (q (q (w 0x228416e874f0eaa 0xa6c02185f903d2 0x3d418d885681eb 0x21041b388f11086) (w 0x212442a84cf00d2 0x2d2a07ac18d001a 0x13a218dc9d303ce 0x207422186a1090a)) (q (w 0xc6c3a78877040a 0x11845b58353041a 0x17142dc884310b6 0x1b7c3e380430b32) (w 0x254c313860e8723 0x33d4526893d19ee 0x84c5e443a5899e 0x216c3128afb1306)))) (q (q (q (w 0x2eb41d2835b0632 0x63426783670d66 0x2edc42a894b10a2 0xc621d2c00d1092) (w 0x216c1aa83ab88ee 0xe9433b868b062e 0x21442f981990722 0x218407a885d1296)) (q (w 0x212426780691082 0x21540068367031a 0xe7c4f08842874b 0x1a2c51585a7175a) (w 0x20b40f4885b05ba 0x215a1e2c5f30536 0x3d442e83c5074a 0x133c034884110c2))) (q (q (w 0x634006884910aa 0x21442358aca81eb 0x17141c883a586ba 0xc641d243c590aa) (w 0x34424885506ce 0x7c450d43198ae2 0x33dc1a0891f086a 0x15c41e2831919ea)) (q (w 0x1a442083670332 0x344248855099e 0x24c44654319831a 0x247c02c43a58016) (w 0x2edc1d281f10426 0xc6442d85b90a8a 0x16600688490232 0x216c1aa83910755)))))) (q (q (q (q (q (w 0x1a34345831710a2 0xd9c0cc80590cee 0x215426780691082 0x1660c6800d1092) (w 0x1d2c16f81b704d5 0x22843a787550eb6 0x16442b882d03d2 0x33c2f98a9b0e5e)) (q (w 0x10c14d80f5184e 0x464034884105f6 0x133c41d8061031a 0x21541b388611092) (w 0x166030831d001a 0x1864e981d50635 0x1a62fc81e917ad 0x564185826f114d))) (q (q (w 0x182067c00d1092 0x1861438b751132 0x272c43d84af11ad 0x1b5436e83af0d26) (w 0x2ddc0ea81e70176 0x21cc44989d3110a 0x1b040cd8b730ed2 0x33c420806180c2)) (q (w 0x236a02cc05910c2 0x33e00688490d8e 0xa243b487470729 0x1ab442e85df193e) (w 0x31bc53c83110d8a 0x3442481590d2a 0x2bda07ac0cf10aa 0x305c15589311436)))) (q (q (q (w 0x212418786ad14d6 0x564006869518de 0x217436288da84df 0x212443b876b193e) (w 0x33e0678855001a 0x215a185c1e91879 0x2104067830b04de 0x16602c883b01ea)) (q (w 0x33e3c78693075d 0x15243038ca70d01 0x47a07ac2a712a2 0x19bc2bf426f8b86) (w 0x1ed43b1878705be 0xb7a18bc6870f72 0x1104338866d0542 0x92c150c207062e))) (q (q (w 0x190c03b8531011e 0x25cc34386130c46 0xd4c27884f30d6e 0x15ac428898308c2) (w 0x9bc33a868d17aa 0x2f841b38adf10b6 0x210c0fb85c31832 0x309c006884911fe)) (q (w 0x210a137c85d10aa 0xc5e22a84691746 0xd4c09383711641 0x247c4288843020e) (w 0x216c30986750d1a 0x2124512865b0d6a 0x260a18cc3c7001a 0xc242b783490f32))))) (q (q (q (q (w 0x3d435c827b0c82 0x2daa07ac2a51832 0x92c10380a706e2 0x2c0c09380c50066) (w 0x1a2c428885b020e 0x139418c80f50d1a 0x9fc18b88190a1a 0x1dc437487cf063e)) (q (w 0x1a8440b88231042 0x170c13786c10966 0x644006884910ba 0x11dc5d140f583ee) (w 0x1b4c38482708633 0x2e40ae86f515a2 0x27c40918a6d006e 0x1da43a387670eb6))) (q (q (w 0x64418f876b0e22 0x2144346897a82bb 0xc64421815d08c2 0x12cc42a8367054a) (w 0x224c3508c290936 0x1afc144831f0ed2 0x644006884901ea 0x31410686d481eb)) (q (w 0x23ac080812305be 0x224c388879912aa 0x1d9c3b4876b0eb6 0x39c18b878f18f6) (w 0x19f43438483013a 0x216c1a489830016 0x12cc2b789510ad2 0x170c60c89bf0d82)))) (q (q (q (w 0x17ac2fe885d04de 0x7dc07a85df0be6 0x212441b819110c2 0x54400540f5801a) (w 0x1edc4b981f903e2 0x81c08f824f049a 0xd9c50082df0066 0x6440068855184e)) (q (w 0x1d3c3ad829b0086 0x21742e180c7110a 0x47c35f89ae823f 0x221443b876b00c2) (w 0x210418982fb018e 0x644430811901ea 0x13a207ac059106e 0xff43398a650d26))) (q (q (w 0x1b643e186d50172 0x2b14221411f8df2 0x49c38682051642 0xb4c106811f007a) (w 0xd8c230835316d6 0x21541b38c270322 0x47e0118687001a 0x216c42185990a72)) (q (w 0x54642e85bd0b8e 0x47e29c859d023d 0x13d40718aaf17c1 0x8fc5df40e38d1a) (w 0x10ac50f804d048a 0x24ac47a8385097e 0xf9423b80e306be 0x4642b8811f1086))))))) (q (q (q (q (q (q (w 0x215442e800d1092 0x13641b8151184e 0x134071cb7b10b5 0x58a026c85d184e) (w 0x75c13186d50172 0x15542ab8843065a 0x49a08fc5990b8e 0x5460eb836d13a2)) (q (w 0x2f5c01188190aaa 0x235c14384690b3a 0x1f5c41186e90322 0x12cc36086a1103a) (w 0xe7a0aec5390bf2 0x13e430f850f18ea 0x217435a86b309ca 0x175c308423f8d1a))) (q (q (w 0xf1c1ec86570742 0x91627286af0a1e 0x230c2a881c90611 0x91408e844d0c3e) (w 0x1a342368681047e 0x2174424885117b2 0x29a08ec843054a 0x117c5818127018a)) (q (w 0x47c0ae811d020e 0x3408c85710a72 0x1c8c374827f10ba 0x20843e7881d0fae) (w 0xa1c373879b0db2 0x1a84411819111ae 0x20dc2fc84b30d82 0x218407a8857009a)))) (q (q (q (w 0x9140a340a780b2 0x2cec234845f1086 0x16f435986b909ca 0x29c42d868b0c42) (w 0xa1c3e786e70f36 0x1a8446b882104fe 0x217402686c10966 0x17e402c88370322)) (q (w 0x13643080f510ae 0x9c413681d704ad 0x1e4c3a186df00be 0x129c3a388930bce) (w 0xc7c46b87690976 0x17e40c886bf0512 0x11840318264814f 0x9fc1b1811d84e2))) (q (q (w 0xb7c0198207049e 0x1d2c1b381210246 0x1d5442a875b0e2a 0x184045874f0eae) (w 0x31c14d830b03d2 0x13442082fb0086 0x215c2fc80a710ba 0x20dc430819101ea)) (q (w 0x13602c800d0232 0x17cc64f889517d5 0x29e1e0860e8117 0x27ac29584771085) (w 0x1adc14d80c70c86 0x2144278830d1082 0x21e4266894d0c12 0x212442a826106ce))))) (q (q (q (q (w 0x21743628191001a 0x47e18686a881eb 0x2abc32a84fd12e5 0x131444186090c3e) (w 0x51e362868d056a 0x1b141868c1310bd 0x34424815d90ba 0x48c16b8a5c8393)) (q (w 0x314c3ef871506ca 0x11a43a7875713da 0x210c18581e90a72 0x16f42e3885710b6) (w 0x10c0c885990b86 0x2d0211fc0c70536 0x215c0e688430c0a 0x21cc18582b913d6))) (q (q (w 0x21440838b030e1e 0xa6c063823f028e 0x217407a81c91082 0x20dc0c8800d1092) (w 0x17144f5884281eb 0x48c2308842828f 0x1d5c42d87150b7e 0x51c42b830b105a)) (q (w 0x7c412441478536 0x260413e82770016 0x1adc33a868b0c56 0x13c43f58155175a) (w 0x1b1c43c8a6b0c06 0x1d2c08e81228393 0x1d5c3aa89f50e2a 0x72442b830b03d2)))) (q (q (q (w 0xa6c0638851028e 0xc3442082fb02da 0x21e426685df0d56 0x212408c86c706ce) (w 0xa243168191001a 0x11a41e781b8823b 0x166436185c51086 0xb5c2bd41478d1a)) (q (w 0x404468835102db 0x22a20dcc6870b32 0x48c283816300c6 0x10c20e4c1910242) (w 0x72411fc0b71666 0x11b442d85390372 0x18f44b388430b7e 0x51c42b85ef102a))) (q (q (w 0x3442483ff0d1a 0x1f7c36182890322 0x1da43ea871d0ece 0x1db43ca876b0e22) (w 0x166464f876f0f9e 0xa941208b36828f 0x214458180b7061a 0x327c3b58711028e)) (q (w 0x11a40648128828f 0x5ac1cf40c98d86 0x231c34087d10a8a 0x2dc4fc83470692) (w 0x26ec24d84a10192 0x64408c884308d2 0x1dbc3e7876b0e22 0xffc21b8855193e)))))) (q (q (q (q (q (w 0x5ae346800d1092 0x6e6645834119f9 0x3442481f702d6 0x166c29c816c82d7) (w 0x249c1a8885b0d0e 0x1d9c3ef810111a2 0x2054421846d07fe 0x327c3b687950d86)) (q (w 0x7220b6c00d1092 0xa242cd863d12ce 0x1dac38887690e3a 0x1e5436188150bde) (w 0x22020e4cc9f0eda 0x11b434683ff06b2 0x8fc0b681c88483 0x90442d859b0a72))) (q (q (w 0x17bc40a884308da 0xffc346816b10ae 0x1b0c00688490232 0x1db43ca87690faa) (w 0x47442a8147193e 0xcec1298300828f 0x7340fb88570bde 0x2dc18682a50592)) (q (w 0xa240a388511606 0x215464f876b0e22 0x12840644147823a 0x1f3c0c884691376) (w 0x1dac3888b030ede 0x6e442140c9993e 0x73442b88510192 0x31c5508ce91606)))) (q (q (q (w 0x1dac38881471082 0x47442a86c3193e 0x212441b80f50512 0x20ec0268059001a) (w 0x1664c189f6809b 0x185a064c6070cb9 0x78c11940f58fee 0x51e1408838823b)) (q (w 0x265a0b5cbef0275 0x16ac55c416d8bf2 0x14e14280528373 0x4d20e4c9191205) (w 0x24086820301be 0xe7430640df800a 0x1a2c64c42038732 0x15341ac8bc2847f))) (q (q (w 0x97418042418012 0x976026882e848b 0x15da130c197063d 0x12bc3c742658c2a) (w 0x2fda136cb770d42 0x76c14d82e50416 0x9de3bb879e84df 0x5aa15ac5f30d41)) (q (w 0x14fc07a40298052 0xc5e2d28cbc85a7 0x2c0a18cc44706b5 0x76c116431b818e) (w 0x222c33780b0863b 0xeb42ae40b185ba 0x243a16ec5fb04e2 0xcb666c85c51302))))) (q (q (q (q (w 0x4ae09580a515c1 0x36c4708bcf1981 0x162219dc5e316b2 0xb7a1aac2a901ce) (w 0x1401443638216 0x15b2014cbb90862 0xd961a481fb1846 0xd9e25986bd0569)) (q (w 0xdb6203810f089d 0xdc60e781dd10f5 0xe1620284f90891 0x2ddc023809b0f1d) (w 0xe562a289aa8723 0xe863ea88931341 0xeae2f685a70aa9 0x5b20f6c1ed169d))) (q (q (w 0x5b644987d503be 0x1a6a040c0810465 0x1b521d6c69d19ca 0x2445f143c58666) (w 0x7244de43d580e2 0xf7614287bc8393 0x1a621f5c5f31415 0x23ea1fbc693093e)) (q (w 0x17044a9440f8552 0x105636286a68827 0x106e2fc828111ad 0x10e623480411385) (w 0x110e1a0847b18b1 0x111e1ff846f085d 0x326a227c049175d 0xa341304453851a)))) (q (q (q (w 0x119e23d8a0888cb 0x11c63618b2d1375 0x4fa23fca491109 0x28f2213c4270856) (w 0x121645081e90bde 0x290a243c8950569 0x3544fe44898082 0x2ab420b448b8536)) (q (w 0x134e2b885c88977 0xd7226ac5b510b5 0x15c41af435d8ae2 0x13ae2a2885a86bf) (w 0x216a276c54b10b5 0x188442d44f38b0e 0x14462c6885a8a0f 0x216a28dc59310b5))) (q (q (w 0x164442d453d8b1e 0x15162cb885a8a87 0x86a10ec5710439 0x15c444f421b8ae2) (w 0x15462db885a8a97 0x216a2bbc5bf10b5 0x1a2c42d45798d1e 0x16262c5885a8b0f)) (q (w 0x216a2a6c54d10b5 0x189442d458b8c3a 0x163e314885a8b1b 0x216a1acc35910b5) (w 0x160c42d42138426 0x85610a885a8b07 0x216a10bc21710b5 0x261442d4591924e)))))))) (q (q (q (q (q (q (q (w 0x165e4ba885a8b27 0x216a2d8ca2710b5 0x1fbc42d45b3901e 0x16de553885a8b6b) (w 0x216a2dcca7f10b5 0x2e2c42d45bd92c2 0x17265c2885a8b7f 0x216a2e9cb8710b5)) (q (w 0x24bc42d45d79702 0x181e523885a8bb7 0x216a30ccc3710b5 0x26cc42d461d93b6) (w 0x18965a6885a8c43 0x216a314ca2b10b5 0x15c4426462b9192 0x198656d885a8c6b))) (q (q (w 0x216a334c71310b5 0x31dc42d466d981a 0x1a0e5e5885a8ce7 0x216a2b8c57119a1) (w 0x25f442d468b949e 0x196032885a8d1f 0x216a11fc23f10b5 0x90442d469999e6)) (q (w 0xe561ca885a8483 0x1aaa36dc9d50d3d 0x9d410c46e7861a 0xffc2bc86808dd7) (w 0xaac12c82108de3 0x311c0418c508423 0x20e10582e51326 0x1a145098bc1136d)))) (q (q (q (w 0x3cc223425986a6 0x1bf601680fc8df7 0x30e237fc21500ed 0x1c0e0ed8c3f0e6e) (w 0x20a18ec2850639 0x11ec19647098666 0x16462368590865b 0x1ac2386cbfd0a85)) (q (w 0x3bc02e470f8a0e 0x1c4e1ac836c80bb 0x19ca38cc1df1379 0x1082073c69901ce) (w 0x30e238fc403117a 0x13ac34047378e76 0x2b3421084328e7f 0x13ac11f44218682))) (q (q (w 0x3544d4474389aa 0xffc07084308e8b 0x7c40fc835f0016 0x119e1a08cd908ce) (w 0x1d4e1dd83b7071d 0x19ca13ac2751945 0x17144d2475f88f6 0xcd413b83d68ec3)) (q (w 0x170448f42778746 0x21fc25c86da87af 0x3cc16346db9126 0x18ce2e386328ec7) (w 0x1ea433388870755 0x16941948c528757 0x314a3b2c53903c6 0x14e43b2859f0e12))))) (q (q (q (q (w 0x2c443aa86e303c6 0xefc2f18c5e8e13 0x224c6618c3d0136 0x78c058409b90e6) (w 0x23b2058c5ed0b52 0x18923b2c34108f6 0x76c66f477987c2 0x12cc0638a348ef7)) (q (w 0xa6614c86808eff 0x292a058c6bf0161 0x146a3c3cb1114ea 0x16e23c5c57906b2) (w 0x180c4a945b98c16 0x11de23b88548f23 0x2152363c6c710a9 0x133442a46cb8d96))) (q (q (w 0x11e623c8854899b 0x2152290c52110a9 0x6ac42a45158a2a 0x6a60d488548357) (w 0x2152267c4cf10a9 0xf7c42a46c98d92 0x1346268885487bf 0x2152265c4cb10a9)) (q (w 0x13d442a43e387c6 0x13c6278885489eb 0x215227bc4f710a9 0x146442a45178a2e) (w 0xf961f288548a33 0x21521f3c3e710a9 0x147c42a451d8a3a 0x149e29388548a3f)))) (q (q (q (w 0x2152292c52510a9 0x11ac42a447388e6 0x148e291885488d7 0x215225fc4bf10a9) (w 0x130442a45298a52 0x130e26188548983 0x2152277c4ef10a9 0x6b442a41a5834a)) (q (w 0x14d629a8854835b 0x2152295c52b10a9 0x14c442a452f8a5e 0x14b629688548a63) (w 0x13fa299c53310a9 0x14041f844ff8a02 0xfb628083ec87e3 0x1202366c5010d99))) (q (q (w 0x140426f44818a02 0x138628084e089bf 0x19920d8c5010361 0x11d43894501898e) (w 0x1c4e36188148ccb 0xc6a104c5ef0411 0x1a1421e42e785ce 0x10f61718b5e8637)) (q (w 0x114a233c47b08cd 0xe6402c445385ea 0x122e171848a80b3 0x1222232c2ef08c9) (w 0x169c66644898b4a 0x10e617984388f37 0xcea04dc6bf0135 0x1334355433b8d7e)))))) (q (q (q (q (q (w 0xe2c1da839e8f3f 0x13d455747a1871a 0x25c29547a58d1a 0x13ac4a947ab8a5e) (w 0x11dc07347b58aa2 0xf8c265852a8f6f 0x73417082c68f7b 0x1f0e0fb8c1e8f7f)) (q (w 0x3152249c4930d01 0xbcc14281db1616 0x1400481fc85e7 0x1fa661888488f8f) (w 0x1fae1fa84590831 0x5aa3f6c6c31421 0x1e3a3f7c4471166 0x2d423f8c3350eee))) (q (q (w 0x1c3a3f9c3410f22 0x31c179470f8b0e 0x100425f886685e7 0x44e60c81128fef) (w 0x1f1c400c1bf19a5 0x30644b885ff0bba 0x2c23e3c4eb0b16 0x26542ad40b185de)) (q (w 0x1d5443b8887103a 0x25cc32d4809987a 0x1a64448068901f 0xa0a40ac07307d9) (w 0x122418b881b03ba 0xe32141c20b0082 0x23944ce448987ca 0x206e27581f7180e)))) (q (q (q (w 0x1a9a413c4f50891 0xedc299482989a2 0x32d456343b78a5e 0x171c4ab483184e6) (w 0x1304268839e9067 0x20e6278870e906b 0x303a41ec605023d 0x9dc31e483f9396)) (q (w 0x9de3ca88870aba 0xed61c683b50715 0x1a9a31ecb550db1 0x62409b484d899a) (w 0x214e6618d08909f 0xae23e1c2f70f85 0x87200fc021003e 0x124227824d0522))) (q (q (w 0x860fb82f7000e 0x113e2e383e5071d 0x18be1e3862f1669 0x1a8242ac1f71831) (w 0x171448f48598bf2 0x21be02189e690b7 0x283a43ac46f06f1 0x1af450848798552)) (q (w 0x22260f4894e9103 0x472445c28b1585 0x4fa448c03f0516 0x10fa44ac05508f6) (w 0x15a216ac67105aa 0x7e43b0443f89d6 0x19c623d886683f3 0x22ca3b0c47d1461))))) (q (q (q (q (w 0x14d244fc479099a 0x229e23b88a187ca 0x1e2a454c6d50ef9 0x2a3c5c54d0426) (w 0x1b621a1c4030686 0xfbc29548ad850e 0x14d21f7c4790ce2 0x214c1c848b187ce)) (q (w 0x69403b48539126 0x171421048c3835a 0xffc34688268843 0x2664424482788d6) (w 0x232e25986a09193 0x234602a847d0279 0x122602a847d0911 0x14c246ec35b0a89))) (q (q (w 0x4fa475c4f10982 0x171c24448ed805e 0x6160c284988913 0xd7a478c0051771) (w 0x94247ac38f08da 0x133456e48fb8b8a 0x226644c8bea91ff 0x2e72480c4c512ed)) (q (w 0x1b0c232490d832e 0x243e105886e88cb 0x10d420188010601 0x13b43404801885e) (w 0x246636480e2922b 0x216a491c6c90199 0x15dc3c549278a92 0xd0e1a184348f17)))) (q (q (q (w 0xa7414f801f1155 0xa761588b8f1692 0x2c8a14fc6c90b61 0x15d44c748ab88d6) (w 0x1c5c2f1878e8aeb 0x3112495c0db16b2 0x1a4c3c742a38546 0x10dc1b1492f8d22)) (q (w 0x1ae249cc20706b6 0x1abc29a493d8a0e 0x16d24a1c52d1283 0xaac34045b58386) (w 0x1b1c4bc494b8a92 0x1eec63382c8929b 0x163435c494f8866 0xbdc02a88fa92a7))) (q (q (w 0x3cc17b889491f7 0x25560798434912b 0x1e923fbc4770fed 0x11ac21749578d92) (w 0x61c27f496187fe 0x12cc4904187892a 0x9161558244892b 0x10cc21a83ff0901)) (q (w 0x259e234882e9243 0xfb2493c1f1124d 0x230c29a40998132 0x25de0ce86f492eb) (w 0x198a4bcc30d0f3d 0xcbe29c8329065e 0x198e3c981b30db9 0x1aca4bdc457082d))))))) (q (q (q (q (q (q (w 0x65c46b497d8c46 0xe2c04b88ec930b 0x2612476c38d120e 0xa040b249078966) (w 0x105c1d587a682cb 0xeae22c83f50652 0x8143ef8ac1195d 0x14aa342c68506a6)) (q (w 0x13d436388b906f6 0xdee2668b230d1a 0x14ca198c4af0661 0x1b2429547a79186) (w 0x310418f48b987ca 0xfac46786a0930b 0x24ec10e48cf8be6 0xb9c06387509277))) (q (q (w 0x1d543a585ce85cf 0x4008800f0572 0x1a4c41f8b568003 0x3134007cb77075a) (w 0x21dc40e86c1063e 0x1cf400087c50562 0x2d540ed86f50db2 0x614082ef0d82)) (q (w 0x1112007c6c1001d 0x17da008c2d703d6 0x1ec43b8889316aa 0xb5c50943ad8f72) (w 0xd4411283ad0bef 0x214422b86bb0d12 0x1664283854306b2 0x82c2d58843040e)))) (q (q (q (w 0x309c42e86c510c2 0x161c35988570b52 0x215c2d4885d0a0e 0x123449e43ad8416) (w 0x23bc49f8ac90126 0x17241d688491192 0x8fc2a6867b0b0e 0x16a442e85070a86)) (q (w 0x16ac42182070b32 0x27c21d6c20b10ae 0x1aec613845f0336 0x20bc08386b3105e) (w 0x150c1ac8851075a 0x16ac42e88430a0e 0x166410388570b52 0x161c1138223044a))) (q (q (w 0x1eec5dd43ad8416 0x64c05b8837127e 0x2aa2093c127024a 0x274a3a8c53309ee) (w 0x23f241fc5f31132 0xf041cf48998812 0x24f65f68c710802 0x30f43a782050bed)) (q (w 0xb5c3d949878086 0xb5e22b84ab0d42 0x63441b805b1839 0x1d3418f826104e2) (w 0x1ee42fb47b38ee2 0x88c11082250f66 0x31cc344851b06a2 0x22642ef86c30aa6))))) (q (q (q (q (w 0x14f42c685b9073e 0x1b342cc858709d6 0x1d0c42e85ad1086 0x17de103820b075a) (w 0x31cc07388491442 0x21742d688430aa6 0x82c10383ad0e86 0x212458f892c81cf)) (q (w 0x219a4c7cc05032e 0x28844c349958802 0x20dc43689951092 0x39c420829b131e) (w 0xd441118221044a 0x1b0c2a98c730a36 0x210c36685b9073e 0x16343a1885d0b5a))) (q (q (w 0x81c1d684eb0a7a 0x39e10585990b0e 0x8842fb89871081 0x1664275851b06a2) (w 0x154c2d68c730b0e 0x82c1d6874310ba 0x17de0738455040e 0x1abc2fb85011091)) (q (w 0x14f42c685b9073e 0x13ac42e85ad1086 0x1d0c36685990b0e 0x14061d682070416) (w 0x10044178107024d 0x17dc388884911de 0x140441b82610ed6 0x39c22a837d0bb6)))) (q (q (q (w 0x89436685b9073e 0x163428d82270446 0x16642c384eb0a7a 0x16b4421855318e6) (w 0xeb43a1885d0d86 0x3f2073c2070416 0x19c415d802d0152 0xd04441885f0f5e)) (q (w 0x232c43040fd8802 0xc7c3b4889301fa 0x24fa07ec837032e 0x70407e84c71436) (w 0x27c207ec4010d02 0x49e0cd810708be 0x20bc0768907106d 0x29ac1e08861024e))) (q (q (w 0x13ac2c380fd073e 0x247c3da85df0682 0x7ec46340ed89d6 0x20dc340848b1082) (w 0x3f624d84c9091e 0x9c400d8017083d 0xc7c5b787690e8e 0x140c282810907a6)) (q (w 0x20145928a130c72 0x177c3d987ad0f72 0x1941cf80fd0d4e 0xfd434486130442) (w 0x39c0768a211092 0x89c29e858d1086 0x16b463982250446 0x13ac28d83510aa6)))))) (q (q (q (q (q (w 0x217436185870b32 0x81c10583ad0e86 0xd442f982d6802f 0x1b0c07688490d12) (w 0x88c113851b1086 0x21742d68c73044a 0x163407385530e86 0x161c10384eb0a7a)) (q (w 0x3f61058599075a 0x2c9431c8503082d 0x1ecc3d687b9100a 0x16dc2b585df0642) (w 0x21840328017073e 0x212451083f501fa 0x89436180e701da 0xd4411382230442))) (q (q (w 0x14f42c686130a36 0x210c2cc858709d6 0x21742d68c730d12 0xeb42a9820b0e86) (w 0x11f42974017840e 0x2124006882f1186 0xe7c3fb84f10982 0x1ad2073c6c700ca)) (q (w 0x1d441c740ed89e2 0x11f4461833d07be 0x3f4076839e81fb 0x4207ec00d105e) (w 0x1ec440e83bf0bc6 0xa6c158809b10ee 0xfd43448221044a 0x210430788988023)))) (q (q (q (w 0xd441cc84830022 0x29dc2a98c730a36 0x210c00b80e710c2 0x163c3a1885d0b5a) (w 0xeb4275853d0b1a 0x16641058587040e 0x14b41e085da8023 0x441cf833d07be)) (q (w 0x230c23e80fd0d5e 0x210c00b800d105e 0x163c3a1885d0b5a 0x81c275853d0b1a) (w 0xeb410585990b0e 0x31c44ff89428023 0xe7c1dc83c1071e 0x11dc3fb87b50682))) (q (q (w 0x210c00b80111092 0x14f42c6885d0b5a 0x161c1d684eb0e86 0x16641058207043e) (w 0x5e2f98abc8023 0x11b42c88c2d1661 0x19a204dc54d0cf6 0x39e2df8a91174e)) (q (w 0x3f61bb8b7f06e5 0xe3a110c3e50f4d 0x2c52111c3e900a2 0x15444d242258d86) (w 0x13d4387422783f6 0x13d435b42d78d92 0x2d121d6c6c906e7 0x170c58c43bf83ee))))) (q (q (q (q (w 0x107e2788c0087a7 0x2c4a280c5ef1415 0xa9c60d4503850a 0x16461518aec8a0b) (w 0x1d922dfc8931255 0x19722fbc67b163a 0x164232ec3e50b82 0xa6c158888503c2)) (q (w 0x4f4052813e8b23 0x16440e882b0814b 0x2a2c36a413d8536 0x321400541d18efa) (w 0x164623783ff1166 0x19a60fb82a5058d 0x21ba357c4730a5d 0x2a3a3a1c74f0eb6))) (q (q (w 0xd0c21747518076 0xb6e14682da8687 0x1062197c333065d 0xd3a199c3f90182) (w 0x3062017c42b005e 0x24ec127434f8b86 0xe341af85b087f3 0x8ca2d8c08f012a)) (q (w 0x21dc371876b0002 0x76c14082b10eaa 0x3e626800e8ecb 0x1e9e17482810fb2) (w 0x1ece5e38c11125d 0x64e0ed81930871 0x1d644438cfb056d 0x7a42fc87ad0f52)))) (q (q (q (w 0xca42fc8bc48873 0x30fc10587428f53 0x82c0b24743820e 0x224c0f687b282cb) (w 0x1da405d86c110e6 0x1b040cd8b73125a 0x1ece3ea829c83db 0x48a064c3e30191)) (q (w 0x212091c1050172 0x17e41d040858642 0x205432b43a183be 0x10443987b28f73) (w 0xa34229888d0ed2 0x16a40cd86c3001a 0x7c19c445383c6 0x1e2459c83750746))) (q (q (w 0x7e399873910e6 0x2ec1fe8b050249 0x2a5c0f08c0b15aa 0x1b643bb801f15fa) (w 0x104230800d0332 0x121200fc28d0086 0x2a1a0ccc8730faa 0x17e44fd41e180de)) (q (w 0xce644987d51572 0x3be0778049027d 0xff63c586650015 0x2362242c6c71099) (w 0x1cb419a47b3854e 0x79416e855d14ae 0x77c2d485ef0e26 0x1da43ea8747001a))))))))) (q (q (q (q (q (q (q (q (w 0x1db43ca876b0e6a 0xa1417a86c304c2 0x1cb6575888085eb 0x16fa40ac1970bc1) (w 0xf3c46745bf90e6 0x178c63280ce90bf 0x1da4439889311be 0x21b614682ef16e6)) (q (w 0x9c435083b10979 0x1a4c348874b103a 0xac400b875510ee 0x133c41b43b18be6) (w 0x22062bc83fc897b 0x2bca44cc1f11239 0xd0419680e10806 0xd161a2861c865b))) (q (q (w 0x4f200ac015188d 0x205c411875b0eb2 0x1dac40e833a827b 0x237e3be831e91b3) (w 0x17c62f884af17d5 0xc7639a8c350639 0x20543b5888d017e 0x136c41b8261032e)) (q (w 0x12cc2dd491d83b6 0x202c18245bb8936 0x13c0528be49257 0x24ee0d48836809f) (w 0x28e21eac0a507a9 0xe143d0493f81aa 0x171c2e9857906b2 0xa7a3d0c47500aa)))) (q (q (q (w 0x22f4163429f87ca 0x261e2558bea9287 0xe0609c83810269 0x263e1ff846d17d9) (w 0x1a341bc87b30015 0x3174221499787fe 0x20da4cec0f317da 0x23dc45140f981f2)) (q (w 0x210c444885691ef 0x2ba2444c8411092 0x268647b831f0cd6 0x1052429c87310a5) (w 0x10524d1c6010a2e 0x3442449a58c02 0x12144d4c82f134f 0xc3417c83d50c02))) (q (q (w 0x26344b989570d52 0x13dc41880770122 0x187c30089a30cb2 0x2464d285150d96) (w 0x1ada17cc00d105d 0x246365861f0122 0x210a1eac8350a61 0xfe441d885117ba)) (q (w 0x212423b830d05f6 0x245c417863f001a 0x230c04a808f0d4e 0x1adc311870f0a46) (w 0x2441ea89230d96 0x2441ea42fb8d96 0x12641cf43d58d96 0xf54291817f1406))))) (q (q (q (q (w 0x19dc31182fb00ee 0x24436586b50d6e 0x1adc32186a685f7 0x16741948a6e87ab) (w 0x147c1ea48318a72 0x105217dc6cb05f6 0x13c430482fb0a2a 0xf5429542fb85f6)) (q (w 0x1b2c30484f10982 0x130420a42fb85f6 0x2441cf42fb85f6 0x1344501409185f6) (w 0x155a048c6cb0122 0xf4a17dc53b0bd2 0xf4e300839b0a8e 0x60409589610229))) (q (q (w 0x210c1a988308257 0x122a0c0c85710a2 0x19dc60088370972 0x21441fa84590d0a) (w 0x20e4066859d0a72 0xf56048886109e2 0x1d5420e88871635 0x17e40f4893f0872)) (q (w 0x126c261883701aa 0xca4048886107aa 0xa6c15b43d59086 0x13bc35742b78e9e) (w 0x20e42ce8bb4882b 0x11642788531078e 0x6a4261841510a2 0xadc3f480d5106e)))) (q (q (q (w 0xca420683d50f02 0x12fc48441a99086 0x20bc5ee825c856f 0x21241ae882710a2) (w 0x1b2441c88430352 0x3c41a689e487ab 0xf5423c82b70d6a 0x1b240d48849097e)) (q (w 0x6a627883990aa6 0x12fc41d87091091 0x11f4110852b1066 0x1b2441c84f10232) (w 0x11dc45c43d587ca 0x20bc0068849097e 0x6a627881a907aa 0xd7c1c3832118a5))) (q (q (w 0xf560f185390b3e 0x15c1ea858712f9 0x21240d7807718fa 0xf5610f882f001a) (w 0xe1c4e783211235 0x20dc29c835f018e 0x6ac047829f0b32 0x60c1ea80950b62)) (q (w 0x11dc453852b09ea 0x21240f186c907ca 0x2042047c82f001a 0x10458887550dc6) (w 0x9740478843105e 0x41c4878628811f 0x273c428874f0eb6 0x20dc1cf80c712ae)))))) (q (q (q (q (q (w 0x212404784cf0996 0x20bc12e800d03c6 0x20a047c1a90d92 0x2d94105895d002a) (w 0x1b8c51785870b3e 0x2c443a787550fbe 0x1a4185401583c6 0x161c1af84891086)) (q (w 0x46442880151076 0x24443086c9011e 0x274a00ac6c9145e 0x24443081e900d2) (w 0x132c4f240699232 0x184c19088490d66 0x20ec3c3895d0e12 0x1a4421847d0912))) (q (q (w 0x464364891906be 0x6a400a839f011e 0x230c31183ac802b 0x13d41cf83e30a66) (w 0x23c00a895708e6 0x218c00ac6c90352 0x1f41384069855e 0x1a441d4874b11c2)) (q (w 0x20243aa8a7b0d26 0x274c1448be7002e 0x217453b8c2f03d2 0x154c157806910c6) (w 0x6d200bc29b0d2a 0x132c4c440838a82 0x209c1ae8952812b 0x21320d4c68d09ea)))) (q (q (q (w 0x131c41b41ab94d6 0x9762648836836b 0xea642185ab10ad 0xbb44208763105d) (w 0x1772176c2e105ca 0x1ee465143ad8386 0x16b442e427584ea 0x117c59d43d59086)) (q (w 0x26e04d86f087c7 0x286c05482bf0df9 0x175429e40a98382 0x215c2c987b5037a) (w 0x1b241cf885d0b52 0x14b429984bf0996 0x318215fc4770b32 0x7cc48f4415898a))) (q (q (w 0x136441b44398a92 0x134647a83888993 0xe3a26cca3f0015 0x22f426c44ef87ce) (w 0x1b9450c44d9918e 0x12e4350881d0f66 0x21242ef8321016e 0x10e44a8856b058e)) (q (w 0x12e45ae453b83e6 0x100c05788490702 0x17cc34082e90cc2 0x1bbc00582c70cca) (w 0x161c2cc821f0a76 0x215c2758227118e 0x21741468a770b52 0x6345318136815f))))) (q (q (q (q (w 0xcc48388d708fa 0xa340e6822b0be6 0x73c13843818972 0x34c0ad874d0daa) (w 0x235c20e88230efa 0x15ac2ef83210d42 0x1cd43728381087e 0x166425c83f511b2)) (q (w 0x4414684eb0b0e 0x23bc339415b813a 0x175c428815b1092 0x231c10f86ef0016) (w 0x16a442b84eb044e 0x2bc1708a7710ba 0x30406988a882b7 0x1ecc37283f3083a))) (q (q (w 0xc8425c88d711b2 0x25442b588490bbe 0x56c0d981f30872 0x29dc14680af05c2) (w 0x21742d4885709d6 0x241a057c5870b32 0xba435d8c270502 0x177c60484930e1e)) (q (w 0x18b42c3859912a2 0x24620adc2a70a9a 0xccc1e24381920e 0xa7c510863d17d2) (w 0x1b941c0827f0452 0x1a84411881d0ee2 0x153430388510366 0xba425c840d0b32)))) (q (q (q (w 0x285446942298a0e 0x12e42068a21032e 0x215c2fc82288703 0x14d20adc0af02b6) (w 0x11f4461862509c6 0x1aec360883907ca 0x85c0ac869502b6 0x1664057854d047e)) (q (w 0x65c20d415b881a 0x336a114c6c10966 0x230c11084f71552 0xbb442b82290d92) (w 0x2124477843901e6 0x181c10b81bd02b6 0x242a682a7047e 0x56e05785070b32))) (q (q (w 0x8fc2e480931591 0xa7c15b86eb0b0e 0x85e42488ef0dde 0x87c10b82e90451) (w 0x23bc424899d10ae 0x85e2cc80af02b6 0x9fc4288b3f0701 0x195c33286bb184e)) (q (w 0xef419f800b0ef2 0x141c316858707c2 0x290446642298642 0xa7e5108a150f96) (w 0x18b42c386bb184e 0x38c25c840d0a0e 0xc841cf85d310a2 0xcfe2c386b285db))))))) (q (q (q (q (q (q (w 0xa7e25c840d053d 0x21441c0c4f90d15 0x38c35d8c27053e 0x161c190822905da) (w 0x150a114c5070c5a 0xa94184835104f2 0x1f2432f8205164a 0x13ec46688d500ee)) (q (w 0x1aec25c84e5030e 0x309c51086b9032e 0x141c31685870b32 0x38c13cc851081a) (w 0xbb628385990702 0x8643e483150a85 0x200c03a88cd0cbe 0x1aec6138a2109fe))) (q (q (w 0x141c31684e501c6 0x86635c8851081a 0x8a4111858705da 0x166410f815b042e) (w 0x2a111c0af0a0e 0xd64332838b0096 0x166410f82290446 0x85c0ad80af0b0e)) (q (w 0xe7c13c86b28447 0x16cc1c483e907c2 0x8a628385870b32 0x65c25c82e911ad) (w 0x17e42ed885685db 0x166413f864d05da 0x27041ec42ed8d76 0x207437284170746)))) (q (q (q (w 0x195c2ef86a11032 0x18b42cc807905da 0x1aec1fa84b90a0e 0x86613c821885db) (w 0xdfc1be80e305da 0xd842c38599043e 0x85c0ad80af0a0e 0x11f423a88e708aa)) (q (w 0x87c10c42798446 0x56c28385870b32 0x2bc1118475042e 0x866360829e82b7) (w 0x8a4028815b01c5 0x11f413c82190642 0x85c11188e708ea 0x1462c380af0a0e))) (q (q (w 0x105c20c80d3066d 0x5840608144815f 0x144c1ec807f02c6 0x1eb437287230f9a) (w 0x1dcc38d879d015e 0xe4402387770f26 0xfd45ac836716ee 0x1fe0cb86c10956)) (q (w 0x95448387bf04d5 0x25a436788ad0bd6 0xa9419b87750eee 0x210405b80d30746) (w 0x1064199851310d2 0x1b943e78783082e 0x208c40e88210e9a 0xfd4360819700fe))))) (q (q (q (q (w 0x5f441b407f8956 0x167c02883a8815f 0x11e425f842e8183 0x1e6c130415b8802) (w 0x194a0bec2810d86 0x1bfc59e40998132 0x18745ca88ed07fa 0x1bbc02a82f711ce)) (q (w 0x1e2c1ac85790aee 0x2f34442421790a2 0x31c62a42199082 0x8a6577869a8447) (w 0xe7c02c867b0129 0x11dc1a085c112e2 0x16fc3b442558fee 0x16f416b835a84f3))) (q (q (w 0x330c5d882b0853f 0x17d459542d79a0e 0x95a176c26b04d2 0x173c1768b2b0726) (w 0x2c3a12bc6f50e7a 0x162176c4eb0bee 0x11bc4cb40598736 0x161c2de840906b6)) (q (w 0x267218ac2ed161e 0x16d21bec40d11de 0xc5411f839f1812 0x2c3c176821f00b2) (w 0xdf41ea859906fa 0x1f4430743158b32 0x160446387bb0fe6 0x161c11387b518b6)))) (q (q (q (w 0xf542d1843909d6 0x1ada1bfc59910ba 0x15c26886430c96 0x103c2c3811500e2) (w 0xf5c45e81fb0812 0x1244246898f0826 0x16041a084010866 0x1e402b41158872)) (q (w 0x15bc2c2838914e2 0x17ac2fe83c709ce 0x1a84289850d0bbe 0x1da43b788930f9e) (w 0x87c0cd80bd0d82 0x115424d888310c2 0x2fb4428835f0866 0x2c3c4c782550682))) (q (q (w 0x15242a385811966 0x166410f867b09d6 0x15e1bf862d105e 0x45620981151811) (w 0x2afc08988791179 0x161c28385bd06b6 0xdfc02b8115161e 0x255a02bc599043e)) (q (w 0xe7c604811304ea 0x16f402c835b157e 0x2c3c275823f0a0e 0x9b208ac599043e) (w 0x33143608877103a 0x16bc2c3878d0532 0x8fe24183610c5a 0x10cc321864b0875)))))) (q (q (q (q (q (w 0x1004013802d09a2 0x9b446381fc84db 0x9b620086810382 0x232424881bf0611) (w 0x41c4178af30ce2 0x285c3a7875b10de 0xd04206884105ca 0xc5402b42758802)) (q (w 0x2144008827500af 0x8fa13ac6790d1a 0x1004430827504da 0x8fe1cf85df0c0a) (w 0xbb422180590826 0x15c4208553043e 0x4541a0897104aa 0x8fc1eb426d8b32))) (q (q (w 0x154c10f80590826 0x25c412a80571082 0x8fe2cc81150682 0x126c5cf87690179) (w 0x2f3408a8255132a 0x76c2ef826d105e 0x15c420841510c2 0x11b43a1885084eb)) (q (w 0x20bc5e6811504ea 0x210411f84eb04da 0xb9c41b427580ae 0x263c2198851098e) (w 0x95410f81fd160e 0x19ec136882f179a 0x15c420823f0a92 0x166413a856f039a)))) (q (q (q (w 0x7f2136c1150682 0xf8467384d1004e 0x13ac2a4826d073e 0x4541a08971047e) (w 0x45602b8599043e 0x61c03a825f0611 0x21b4417423f89fe 0x218442e86bd04db)) (q (w 0x23bc2dd883e84eb 0x21841a0840d04ea 0x1ed42c981cd14d6 0x4541ea885d0b46) (w 0x1ac213ac0571082 0x31c42c685250a2e 0xd0423b893d071e 0x9d214cc7b50b0e))) (q (q (w 0x9c016829905ca 0x21042cc821f03fa 0x21742d1859300ae 0x9b2013c11507aa) (w 0x1af42068c7111de 0x7f642e8a6b10c2 0x1d5437180110455 0xe3c01982e50572)) (q (w 0x7f405b894b0846 0xa1442081cd0682 0x183c1dc80a700ae 0x9c0de853d0b1a) (w 0x166427585870b26 0x21742d187b514d6 0xafa008c11507aa 0xe3c63889ff1282))))) (q (q (q (q (w 0x29c1dc801108ee 0x6f429e858d0c1e 0x166410f8a6b004e 0x1ed42c384eb0682) (w 0xf5442e85a30b26 0x23240544011822a 0x29a013c1c1081a 0x1a0401384330f5e)) (q (w 0x164c008839d0802 0xd0427585870f6a 0x45442e83d50b46 0x17e435488608023) (w 0x2d6c47040578bbe 0xec36c40a99822 0x45410782de822b 0xa6c02182e90236))) (q (q (w 0x46e22e89ba822b 0x22fa00fc353003d 0x1afc178804d04f2 0x7061578218837b) (w 0x76c13883a70da1 0x1dac18f85f307d6 0x21dc371874b0f2a 0x440de81c10eaa)) (q (w 0xa3435f885710da 0x13400688490162 0xf6a0fec0b705e2 0x2b541ba8377064e) (w 0x16f40928a8d06a6 0x210c1ad804108c2 0x22ac008825510a2 0x46404784cf10ae)))) (q (q (q (w 0xbc4026800d1092 0x1d5c3c4871510ba 0x4943b58b72824b 0x1341408c5510ee) (w 0x6cc0fe80b705e2 0x49600688491436 0x83e360819b0bc1 0x1a4c40e8c1111c1)) (q (w 0x1dfc43b828b0d22 0x23c4e786c103da 0x464157885712b2 0x1820f6c2f1009a) (w 0x2f74428406185e2 0x1b2448c80cd0433 0x184136c2551086 0x2174092883703da))) (q (q (w 0xbc4026800d1092 0x2a2092c1fd016e 0x83c02640a98bce 0x209c10c41ed85e2) (w 0x9b442b41fd86ba 0x83e08c885d011e 0x10437181db0465 0x11dc0e088430eaa)) (q (w 0x215c2678011086a 0x6f4058828d106e 0x3442481ed041e 0x70609282f1009a) (w 0x2bf43358c490e65 0x210c2f981db0762 0x10d414686bf08ee 0x3442484cf041e)))))))) (q (q (q (q (q (q (w 0x20dc09282f1009a 0xeba092c1c1018e 0x19ac2f588930f8a 0x2f447b89a10ed2) (w 0x1b04178804d0502 0x4940e080cb0336 0x210c0fe8838824b 0x86414f41c184aa)) (q (w 0x210c0e0898312ae 0x23c0e0c85704aa 0x212408c86bb14ee 0x494178804d001a) (w 0x23c36481c083db 0x13400688490232 0x16d2047c12505e2 0x70631085b30ac2))) (q (q (w 0xd6c0e0801f0ef5 0x217410f81a910a2 0xd0442180410022 0x134006884910ae) (w 0x100420f401f85e2 0x20dc267801f1306 0x217405881bd10ae 0xbc4026800d1092)) (q (w 0x218404781ed024a 0x7c0308860803f 0x14e42cf8558803f 0xd0442e80e310ae) (w 0x264c42b40618642 0xa040ed885d01c6 0x13411187550dc6 0x25c4441408f85e2)))) (q (q (q (w 0x23c42e8a910b82 0x1d54443884300c2 0x64c11186bb0d86 0x212441b80c7102a) (w 0x13400f81db001a 0x1aec46d406185e2 0x1840068849003e 0x4408a877a811f)) (q (w 0x2ec065800d1092 0x1d6c14081db125a 0x13404787d90ece 0x215a047c19b05e2) (w 0x23c178804d08a6 0x21743628c8c811f 0x18600f8061011e 0x184047c09110b9))) (q (q (w 0x50c37940bb803e 0x2e5c1fd866f15aa 0x155c0e988510fe2 0x1d4416e8b8905f6) (w 0x221c23b837b03ca 0x1d5442186e30e96 0x31c11182f30eae 0x12142ef828103b6)) (q (w 0x18400f800d1092 0xbc402688570b52 0x236c41b40bb8176 0x212403086c70176) (w 0x21205dc01f001a 0x14bc475843308aa 0x1ce40b381690f12 0x1041798a5b106e))))) (q (q (q (q (w 0x76c42e80111086 0x1004363879f099a 0xe7c27889e30fee 0x121405d894d0c06) (w 0x7c14080610122 0x341788849009a 0x2d7c3e9890c803f 0xfc4454061895a)) (q (w 0x216021813c807f 0x2362000c0010455 0x31e21e80bb90ee 0x29ec03e800f0e49) (w 0xa6c00f828904e2 0x1dac40e87550e96 0x3e35f8c3d10ee 0xcb203ec7ed1995))) (q (q (w 0x19dc59340cb8bee 0x49623c8954822b 0x237209ec60312d9 0x1ea20a1c4eb0f6e) (w 0x215c421835308b2 0x64e24d86a082d3 0x339a0d4c5c5077d 0x316c42541bd8b82)) (q (w 0x74e14982c28383 0x1e420f2c0fb06c9 0x170c42a41ed8a8e 0x83e0fb88fa83fb) (w 0x3ba10cc4eb044d 0x100c1aa40ef85ee 0x89e35f88be8447 0x206a12cc45904b1)))) (q (q (q (w 0x170c010426d85ee 0x9d634482d48043 0x243213cc67f16d9 0x11f4110428b895a) (w 0xa4e2d485028443 0x68a14cc5a90a01 0x13543e341a3838a 0xa7e1778890838b)) (q (w 0xfa15cc2ef0ec9 0x153c2b8403f85d2 0xb0e0068708857f 0x49a16acaf91001) (w 0xbbc3bd412785d6 0xb6e35f82da85bf 0x18ba141c5a50505 0xb9404242e78c62))) (q (q (w 0xbb636087a6810b 0x20da178c46d1175 0x53441b414b8296 0x5260a48836829b) (w 0x20da0b3c167106d 0x137441b414f829e 0x3ae075883685e7 0x20da072c0e5106d)) (q (w 0xc4441b40dd81ba 0xc3e18788368623 0x20da18ac4db106d 0x5c441b41a7834e) (w 0x3de07b883682e3 0x20da074c0e9106d 0x68441b416f82de 0xc9e26188368343)))))) (q (q (q (q (q (w 0x20da0bbc177106d 0x5d441b417b82f6 0x5e60bc883682eb 0x55a0b9c173106d) (w 0x56407f415782b2 0x6be0ac81ae81ff 0x137a196c15909c1 0x5640d8435582b2)) (q (w 0x5660ac83128363 0x3402189c61f0cb1 0x10440c5436592e6 0x14c412829286eb) (w 0x146c28882070c26 0x151427a835a8527 0xdde276858d0d62 0x25ea1bdc0b30605))) (q (q (w 0xdec340437f87ea 0xe060c386b886f7 0xe4e49a84bd0869 0x24221cdc1570611) (w 0x256c5c443a3836a 0x9cc14a43a783c6 0x24d425e842e84e7 0x11d41af43a988f2)) (q (w 0x13d417887e2875f 0xbc61ff846b0d1a 0x7a406a89331361 0x1942c580988763) (w 0x244073860509aa 0x19c192870080cb 0x28b2073c5fb0962 0x9ec29e43258a9a)))) (q (q (q (w 0x6240c243bf95c6 0x214422d882e830b 0x1b2441c839e878b 0xf66364833e87ab) (w 0x14a41edc527101d 0x6941ed43e1834a 0x21040348856834b 0x1b240d280ef00d3)) (q (w 0xfa6175882e87b7 0xf6c28a85210d6d 0xf6e2ff8b3f07d2 0x3c40b5868d1895) (w 0x146449d85231446 0xfa4024800505c2 0x62427a811687fb 0x1417085331752))) (q (q (w 0x145435b400587d2 0xd741fe8005022f 0xf6459f83c10122 0xf6c3248647073a) (w 0x1659f83db0b8e 0x1543b0802f089d 0x171c1f483e108fa 0x13dc299402f85c2)) (q (w 0x69432d8973022e 0x288c0754117967e 0x7bc163818990ca 0x5a442843db854e) (w 0x88c5d5884910c2 0x145c28f83db0016 0xb840488117078e 0x2cfc017839d07b2))))) (q (q (q (q (w 0x17fc03483c1000a 0x96442841178d92 0x4d4080884310ae 0x5c433c82c70486) (w 0x11cc4248a230d62 0xf042ef851508f2 0x40412c416985c2 0x219442881391092)) (q (w 0x215c46384f50312 0x5c61e085df1086 0x3cc5de8a4513b9 0x5a40b885328313) (w 0x192403480050122 0xbc1ec81170c8e 0xb8459f839d0bfe 0x4fc12182ca82d3))) (q (q (w 0x5c60c48a2301d6 0x1ac407586790589 0x5c428a84791446 0x141a6809102d2) (w 0xbc08b864700d2 0xb8459f839d0bfe 0x62451141178782 0x1a408b893b0a46)) (q (w 0xd341ce82e10122 0xf040028b3f005e 0x1842002c3e90bfe 0x2a64409402f83ee) (w 0x45e23c8c4280d3 0xf040028c7f0d6d 0x83c07f40058d92 0x71c30889431026)))) (q (q (q (w 0x8740048007054e 0xe7c25f83270a0e 0x218c017824904fa 0x2cfc04883c10baa) (w 0x14170863f0c8a 0x12408b8068800b 0xbc1288633183e 0x19142ea863f0122)) (q (w 0x1b6c05682308013 0x4043f387e10e76 0x82c1408aff0afa 0xd4c004883b1966) (w 0x210c22a847310a2 0x230c11086870a66 0x212417c86230a0e 0xe7c24684bf064e))) (w 0x184c00285df10c2 0xf0430886430c82 0x4c5d50122 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,53175123734153644149342547706613383204),(1,25389360826428660365017092),(2,1085497817156026425),(4,72846599242923261012910176),(6,696345),(7,37783101313537369706889244),(8,125908376428585),(10,1085423041976401973),(11,68726255517749),(12,16979329052),(14,382835107867828240),(15,434201),(16,72846230055811618306039911),(17,31435797993676145474871301),(18,574473397201542202150809305240),(19,117110002196629),(20,4624924244414942749162676090511508),(21,116561655931021),(31,10920940922627049201681),(33,974901),(35,1711438235534270541),(38,3758424089),(39,65289890294408774029615249),(40,497706605331327126719353397277),(41,10920981453923043057702),(43,140750105714789),(44,8892375604550803562701),(46,8449455562006669238405),(48,34155733455309678097899549),(50,9445872508951535878246),(53,85837312243812533516058644),(55,3317776),(61,111230473590450125055836264),(62,61147084234342491280266483630858272792),(63,309515236545900149355470979101),(64,49183545452342081346504667787847499800),(65,108203214755541697383669795),(66,14056806322874442104856),(67,111225898279995991998603281),(68,432390096663314456),(69,4612194978517769191449),(71,16979460192),(72,16980516960),(73,1053962173867958469),(74,8449581680390569566304),(76,633898146676459638310974324833),(77,8892299034559367233638),(81,6936791021115155873940),(82,7969822190145161552008),(83,1135039063399416029),(84,14020102025497818177552),(87,8117414157133011845148),(88,563012082606710825),(89,117661972979867),(93,1391681011917979677),(94,1441220606745190425),(96,564555367452737661563838996509),(99,4612194971918283481117),(100,77380144830940816575168608),(101,1031441426146467993),(102,17181630560),(103,119697676243873786449633356),(109,14020102025498623320093),(110,84122639949852),(111,564556274589981885982011711624),(113,17181843558),(114,117107988783132),(115,128452095013250388629987357),(116,84122639835164),(117,99516071190556),(118,140753998930016),(119,7969808684294551576709),(122,61580101107728),(123,117107988668444),(124,117110136283164),(126,54504919585414888494128214616442478662),(129,93391585816761683868418056),(137,72846340952480183121256612),(138,9113682483092091478169),(141,106389641527147772961693728),(142,732891939054749636707565772808),(143,140754468831413),(145,693273021577830163784080236563),(146,8117526766917120106592),(147,4722803379865477390344),(149,8117526747673720447072),(152,70124191552762045392953493),(158,1139541563380900010),(161,4990062091175910104069181312647264),(163,16107503665),(164,120407194820636),(165,10403078172),(166,120406926319644),(167,14698111004),(168,3122241816493674308526311921014249959714848772),(171,981871590588432413),(172,138551150149661),(173,986405426651365472),(174,139102516584560),(178,563006585048596521),(179,103914654621724),(181,65289890294399977131229320),(182,15385161086952526356521),(183,121508719763484),(185,6936696432327499284508),(186,8117288053044910587932),(187,8117414157133414563868),(188,8117414157133414498332),(189,8117414153834476961820),(190,34155881083305463302660125),(192,564565342824666862889179193424),(194,990912328638914711),(195,122609909063777),(201,1711489363026616428),(204,15385093521413042012213),(207,139103926198300),(208,88521357598748),(209,9076779986645838782627),(210,5192893617573409733532072021270624),(211,88520954880028),(212,8449626711988192583849),(213,9445872502353728020576),(214,88520954880096),(215,725166411626971165),(216,725166411089715229),(218,121510733455388),(219,1324114368425951271),(220,13134644785966536532009),(221,12685058076),(222,1085493418036633764),(224,8117540287061851127940),(225,11476992167),(226,8892389115346598297702),(228,34155881038276065239531540),(232,49183545353304460093767087607240695826),(233,9445818463005349060753),(236,140753998897248),(240,61030009716752),(242,8707894644215914078341),(245,477434343435485260),(246,9335110974768183681225),(252,1031448572972048517),(254,1085496718181965993),(255,125356406538405),(256,125355601207443),(257,131957302001883),(258,3383639),(260,13134590742770135670837),(263,8449514108801690968217),(264,1017909734395904163),(265,92919941062758),(266,96218610196582),(267,564564738398979342783054921814),(268,1031434827734229094),(269,95668787273831),(272,77380144785889425058111584),(274,279803768465820320134859194397),(275,11806479219252693016601),(276,316950433490457345657250922546),(279,17249050736),(283,65288230010875998232559764),(287,70730388677215059637977185),(288,609132393607900912731695636582),(290,15772123299),(298,1085493418573504608),(299,742798177496681857569939128324),(300,32644797613785568709779478),(302,139103053766684),(304,11806492721256488894493),(306,108203214796076295335501894),(310,69218825407669225529745510),(311,468430989652525097),(313,97318256050320),(314,1540282755513507891),(315,38822564643120391260494410189753660106311127400452),(316,8449559148646590742674),(317,16040419490),(321,89464311009555304971182103),(325,12987016787981436002333),(327,11806492730052581761041),(329,40878466949022954587268676973880606761),(332,13577380161131719032873),(334,7221300421399992395799762066382884),(335,89464348029153588610932753),(336,3387454590908360775590154292625430),(337,11437512781244827607059),(346,1711438235534499932),(347,986407079945338976),(348,4612154446118505562153),(351,8707921641073324351591),(353,463926292661051433),(361,504464188073861136),(362,8117540287062320914580),(363,14648101949943616806962),(364,77380144857965164930744496),(365,37783101282031963725963296),(366,107605466460576114031329316),(367,4722834886370701606920),(371,59155027310614887743848137278914052177),(374,14020966716626004516905),(376,118211795402848),(377,139103053651996),(378,4169419077549788733465),(380,1245269),(381,1603340298196131876),(389,20670357557),(391,16980090908),(392,139100905971740),(393,9445818463007631081648),(394,139103053717532),(395,732891635790277062173288349721),(396,122610110759111),(397,103366958029716727928602697),(398,8539174249020996531269759072878601),(402,1108000968262574182),(403,121510732496924),(405,6267544373110663585739529358196754),(406,9298154428527721324573),(407,7261382443992048301885083051663394),(408,1711438235534368845),(409,12544200349672429297683),(412,126035239624315095913037865),(413,14020966716627078283293),(415,17181818982),(417,8117540287063193305236),(418,69218936178205659461886054),(421,10201014313),(423,1085496718181867684),(426,8154442781860312129565),(427,140753998930135),(428,118210990497894),(430,13423403111),(431,14362927207),(433,6288235307460345273697799982219282),(434,77380144857950869198807198),(435,1711436585461620765),(438,9076770979995400216723),(440,3911115109377081909266),(441,140753462026336),(442,999887088878010396),(443,77380329311876407016341600),(444,8449581680390569140357),(445,9076816015442857918642),(446,8560320691627378516121),(447,12544222869869724082244),(448,1108016364579414113),(450,1108005919353659590),(456,1783634368238952533),(457,7969952814325564178460),(458,1062975417483559014),(459,192971404951628),(461,8043582150340129210397),(464,15385147564608570753065),(465,986407079945338908),(466,1108009767442595972),(467,267426484283500698190626570281),(468,959382179619274780),(469,316950433158339382339982499913),(470,8781713157805590249639),(471,977391633413906535),(472,30528955996465790372429853),(473,126941195970631135958433804),(474,8560262140434176327816),(475,9445732883617581105248),(479,74357572027485560155422822),(482,117657945448533),(488,106390194929469984315351057),(489,76473450479740644046209193),(490,1085496166747783264),(491,8892362092101781495972),(494,89464680084048367610699781),(495,114912724066400),(497,871548477895258300936702107673),(498,132505178546272),(499,114912455172192),(500,1245241),(501,111225898334040836526440489),(502,941364485729419361),(503,348489025212136045175137285796001895022688),(504,1080978823225409633),(507,14020102025498287939675),(508,70124486732196820519288935),(509,3911101602428839280644),(516,1108009767845404819),(519,959366236768223379),(521,8892393618949313044681),(522,1139543212245606613),(528,69219120699707185345888404),(531,66801010733993954571919496),(540,8560320691627378516131),(542,169330495365149),(547,990910129816936596),(549,8191327264457341788313),(552,316950433490308698279225212957),(562,11806425167261876953117),(563,8449568162991865798759),(565,119311441764448),(568,279803768724218863350387703840),(569,119311441272928),(571,119311307448416),(572,119311307055200),(574,119310501748832),(575,316950432383517580598654181396),(576,977398780306587745),(578,139104060350560),(579,1445725857519640668),(580,8892235975916099149920),(581,3394597273064513642525),(586,871548477895258297637697462297),(587,11806492730052581761049),(605,2495003807733439070947687925432388),(606,121510329843740),(607,121510733455456),(608,139103053766752),(612,128657693253660),(613,121510330736736),(614,139103053717600),(617,1080992017096704103),(618,132506789388390),(620,8449424030761158328452),(629,15369789542),(630,15772442726),(631,70125667436419621632147552),(632,14967070816),(633,124807925784678),(634,14967038048),(635,14966579296),(639,1004422578033639521),(642,1031427680908894356),(643,16175194214),(644,21270041497080665636292930020198449222),(648,9076870068534930620518),(650,122610379333728),(652,122610378874976),(653,9076843043636752203878),(654,122609573568608),(658,141302076940384),(660,141302076547168),(661,9445732885817342951520),(662,8191345279406278180960),(663,9445732885817342558304),(664,9445732885816805687392),(665,9445732883617782431840),(666,9445723876418527690848),(670,9076870068534930358374),(674,9076870065234516426854),(677,11476983911),(680,128108474212454),(698,911158024868910164084902928423),(699,128106594902118),(700,16577650790),(704,117110136389781),(705,128106460668006),(707,2023526),(708,135803042062438),(710,16040943718),(711,16040452198),(712,990910129817010329),(713,1031441426146426982),(714,8449599694786998206597),(715,1062975417483550822),(731,1062975419631042662),(732,1139536613565079654),(735,1032480683002429773374623653917),(747,8449577170191053504614),(749,1062977070777794662),(753,1711438235534499947),(755,1711438235534450789),(760,1711436585461620813),(771,8781695138458540515430),(772,139104396091610),(780,4990059617109146421709435642724454),(788,17181794406),(789,9076870066881837711462),(793,72845197051658138817953945),(794,14362271847),(814,77380144848955214816215136),(816,74357498213472274188902502),(817,6014115999072938770436),(820,1031425481885687956),(822,1031432078150107238),(833,9076870068531105128550),(839,9076883580983482826854),(844,8449568162992671047782),(867,17249050720),(868,17248952416),(870,141304157569121),(873,216056316706820),(874,218255339962372),(875,18692905762820),(876,3244048),(878,224852409729028),(879,3350544),(880,93394242494713510052266004),(881,3481897),(882,3449173),(883,140754468700341),(884,3547417),(886,3252489),(887,99516675203221),(888,1017931727581364326),(890,3211280),(891,128451984121095870547787811),(892,3285008),(893,990910129817165977),(897,62129319616553),(898,25389397733427606867582994),(899,3252501),(902,8892402609102311964774),(903,140753663410278),(904,3449113),(905,1657386792058101833),(907,14648101934000496779293),(908,13134590742770135670825),(909,3350811),(910,3416349),(911,8560320693827207323829),(912,3514653),(913,3547421),(914,432363708048670736),(915,968358040913584221),(916,15385134061506068627506),(917,15532708014095745040434),(918,794795288322527700246176800816),(919,3252519),(922,3449129),(923,1950120767970943012),(925,3547433),(927,1108011416508842086),(930,309511609325692409056575504413),(931,3416365),(933,3481901),(934,3547437),(936,89464347826474012052234257),(937,8560284664479895593096),(940,3547445),(941,3383607),(943,69218862391235961693569126),(944,60755311598650549368684640),(952,3547457),(955,3252549),(958,26575380509),(961,12544222867120810532893),(962,3449161),(965,968384432145981542),(967,217710416576588),(970,3481969),(971,3514711),(972,120407396147332),(976,8892299027960149778534),(978,1153054011530338400),(981,9445732885817342435424),(983,1139531116543770772),(985,1108011416508866723),(986,1062975420436652134),(987,8449568162992670687328),(989,1067470223769706644),(990,77380144785897674012991584),(993,1031423831812808851),(994,218256615301124),(999,3514721),(1000,1108014716319056050),(1002,3416421),(1003,3449189),(1007,3383655),(1013,12544200349122673844244),(1014,111225344855152483302449200),(1015,66498890031612333103677576),(1016,32039855012065095822385156),(1018,51511966255614090670908775577913065522),(1019,1031444725486919776),(1027,316950433490457340159290130482),(1029,14362566807),(1030,10478313637148706947092),(1033,70126147164364328548991108),(1034,4722803361173309988884),(1036,4612172460519364100125),(1043,118211795796064),(1044,1153060608667132000),(1045,108203214796077944535818278),(1046,62129320009781),(1050,139103926198368),(1054,1153060609002873013),(1055,37783101264017565216579620),(1058,13134644792563942072356),(1059,106692057435979169445617686),(1062,1153060608667197536),(1063,67405584157618780838723720),(1065,15385161086951250919477),(1068,1711438235534401628),(1069,8449626716386238996644),(1071,316950433158352895887979126825),(1073,1474617),(1074,65289853472984818926297241),(1075,8449599696438547857609),(1076,871548476862213607912668135453),(1077,871548477452536439868466921501),(1079,1396146674367512598),(1080,99517145063570),(1081,3416373),(1082,8449577176790941769861),(1083,3449141),(1084,1108009767576969363),(1085,3911115109376611991556),(1086,103367511405016790553763859),(1087,3416405),(1088,7933005268139209949286),(1089,139103926198485),(1090,169328549208084),(1091,3481957),(1092,8412670170695801380961),(1094,316944084194618862312706277384),(1095,135255098613907),(1097,3416445),(1098,7859218298442515480729),(1099,3514709),(1100,70126146939164004134969480),(1101,11363649243757330972713),(1102,1711498158918287452),(1103,1139527813981954144),(1104,77380144776890473952575584),(1105,1387139475112869929),(1106,871548477895258300936769241117),(1110,3244081),(1111,72846488526425624830746772),(1112,77379369995616730553131104),(1113,990910679572750483),(1114,2793781),(1115,17281748935912820717339926705188552712),(1118,125906229436562),(1120,1891582215998275616),(1121,95668317397088),(1122,99517815996548),(1123,12148170884),(1125,14020102025498287939613),(1127,38690238422650499650682921),(1128,60755311598650549368701024),(1131,38690238400125902027882528),(1132,1891580570556104733),(1135,14611262528631226105885),(1136,58280156692496),(1137,7464243680950011142627150703312944),(1138,8449514108801221181593),(1139,119310501748822),(1140,101716973527080),(1143,119310501748820),(1144,68916741670855888258367635),(1145,101716168220724),(1148,1139536612155629721),(1150,8707908163812030062738),(1151,633901773084893518286802190432),(1152,1139531116745236676),(1153,12544240881519320178708),(1154,1139528917520162844),(1155,38690238400128650806951965),(1157,103365434834968),(1160,2596457948433448315573356393431088),(1161,38689795646745686332481577),(1162,1108014715043725414),(1164,16174071904),(1166,2821345112619773753014507043324181989812469801),(1168,66498779292607692693209185),(1170,8818588603513530818696),(1171,1031441426146468003),(1172,140754468577477),(1173,117660362031255),(1174,38687692501721560006262804),(1175,217711691915340),(1176,1466500),(1178,117108257234972),(1179,1535758262815981588),(1180,51513223841771471174822294847513362450),(1181,88520954478620),(1182,71637488919836350890975380),(1185,8449437547608159715474),(1186,2023510),(1187,8892303531561723437201),(1188,17181688023),(1189,135255299866787),(1191,39383004309275765649627078342993133716),(1192,1062977070777671843),(1199,14056905428458348773412),(1201,106390194929471083759968285),(1202,128107467563177),(1203,83569393999945),(1205,131403519107230),(1207,8707921674610912297129),(1208,1085496718383685828),(1209,132503030800542),(1210,77379369995620579783417952),(1211,26307469345),(1212,1153060607123431520),(1214,140753999110319),(1215,77380587593335932066791632),(1216,8560320698775009304709),(1217,1053968221517553861),(1218,940931148645387661563501412384),(1219,14020088508102336061525),(1221,97318457319579),(1222,122607426191521),(1223,1031442526463664276),(1224,121506639339669),(1225,89464311135656095007449124),(1228,117108861247637),(1229,99136086609449551411879961),(1231,76473118411316372855619747),(1235,1736729),(1236,1736856),(1238,12544673229832528240660),(1239,1441222257086496800),(1243,13134568225872584286281),(1244,32644797613768523796258852),(1245,106389641527147773028802592),(1250,13208332683068834390054),(1251,316950433158370914134779363376),(1252,1139539913710534820),(1253,224308761567322),(1254,309521886043754414385807376404),(1257,169328549208100),(1260,3800475185030400983044),(1272,316939248491340398847466848264),(1278,227807566732857310913233305620),(1282,316950433342788808128879845446),(1283,8892235968219517862033),(1286,39189255943439759636216547539563014862769781735449),(1290,126035239624308497970798660),(1294,9076793500193768792262),(1297,9298154428528259072029),(1307,9076770979996205891679),(1312,16510730335),(1316,93394242494713510253731860),(1323,11068532855527891509265),(1328,316950433490434828759296966704),(1332,13134568226422340206633),(1333,139104127590618),(1336,33853834064321745101848592),(1337,119307279974472),(1339,16107184253),(1342,1139539913710731452),(1346,12544182333624451440660),(1349,89464347826477860678582277),(1352,1153060609002873052),(1353,61147084234342491280370081818067992592),(1354,89466598545432033873960968),(1356,125909316288644),(1358,10920940896786848227363),(1361,693273021061321329719944314897),(1362,982954919705807997295122317321),(1364,905319193217540233),(1368,107605392691615868580618281),(1370,309521885896220996392001904713),(1371,131402915176610),(1373,841831266827361102804048576528),(1378,17180778591),(1380,1022435876964696212),(1383,486445391383298089),(1384,26374201348),(1385,508963389520150569),(1387,129203757678755),(1388,693273020434064477219677478917),(1395,74357387496987284068671666),(1400,69218973125745250625986708),(1401,7859258841836089974932),(1402,626466878999102131233380147348),(1404,990910679572963476),(1407,272378244514514779922241994774),(1408,1153060609002873020),(1412,11400637341584805478450),(1414,292182262422707962826025648148),(1415,109958210052137),(1416,169331569106985),(1419,9445818464107210014865),(1420,71335183677961896250147016),(1422,959382182840967301),(1426,103367511432038939215175750),(1428,534854781291756143354450206856),(1435,139100570427540),(1436,812122821726039217393512292360),(1437,871548477895258300936769216537),(1439,1376313),(1443,125357748953229),(1444,881506399244266231986234236964),(1448,9335106460721517985940),(1449,2596457948433374528594861323845661),(1450,11806492721256488837137),(1451,792320314680017686342433964080),(1452,1711438235534319645),(1453,1711438235534368859),(1455,1387155418232823837),(1459,103669226418631031602331670),(1460,292185285143062841674640441366),(1461,31435871731112846224048153),(1466,208915598680080),(1467,208915800236139),(1468,126035128867282862048190532),(1470,3394597273062768812051),(1482,7969822189595405746312),(1485,10330613570576129925140),(1488,125905424130194),(1489,8449581680389965389993),(1490,1153060608600219836),(1497,8449545644995675234437),(1502,7859263336088862007444),(1511,14020088508101127929905),(1512,8707894651363880632489),(1513,103366241099929),(1514,1112518865903722660),(1515,13134568225872584187940),(1516,14160674900),(1518,463918595274252313),(1519,107598235323386771469148165),(1522,534854781291796676850608128145),(1523,38690238368600704636330034),(1528,815249400431583365),(1530,74659729681894429093560452),(1532,89464680079544767983435812),(1533,1153060608667246805),(1534,132506788896870),(1535,71335183677956398759051412),(1537,130307899932826),(1538,29319661241960341157855261),(1539,128108473950310),(1540,132507057823962),(1544,14020102025497818177613),(1546,130307900014770),(1548,1085496718383685796),(1551,828761848245592211),(1554,126035239624308495823052820),(1555,17247895648),(1557,140754468577468),(1561,1769961386357833749),(1565,37782916796572979830325280),(1566,20669964324),(1567,20669964329),(1573,9076798001594171441305),(1576,324272368384024580),(1579,534845714089895152849112998036),(1581,117112149655684),(1582,1031441426817654949),(1588,1441214009675546641),(1591,121504357056540),(1592,8449599696438547783828),(1593,747653619948109896),(1596,107598567396306946577735716),(1597,96718788413088096477347896),(1600,103357582999576),(1605,1031445275377049801),(1609,41783321010185),(1610,8707894648615906992292),(1615,1441214009675546649),(1620,12080062505),(1621,12080971833),(1623,12618036868861838139465),(1625,92366024007753),(1629,841825826218405933858657837069),(1633,1387155418232823827),(1637,61147084234342491280370066422287794200),(1639,564565947767651419570452988041),(1641,108312969625746),(1642,8449599696438547464345),(1643,72845197051654290124554376),(1648,38689463605329816619057160),(1649,13134969048988400803941),(1653,12013813892),(1663,1896077572442497060),(1665,11363577186163292930077),(1666,14648101934000496590852),(1667,1387155418232823813)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2488214 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26a2017c4bf073d 0x17541e0839f097e 0xc8c348837080d3 0x224c5bc822d0d3e) (w 0x15f43f387e10e76 0x214457f83530212 0x210c587845508e6 0x230c110820b0a66)) (q (w 0x123431185070d0e 0x23a41cf82810906 0xf042ef849b1092 0x17543208613000a) (w 0x218400480690c86 0x17541e08091005e 0x14cc46183c48013 0x210414d874508aa))) (q (q (w 0x1432180090c46 0x1234364809110c2 0x21241fa8437064e 0x123436486b7097e) (w 0x244a488508013 0x52004c48d0d92 0x246048857000a 0x20ec567833e80d3)) (q (w 0x177c35884f706ca 0x17546048857000a 0x1b241e08009073e 0x59441d40ad87ca) (w 0x161c35b84f706ca 0x218400283e5015a 0x175460488570122 0x1b241e08009073e)))) (q (q (q (w 0x288c4788156800b 0x145427b89910376 0xa9435b83090602 0x24460485d90cee) (w 0xe7c2ea80691082 0x1436483c10012 0x241cf85d50d66 0x2d22002c3c10d92)) (q (w 0x195a004c8770fae 0x1a600286550a4a 0xb22056c1bb0591 0x227c0b540ff83de) (w 0x11dc17b80f300aa 0x3fe15380fe822f 0x2bc01881330595 0x10bc3dd8b47069a))) (q (q (w 0x1aaa018c0f90866 0xd144404165861e 0x101c0fc800a82d3 0x16341d6854482d7) (w 0x7c42041718b0e 0xa243968c9e8313 0x215c2d38842838f 0x634057421d90ba)) (q (w 0x62615281888447 0x90e430808b10b9 0x39a124c61f0bb9 0x13dc22540e78792) (w 0x161c35c427d88e6 0x61a170c507058b 0x61e35b86b30d1a 0xeca014cbbd0051))))) (q (q (q (q (w 0xc8c54283cb0dca 0x4da1a2c4b700ce 0x1c5c46f434d9256 0x23642df88770ed2) (w 0xbbe17786bf051a 0x2dd21d9c4f70441 0x1dac40e8261050e 0x1ccc040831e8783)) (q (w 0x29dc2d4816d0ed2 0x20614081df10ba 0x77c2fc89b91231 0x20ec04083c58502) (w 0xdda040c8570232 0xc4435543778b0e 0x6600c88608793 0xf2e42b85a910b9))) (q (q (w 0x5c200cc0810031 0x20ba040c4ed06b2 0x62405143d9803e 0xbe442480f9105e) (w 0xf6442081bb0032 0x11f445040198032 0x6659f801887b7 0xeca0ecc6c703b1)) (q (w 0x1eac0d743b380ea 0xe7c25f81850a5e 0xffc23587bd0f4a 0x2ad20c2c4f505e2) (w 0xf862fc83290976 0xe9c52b8aa50db1 0x3442e85ef0536 0x225c06a89030e96)))) (q (q (q (w 0x1b8c140811d0eae 0x21440f18d030eaa 0x210442b80150796 0x5606688490032) (w 0x218442080b1184d 0x215c65480150d8e 0xb7438c8a92802b 0x20743fe874d0fae)) (q (w 0xad419c81951046 0x12e42d486bf05b6 0x2c62fc828103be 0xb6e1fa845907c1) (w 0x2462060c0c110ad 0x217414081df1326 0x12e41d087330162 0x212400c88570182))) (q (q (w 0x116465d4015802a 0x30619483f50392 0x3040e4c0cd10a1 0x1f6c3a6889704e2) (w 0x17bc0ef87190fba 0xb76569833e8183 0x1a9c29a83df0c19 0x163c2c688c3106a)) (q (w 0x210c23e8ad305ba 0xa04048885d0182 0x20d445840c190ae 0x163c2c688c300ee) (w 0x30443042dd88fa 0x5600a88490032 0x2182060c4f10a55 0x1b1c364885d0162)))))) (q (q (q (q (q (w 0x215c4248019002a 0x2124006882f05d2 0x1f5c558826a802b 0x1d04411881d0e9a) (w 0x1da4147806f0676 0x17b435f81df02da 0xba037c5a9051a 0xf1442e402f8996)) (q (w 0xba400c885700de 0x10d4266886080df 0x17bc1d3832108f2 0x316a058c5a90536) (w 0x1334216867f0396 0xc8405880f110c2 0x29a41d382530a6e 0x81c0ff85ef04d6))) (q (q (w 0x1b8c3a58887045a 0x11e4588829b0eaa 0x21040f1828d0b52 0x2c600a806f10ae) (w 0x24a41cf85d50d65 0x13344268125022a 0x3cc430815b0d8e 0x5403784790162)) (q (w 0x2c404788608163 0x2102047c2e900de 0x9dc3b640b187b2 0xc7c01d8041006a) (w 0x16a414081df19c2 0x25e443040358bde 0x5404780b100de 0x1aec01a8c268077)))) (q (q (q (w 0xd2c42b840d0076 0x23c4178191002a 0x1ada00ac83b0032 0x218200cc5190c4e) (w 0x52c4384017802e 0xd60dd82cb02ee 0x210c10e82db0936 0x215c49d80eb0ec2)) (q (w 0x2ca4468403b8c5a 0x15da037c05508fa 0xe341c3859919c6 0x235c167844506a2) (w 0x13dc037818d0a3a 0x15423e868909ca 0x20ac17389c6811f 0x84c2cc89650a72))) (q (q (w 0xa5c1238251040e 0x1bbc5f2887100ea 0x17e43b080a500de 0x11f442886890c5a) (w 0xd7c173406f80aa 0x184c35c85870a72 0xa242fc89c700f6 0x207c3ca881d0fae)) (q (w 0x45635f885710b2 0x16642cd89250589 0x23c03788c3022a 0x1f7c3eb847d00aa) (w 0x205c40e8843040a 0xec25c88590756 0x2104479885107ea 0x5414486bf002e))))) (q (q (q (q (w 0x307a01dc8570bf2 0x1a0c386800b046a 0x9642c3850717fa 0x3bc09f81390202) (w 0xd628a803480df 0x23e16d859d0e1d 0x14c41e381810e1d 0x1bc01a808f0936)) (q (w 0x1d84421835b08b2 0x215c2fc893b01d6 0x25cc16c403590a2 0x13c42c385070d1e) (w 0xd6c2cc859d09ee 0x21441b082db011e 0xd941af850680df 0x210c1f283b30912))) (q (q (w 0x23cc01a84b900de 0x217461380171082 0x218400a88570076 0x29843338910806b) (w 0x1be30986b88077 0xa2435f85a70076 0x1a3427a83290bf2 0xec61386b48077)) (q (w 0x1d8201dc4f50d1a 0x1ea047c93b01d6 0xad440f879500de 0x12e442b86bf0b36) (w 0x3be61380cc80f7 0x210c10b808f00f6 0x5c42088f30076 0x5421b885710c2)))) (q (q (q (w 0x212401a868d09ea 0xd6424800d105e 0x1ad435984f705b9 0x210c01dc5870d8e) (w 0xc2c3aa88870412 0x215c006882f105a 0x21041868c8080f7 0x87c048885d00f6)) (q (w 0x5401a8849001a 0x230c2948018806b 0x10c4667802f084e 0x23cc0798bbd085e) (w 0x215c23c80171082 0x13200bc035002a 0x87c00cc82f07d2 0x5e00b8015009b))) (q (q (w 0x18342c783b912e9 0x266410983770a8a 0x157433d8321086a 0x215c1ad821d11fe) (w 0x1b1c42685df0122 0x11e42c381d9002a 0xec01a8017099a 0xc2c4168755110e)) (q (w 0x217442b884103d2 0xa203dc0170122 0xbdc07986fb022e 0x133400a847900f6) (w 0x87c00c8035002e 0x4ac2974015802a 0xdca00bc4f505e2 0x132c25f839f0b1a))))))) (q (q (q (q (q (q (w 0x214200bc46b002e 0x66080810705e2 0x1dac40e8b550151 0xa63608b1110ee) (w 0x215c00a88611076 0x9c201ac8411956 0xf34119874d1926 0x241c46787331046)) (q (w 0x16a4255816d10b2 0xa3436181df0bde 0x5441d884910c2 0x26e4071407b90ae) (w 0x217414081df0bf2 0x215c03d883b10c2 0x6ec180407b967e 0x9ac129808f854a))) (q (q (w 0x241c054c8230e9a 0xa040ef85f910b2 0x212400a88610956 0xd435d883b10ae) (w 0x1a0201acb3f00f6 0x1ee29b85390b0e 0x215c65480291081 0x6c3f84029802a)) (q (w 0x1f5413881b90ab6 0x199c63d87690e8e 0x2ddc34d83f71822 0x17e40ef82810d82) (w 0x241c0ef840d0152 0x215c14086c10bf2 0xa401a82e9002a 0x214200dc83b10c2)))) (q (q (q (w 0x1ae404d84e507c6 0x1f1414f86d88053 0x1f5439a889b053a 0x1da43b580d110e6) (w 0x16a41468465125a 0xd60f181970d86 0x324c08e81990e65 0x1d2414c8271079a)) (q (w 0x16a42f780090ffe 0x260ef82810d86 0x2174304830f0d51 0x54004825d045e) (w 0x8bc0b2801b10ae 0x6c42b80150012 0x2172004cca91082 0xb0c2c386b30a0e))) (q (q (w 0x35440a86bb0d86 0x1b8c4c980e28137 0x8bc42e830b0eaa 0xa04420809b006a) (w 0x54654885703be 0x18a2004c01b0012 0x30ac354860d15a6 0xd6316831110ae)) (q (w 0x9041ac823f0d71 0xef40578133070e 0x184c30c860d0786 0x18dc1038033078e) (w 0x1ffc02982330532 0xa043ee87d70e76 0x16a400a86c303be 0x80c2c388570bde))))) (q (q (q (q (w 0x9ec2a240538c5a 0xd6404781c3037e 0x31e429b807b0816 0x2cdc164820100a6) (w 0x17bc18881df054a 0x1a8c2c380eb10ae 0x102a029c62d0406 0x9740cf89150102)) (q (w 0x14c16486ad0402 0x3ac5698587054a 0x244c01a882f1086 0x2418888571092) (w 0xd600a86c30036 0x19dc40287370525 0xc41ad87130cf6 0x215c0ef88430b96))) (q (q (w 0xc637d86c30c5a 0x11ec57c82d50591 0x3e4356882f0062 0xc4400a8035062a) (w 0x2172018c01b0012 0xf24354825d0c12 0xc201ac311045e 0x6c0048035167e)) (q (w 0x9c40318c508063 0x22343b4874714ae 0x77c140831f02fa 0x17bc2d486c3032e) (w 0x5442b8031167e 0x26e418680568063 0x217407181df0502 0xc4117800910ae)))) (q (q (q (w 0x28a004cb3f0036 0x62408c831101f2 0x34424801f1082 0x5400d885705ea) (w 0x2104424815d0012 0x2400d801f001a 0x6e04b83f08013 0x232a004c0091075)) (q (w 0x2840a240318d82 0x4da029c16302c2 0x11d41ac838d0036 0x69c0d080768037) (w 0x3a406e800a80af 0x2f6451b88508103 0x26ec08d850f08aa 0x1b0c1ae8843079e))) (q (q (w 0x23c08d8944811f 0x179c63d408f9086 0x1dac40e84af093e 0xc2c14d887717ce) (w 0x25e360884110c6 0x25c0dd886117a6 0x215c00a800910c2 0x2860a583028137)) (q (w 0x3e40dd82c910e2 0xbe441788490312 0x215c43080970136 0xe0204dc009002a) (w 0xbcc0cf801b0b1a 0x20443780af0202 0xc1439782ab036e 0x16c36c818d0602)))))) (q (q (q (q (q (w 0x9c4634831f04a6 0xc3c02a857704d6 0x22243ad874b0ed6 0x161c3a7875510ee) (w 0x26c171882d0616 0x215c2f7884103d2 0x217414480150d86 0x88a00dc009043e)) (q (w 0xc3c138831f00b6 0x1d5443b874b0ed6 0xc5449a82e30616 0x17bc36182890036) (w 0x7a404d801510ba 0xc0a00dc8571082 0x28e3598679030e 0x187c054c19f0d55))) (q (q (w 0x28e362830f0146 0x13f430481d300ed 0x6a057c6c509f2 0x20bc04d80150146) (w 0x242a00dc841003e 0x24a051c311055e 0x316c219894f182a 0x3fc164820303ea)) (q (w 0x212418a80f90d5a 0x18b4051800d0312 0x2400d8311006a 0x2bc35a401b8136) (w 0x214401ac68d12fa 0x8bc1d88c051086 0xb8c416829b10ba 0xa2411240939082)))) (q (q (q (w 0x21443d0885d0137 0xa6c1d88c051086 0x24e420809305c6 0xa444b9898d109d) (w 0x10ac30f86550d6e 0x177c5fd86a7073e 0xe2c1da83210ab6 0x11ec2e3803506be)) (q (w 0xc6a051c53900aa 0x1adc10684e507f6 0x1a34428845d138a 0x1a9c441861f0d66) (w 0x2f7c07382fb0bbe 0x28c421859d17ae 0x1d3c3ef82050a72 0x7a461e8755110e))) (q (q (w 0x8bc071885d045e 0x2104049884910ba 0x24c36189ae8127 0xb8c61e88770ed6) (w 0x24e42081e9032e 0x6c049809710c1 0x20bc42b80150012 0x1ad200fc841003e)) (q (w 0x5fc0c180b50cee 0xb0443882bb01be 0x171c127824d12e6 0x24e00482f700aa) (w 0x135c44183ed0625 0xc345e940978d4e 0x404423850a8147 0xf1c272845511ce))))) (q (q (q (q (w 0xd9435b80a5026a 0x1cc03a86230362 0x18cc1fc82c110e2 0x171c02a868705ee) (w 0x43443840af895a 0x15417b8093049a 0xe22049c0090b8e 0x7a06ec38f075e)) (q (w 0x2402680090146 0x84c2a583088147 0xa9c0f78141049a 0x65c05b86ef00d6) (w 0x2bc42e40df85ee 0x202c4c58134815f 0x2e542a584750612 0x2bc14889730126))) (q (q (w 0x21742e380df05ee 0x208c39182a500aa 0x218442b85f90062 0x540cb80090146) (w 0x38c5e9801f0036 0x24e00f800910ba 0xc240d880ab0269 0x21c42a5807300ea)) (q (w 0xbdc319824f07f2 0xa9442e85c700aa 0x239c190837e80e7 0x25cc3288b9501ba) (w 0x171c02a82f700e6 0x29044b140ab90ba 0x2ac2c38507042e 0x7c20680df0126)))) (q (q (q (w 0x1b0442e85c700aa 0x1b9441187230966 0xc441087cf103a 0x2443085f90036) (w 0x24e00a88570146 0x2c2798589111d 0x281c4a3832d00e6 0x1d4c4b98cd7163a)) (q (w 0x1fbc5ca8bbd0362 0x212447780f3112a 0x5442e85c70126 0x7c17b80a30036) (w 0x8a2039c00900aa 0x238c0eb832f0d26 0x14e42cd88450aaa 0x13944b140938bde))) (q (q (w 0x24c2c382170d6a 0x1e543e782cd05a2 0x207c41087df0fae 0xc44838817103a) (w 0x2420688610d9a 0x18b4051801f0036 0x5436188570bde 0x257a049c0730512)) (q (w 0xb1c03d8031039a 0x2bcc15288610642 0x24c42480f3177a 0x215c17b80730bde) (w 0x7c00d8009002a 0xcd42ad40738146 0x18e031806704c6 0x94c0eb820d0ded)))))))) (q (q (q (q (q (q (q (w 0x2e41848ad10daa 0x5840b18141018a 0x18e3bb853900c6 0x18c2c385070051) (w 0x1c8c3e786d90dea 0x207c41082870fae 0x12cc48383c11046 0x212436085f90062)) (q (w 0xbe4430818905d6 0xd840cb885d105e 0x218417589068053 0x17bc3618289105e) (w 0x5442b80730052 0x2902014c0a30036 0x26dc45285870a0e 0x1f5c360819708c6))) (q (q (w 0xc441087cf103a 0xdac2ad40638bf2 0x11540e688190aae 0xa9443282c700f6) (w 0x18c42480f3177a 0x1f5c421885d05ee 0x21842fc8031103a 0x1554011815080c7)) (q (w 0xb8429c859d17ae 0x206459d83d109ca 0x18c417896707d2 0x208437487d70f9e) (w 0xc42598823103a 0x210c43086c10bf2 0x2d4a011c19710ba 0x8744218861079e)))) (q (q (q (w 0x17bc36182890c5a 0x215c05180290046 0x7c00d80150012 0x13b42c6853c8013) (w 0x3dc00540158b0e 0x1a0434684808037 0x8e3468356803f 0x1b5a00dc0e50035)) (q (w 0x3ec1a140298212 0x27c00140638382 0x19e2a980088007 0x2427582a50de1) (w 0x1ee62e868080e7 0x24e00482a50592 0xd1c283858d0c1d 0x7dc1ca856b0a22))) (q (q (w 0x242c384eb180e 0x16434783d4813f 0x242c384eb09aa 0x164c378835a8147) (w 0x2427581f7013e 0x3e403d82c6813f 0x1ed41ad407b8012 0x144401886f10bbe)) (q (w 0x1da426a85071126 0x13ac25980bd0486 0x2ae00481890b0e 0x1dac051822710b9) (w 0x484039871106b6 0x1040c882c7016e 0x1ec05587b71086 0x27c41d84eb0b0e))))) (q (q (q (q (w 0x2142051c0090312 0x223423086bb002e 0x10405181cd116e 0x2ac3db80191086) (w 0x44140807b0322 0x62404f883b05fa 0x13ac17588410b0e 0x1a6200bc0090232)) (q (w 0x1bc4340835b0806 0x13ac26a85070a22 0x218203dc0090b0e 0x23141634017802e) (w 0x260417b81f70f86 0x2407984eb180e 0xd6c43a800a813f 0x144433f82a9054e))) (q (q (w 0x1354283807b06fa 0x1ee004858709d6 0x28e00480f30ebd 0x233c25981bb0125) (w 0x15842884093879e 0xd6c055c58d02e2 0x12f41c986fb1306 0x28c2c3809f09d6)) (q (w 0x24079815b08f2 0x13dc0e1839a815f 0x18dc30986b90286 0x17cc140881f0f2a) (w 0xa94340840300e6 0x2e600484eb0b0e 0x64c09280ab1305 0x13ac039835b0172)))) (q (q (q (w 0x17cc0518587013e 0x2405780f302b6 0x4442e8a770126 0x1ec05188431076) (w 0x20bc079809f0b0e 0x2400b84eb1082 0x15b40b88982802f 0x218203dc00909d6)) (q (w 0x17140044017802e 0x2ae1a080088127 0x22057c33d0011 0x181400440b983ee) (w 0x3762e18008818b 0x2206fc5470011 0x15bc00440e38a92 0x39e2b6800881cb))) (q (q (w 0x2207bc5690011 0xd2400440fb8ace 0x41e2b1800881ff 0x22084c5650011) (w 0x157c004410d868e 0x45e3058008822b 0x2208dc067066d 0x7cc004411d8b82)) (q (w 0x4ae0fd8008824b 0x22099c1f10011 0x180c00441358ad6 0x4fe47280088273) (w 0x220a1c9810011 0x1f44004414590ce 0x576535800882a3 0x220b0ca910011)))))) (q (q (q (q (q (w 0x2bd4004416594fa 0x5f64cf800882db 0x220c0cbb30011 0x25bc004418397a2) (w 0x6665ea8008830f 0x220d0cbff0011 0x19c63941b197ea 0x6e66458008836f)) (q (w 0x220dfc9830011 0xde400441c1992a 0x74e4e480088397 0x220ebc8130011) (w 0x254400441d9915e 0x78e45e800883bf 0x220f4c8f90011 0x306400441ef99aa))) (q (q (w 0x7ce47e800883e3 0x22012c0250011 0x2e8c00441f59632 0x7ee573800883ef) (w 0x220f2c1e50011 0x135400441ff8cda 0x80e63880088403 0x22104c5d70011)) (q (w 0x154400442178b26 0x88e2db8008843b 0x22113c5970011 0x13ac00442298bb6) (w 0x8fe1ca8008846b 0x22120c62b0011 0x16e40044247980e 0x93e5808008849b)))) (q (q (q (w 0x22128c3d70011 0x17400442598826 0x98e4b8800880bb 0x22135c4670011) (w 0x7b400441f983f2 0x9c638f800883db 0x22136c26d0011 0x1f0c00441c5838a)) (q (w 0xa1e1f7800884ef 0x22149c4210011 0x44c00441fd83fa 0xa6642d80088227) (w 0x2214ec7f70011 0x20f400440218042 0xaee5d28008853f 0x22160c7b50011))) (q (q (w 0x83c00442c38e7e 0xb164938008841f 0x2213cc2790011 0x2e8400442c79296) (w 0x86610c80088597 0x22166c93d0011 0x6a400442cf8cd2 0xb4632e80088353)) (q (w 0x2207ec06701f9 0x2bc400442d59812 0xb6e44c800885b3 0x2216ec7b30011) (w 0x32400442e1931e 0x32e06580088193 0x22173c9430011 0xd3c00442eb8a0a))))) (q (q (q (q (w 0xbce21c800885e3 0x22033c06700fd 0x136400440118022 0xbd62ca800880ff) (w 0x2209ec13d0011 0x1054004425584aa 0x6ae0d5800885f3 0x2204ac0950011)) (q (w 0x6f4004405980b2 0xbee1e98008837b 0x220b4c1690011 0x2a64004416b82d6) (w 0x2603280088603 0x19607f812b0269 0x4ae03b84f70d71 0x183a185c2dd0015))) (q (q (w 0x8fc09a85d5021a 0x1262189c247046a 0x2c240814d09f2 0x53662d81b50746) (w 0xc6e2c683ad0029 0x2172194c3d9002d 0x1a54194432f81ba 0xcd615680a08653)) (q (w 0x24c2004c6c50011 0x10043d782c3005a 0x85c16080ab02ba 0x1004204830a805b) (w 0x8fc0ff8139037e 0x8d412381430172 0x49e3618126842f 0x1004093815d0909)))) (q (q (q (w 0x62437882c310a2 0x20ec020885d050a 0xb410b88430012 0x20bc2c382351082) (w 0x89a016c32910c2 0x50c2008c5b02ba 0xb2093c235048e 0x7141cf402d87b2)) (q (w 0x16611a820100b2 0x8d428d8ab70a21 0x85e67586f0838b 0x89e27884bf0a5d) (w 0x223c16381cb0015 0x43419642c18802 0x1a0c10b835a8617 0x144401680cb0286))) (q (q (w 0xc6435c40cb846a 0x32c02c82c108f6 0x8d428382010a22 0xe9202cc587005a) (w 0x50c06583130266 0x32e2c38235048e 0x17cc0ed82ef001d 0x32ac430885d1076)) (q (w 0x5c15780590196 0xddc10e8014802f 0x32e10a824080b3 0x9340f68901073d) (w 0xb4055847b043a 0xc940e24143802e 0x89c0d541c58a36 0x85607882f483db))))))) (q (q (q (q (q (q (w 0xe7a0e2c2350389 0x5963568165022e 0x5c611a813902e1 0xb7410bc2f50015) (w 0x100426284090586 0x90601680f3046a 0x100c0f1811700f5 0x6fc079843316a2)) (q (w 0x27c0b885870482 0xb040d5407b805a 0x85449842418d8e 0xb420084c50586) (w 0xb2a10ac587002e 0x49c11f82c3055a 0x49e00b815d0b0e 0x205448e80b7088d))) (q (q (w 0x210c01689050d86 0x20ec14282e50022 0x2442e8215024e 0xb0600b81431082) (w 0x1dac05f831d05bd 0xb941308815032e 0x1ab435d830f050a 0xd6c0b888830d4e)) (q (w 0x49c41d80110582 0x2442e821502ba 0x5c0a188411086 0x1ec0b88882824f) (w 0x28c04f807306b6 0x902039c017005a 0x1cc09384790b0e 0x5e00b802d046a)))) (q (q (q (w 0x8741ac86610445 0x5e2016c579046a 0x1ce03680770292 0x261a03dc2ad0585) (w 0x163c065409f8be6 0x1ddc08d40a38b0e 0x84c04681308197 0x2c0bc81770266)) (q (w 0x91c11a888f029e 0x2c1528bf0811b 0x5c13682770426 0x9e4203837a8237) (w 0x141c100853c824f 0x93a098c587046a 0x21e41bd41438d8a 0x8d4152805d0016))) (q (q (w 0x5e61758587002e 0x14441a88a411649 0x10c2c382350a0e 0x20fc634801c8427) (w 0x7636084ab08fe 0x115c00e821310b9 0x214c3d88769043a 0x212442088630d82)) (q (w 0x2141764213802e 0x6dc0b482071076 0x214c3b4821310a2 0x20bc43086c106c2) (w 0x210400b8849001a 0x24e4288408590c6 0x141c10081310e16 0x741e8885d0df2))))) (q (q (q (q (w 0x214c3b4875d0f96 0x214421846316fa 0x210443180430536 0x342c384ab046a) (w 0x218436080171092 0x3ac0dd8126803b 0x161c11a8681002e 0x214422b8066810b)) (q (w 0x21448385df005a 0xa0459f88610d82 0x34417811b1076 0x231c1b080171092) (w 0x2172033c01d0432 0x12ac2cc820110be 0x3ea093c0171092 0x1da42ef8a150642))) (q (q (w 0x49c0428261120e 0xa94033884308c6 0x46c41d8b3f0502 0x34360882f003a) (w 0x212411a88610956 0xeec0fa401d802e 0x19e00b82350452 0x1e2c0b5807b0015)) (q (w 0x1ee11a81f90af2 0xdfa033c0670d59 0xc8424d8c3d116a 0x8fc0c186ad039a) (w 0x234039411b846a 0x15c08d815d04ba 0x7e403d885107b2 0x161c42482350146)))) (q (q (q (w 0xc3c12680171082 0xc6c0cf4073803a 0x23600e82350d5a 0xc0c18282ab077d) (w 0x2340ae8139029e 0x7411a830f00e6 0x122a039c21d0b0e 0x1ec42883f508ae)) (q (w 0x212403984ad1082 0x24dc3c1407b802e 0xb41118851039a 0x5c424807301aa) (w 0x210403d883b05ca 0x8242028324805b 0x5746028851036e 0x1ec41d82e5005a))) (q (q (w 0x7400b884900e6 0xd84420829b0b0e 0xd6420281c4805b 0x3a40ba4073843a) (w 0x7fc0eb80570056 0x53c44782cb07b2 0xc3c033815d04ba 0x161c00e8017046a)) (q (w 0x28c123802d1082 0xac431809a8057 0x217414d80171092 0x74420802d0012) (w 0xc3c15d80a88057 0x2d5401c825680cf 0x1d2c3b58a9d0466 0x76c3aa88770dc6)))))) (q (q (q (q (q (w 0x19c35d828d1146 0x210c2d682e50536 0x74016800910ba 0x184420802b1076) (w 0x2174015883b05ca 0x210401688430012 0xae00e80171092 0x5c10f89a71901)) (q (w 0x5e2016c02b055e 0xc44006882f01d6 0xac00e80171092 0x74186802c8073) (w 0x123c1aa402d8056 0x2dc22b89ac80c3 0x78c13c8851026a 0x21fc0b2840900e6))) (q (q (w 0x217436182610ed2 0x212425682350286 0xb441d8281167e 0x231c1618061043a) (w 0x9342c3802b0432 0xc3400b8039003a 0x2172015c02b003a 0x210c004846308e2)) (q (w 0x2cfc0cb82810056 0xe4256802d1076 0x2600b8849003a 0x21200ec6130255) (w 0x4cc0be402b854a 0xe608b8828805b 0x1b9c030c4c102b9 0x70c09e4073823e)))) (q (q (q (w 0x1642c1858d002a 0x14ba02cc6c702e2 0x88a03dc4f1064e 0x17cc307800f039a) (w 0x246442e884110c6 0x241ce839910c2 0x102430781f2810b 0x212046c39d0732)) (q (w 0x2344208863018e 0x21742c38235043a 0x212443080091232 0x1f418f4085802e) (w 0x7d43b487fd0b32 0x17cc144860f10a6 0x217411a884110c6 0x34430891914ee))) (q (q (w 0xe741cc80171092 0xac00480851086 0x5c424800d105e 0x210443180c680fb) (w 0x16640378636811b 0x183c40f81f50f2a 0x12e42f98289056a 0xe74278808500fa)) (q (w 0x21742c382350732 0x246453b80171092 0x21a037c8610012 0x1c940518079003a) (w 0x1ff40ed831f1076 0xa24429800f0ed2 0x161c42088630be6 0x218448c8a7710ba))))) (q (q (q (q (w 0x2400b8849001a 0x74015882e803b 0x7600b8849001a 0x9dc0e18c030bb9) (w 0x68c340800b0166 0x8643038015118e 0x20bc2c38235043a 0x34430801d011a)) (q (w 0x246442e80171092 0x1bc1cf858d0012 0x2e45f881d6802b 0xae00b8235048e) (w 0x16b414781e10c6d 0xa242f9883b167e 0x207c3ca88230ee2 0x7425c885d056a))) (q (q (w 0x246453b80171092 0xe7c2e688610012 0x1be00a884300de 0xbdc01582bd059d) (w 0x20bc00a806f17a6 0x2174430801d011a 0x212400680091232 0xcc54a4015802e)) (q (w 0x2cfc1c7813500a2 0x6a405783df1076 0x20bc11a821d08fa 0xad4411873b0512) (w 0x12e442e800d011a 0x29dc00b8849003a 0x5443080091232 0x116413a872a802b)))) (q (q (q (w 0x214434885d10d12 0x1fe427284f50c36 0x18dc36f86130d72 0x20ec59f85ad051e) (w 0xa94340802b07e6 0x17cc4178587046a 0x205c102881d0512 0x207c3ca88230ee2)) (q (w 0x2174006808d056a 0x5c424801d0972 0x2184004891914ee 0xec006c0151086) (w 0x161c07640158012 0x76004800d0d8e 0xe7c0fa824700b1 0x2c400a801d02ba))) (q (q (w 0x1b1c01c8017046a 0x1b1c0398009001a 0x1da004c009001a 0x3623e8aa909de) (w 0x63b487330001 0x5635480610d55 0xa4c21984030595 0xb1400d84c90156)) (q (w 0x6e2018278802f 0x24d40ec82630599 0x7608e80ab08f6 0x11dc25e80f90405) (w 0x82c0818c3e8057 0xee00481db05ca 0xe42028c0b90531 0x2832023c0470196))))))))) (q (q (q (q (q (q (q (q (w 0x6e4170868d08da 0x9c0a8405987fe 0xb84346888303a6 0x9e05583ff0372) (w 0x3ea030c35301f9 0x392037c1f50776 0xc2a03ec2d5037e 0x111c6258431091a)) (q (w 0x4cc08940858d1a 0x2360c78aa2810f 0x2c9204dc47903d9 0x287451140a389d2) (w 0x1a34239852f076e 0x1a4c0f540a989ea 0xd144e68b0d0d22 0xfd41a985f30972))) (q (q (w 0x28a059c00908b2 0x129425b8205072e 0x10c5af89fd0e9e 0x32e1fa80d50536) (w 0x2a2074c4bf0931 0x3e405640a9904e 0x6c0848432815b 0x3e418a82c90d5a)) (q (w 0x5340df40fb8622 0x3e40ef80e501fe 0x2b615280ac8207 0x29c407281cd0ea1) (w 0x4261b0811d0156 0x10ca08dc47703ed 0x24c072411f8992 0x1b140b041278156)))) (q (q (q (w 0x4c643e87048257 0x454200801f0745 0xcbc0fe8103073e 0x43405880f90172) (w 0x2540a8839e803f 0x47a081c68d07fe 0xd7c00b802504e2 0x2ac170811d04c6)) (q (w 0x45600480b101f2 0x7c03e81b51241 0x3e405c81fd01ba 0x7e08a862d0162) (w 0x73c0ee80031735 0x1dac44689f10e22 0xa041a580bd0082 0x210c00f883b1966))) (q (q (w 0x66c20682af022a 0x2c407d88610d82 0x142001c0090312 0x5e058801701be) (w 0x1db424f879511c5 0x441a580bd0116 0xa2436080171076 0x2184001885d0be6)) (q (w 0x240c480b101f6 0x17cc2d081c6802f 0x5c430885d1086 0x62405880fb0006) (w 0x422001c00907d2 0x21a42ef85eb0bfa 0x1cd43e78031092a 0x1da43b5876f1126))))) (q (q (q (q (w 0x220c43086c1017a 0x9400882710866 0xd7c428804d1076 0xbcc131858105c2) (w 0x66c058862d023a 0x24055800307d2 0x5742c087ae802f 0x2c405c8127058a)) (q (w 0xbf459b401f8156 0x179447140258162 0x942c081b310f6 0x7c41d801115b2) (w 0x2144430812310d2 0x1f3c02c836710d6 0x1dbc44987110f2a 0x327c3b4876b0eda))) (q (q (w 0x5c42e82890d86 0xc1f4819b0162 0x1cd414140038012 0x1b0405e89f10ed6) (w 0x2402082810336 0x2c4362829e802f 0xc5c2ba899a803f 0x1db439a87850f2a)) (q (w 0x7c42e8c9f0ed6 0x20ec140801710c2 0xfa40018843009a 0x94412140038012) (w 0x160424d80e3024a 0x214401382e10372 0x11a405883e91086 0x26a4417800308be)))) (q (q (q (w 0x18c25386628007 0x36c3508ad90c2a 0x1e5409186370326 0x214400888930e22) (w 0x17cc3b4876b0eda 0x125c081883b028e 0x46c42e8a770322 0x954015829d08ee)) (q (w 0xfa40c480030162 0x184c15040178012 0x55417f86b700fe 0x309c164843301fe) (w 0xc27880e9097e 0x21740fe807d0802 0x2c441d80b9065e 0x5fc0d7401f8012))) (q (q (w 0x4d421482270f56 0x7c2c080f901c6 0x100427884bf01d2 0xcbc0fe801900fa) (w 0x624058883b0172 0xc613885d07d2 0x21441a9863517ba 0x210c001835d104e)) (q (w 0x1b4a00fc009002e 0x1dac37a87110246 0x27c418f803d006e 0xb2410681bb0322) (w 0x20ec05c801916d6 0x21441f481890162 0xa24001835d104e 0x210c00f85a10d7e)))))) (q (q (q (q (q (w 0x21445ee8009002e 0x210c001835d104e 0x1b5a00cc009002e 0x48c0468129006e) (w 0x64418f876b0e22 0x2dc2c080f90366 0x7c14486bf0032 0xd74421882710a2)) (q (w 0xc05883e9002e 0x7ec21840178012 0x5e00b882e8033 0x29dc24b849b090d) (w 0x954015820310ba 0xfa442884611086 0x115405882b70206 0x7e0018189002e))) (q (q (w 0x210c012c46110a1 0x21746138255030a 0x41409040278006 0x18541c3887b0066) (w 0xf741f58637078e 0x20ec5ec859906be 0x46c0a282f30372 0x2dc22a840d0156)) (q (w 0x1cd438885810366 0x36c3b687950ed6 0x129c00185f30326 0xc7c3b48893056a) (w 0x1afc144819107d2 0x7c07c8017004e 0x9200fc0090162 0x7c1ae8843104e)))) (q (q (q (w 0x20bc00480170006 0x21843638978802f 0x26a400180170162 0x2a00bc1190007) (w 0xdb41d18301010e 0x1a341ff846f0396 0x24001801d06ba 0x79c43e80d8803f)) (q (w 0x81443989d3110a 0x31ec38387670ed2 0x10c50282e3019e 0xcc400b86c116ee) (w 0x4c444240258d82 0x8143ac89d3004f 0xd4c01288171046 0xb8c197801f10a2))) (q (q (w 0x210441d88430086 0x5c42e840d003a 0x241a00ec0030012 0x1f424189cb115a) (w 0x75468282f10dba 0xac406880bf039a 0x218c1e08877110a 0x210441d832f0536)) (q (w 0x7642e86c1003a 0x7c08683850659 0x2f6422384310d1a 0xd74421845d10a2) (w 0x115441d832f04d6 0x1a54206885d003a 0x21200ec0090006 0x10344288bd908de))))) (q (q (q (q (w 0xa6c15c401f8006 0x7600e88410022 0x218c44288770781 0x2dc49a86c11082) (w 0x18200ec003003a 0x3f2012c009079e 0x2d5c3bb876b0f0a 0x178c2f88bcf0f1e)) (q (w 0x241e785a10d7a 0x4c04186d28057 0x30f459c86f510fa 0x1d643c28c690566) (w 0x207410287df0ee2 0x281401588171046 0x16841e7829b0086 0x117400483530d7a))) (q (q (w 0x17cc14489c68027 0x4c42887270057 0x218c42185a1079e 0x1af4206883b04d6) (w 0x240018841003a 0xde38180088027 0x4e420801d0026 0x7643180bb1109)) (q (w 0x8417b88c505cd 0x24001885d04ee 0x20ec47482ce807b 0x78a020c00301e6) (w 0x6ec056804d8142 0x11744344051854a 0x210c151801f06e2 0x99c0ec816306ba)))) (q (q (q (w 0x21742ef85eb0bfa 0x1f3c1b38031045a 0x1d6c38e88930e6a 0x1d9c3b4876b0ede) (w 0x14413084b3032e 0xa0417486870416 0x3cc36080410022 0xc00486950026)) (q (w 0xc23d82028027 0x1c414a8096803f 0x1acc35b868d09fe 0x177404c832f04b6) (w 0x135c06f861f04b2 0x4ac06282f91106 0x4c430885d045e 0x21cc01382b08063))) (q (q (w 0x10c3b38769040a 0x572013c0170536 0xc3c3568177029e 0x24d4144831f031a) (w 0x210443180270006 0x21441a9845d0d86 0x7c4218861120a 0x4c2068c6f126a)) (q (w 0x7e00180090062 0x2f642c8868d058d 0x9e001840d10a2 0x1ddc013845d0049) (w 0x17d424d84a10f1e 0x18ec3f6808f0c2a 0x1dbc3c287950f9e 0x16841e7876b0eda))))))) (q (q (q (q (q (q (w 0x9ac431884304c2 0xa24361840d1076 0x2400f81970062 0x33fc3b540258006) (w 0x7c012846503b6 0x7e00488410062 0xc5415382a9042d 0xc00f80f301f6)) (q (w 0x2182012c01310c2 0xbdc16c40138026 0x79435282f4804f 0x320413b82e7118e) (w 0x3cc157883b11d2 0x5c0018013003e 0x1cd435d88c08063 0x734441822d0576))) (q (q (w 0xc34164801b02da 0xa04174820b054a 0x4c0cb80310022 0x2400f80f3004a) (w 0x6fc56440138006 0x56c23c82f10226 0xa1a00dc0030026 0x6ac04d84f1035a)) (q (w 0x4c26680910d8e 0x6ac01c84010006 0x11e4013401f8d8e 0x9600180f30026) (w 0x86c03a81571805 0x8f462b402795ae 0x22cc30f8069034a 0x6c0d082cb037e)))) (q (q (q (w 0xb546138479065e 0xc009815b10ba 0x32cc140826e8037 0x954421801b1076) (w 0x24009884110ba 0xe7c122800a8037 0xea404a81cb02b2 0xc6001801308f2)) (q (w 0x2b5c11c823b0fdd 0x3dc0e080e7037e 0x19ec009815b08f2 0x29c21a40398006) (w 0x4c0ad8479037e 0x202c60140598006 0xe402c8ad7046e 0x209c23c82111186))) (q (q (w 0x19ec009826b06ba 0xe600480030cfe 0x5642ec818d0699 0x704053804911ae) (w 0x7bc62d849b097a 0x11e416580310072 0xa2435f862d02b6 0xd7441388630be6)) (q (w 0x6c381883b04d6 0xc009884110c2 0x34143be40318012 0x7446b887701a2) (w 0x22cc1d4849b11b2 0x17cc018809d0806 0x4c23c88630512 0x218400d86bf1082))))) (q (q (q (q (w 0xfc169401b8006 0x1f7c371857d0af6 0x2214105874f0eaa 0x209c42883530086) (w 0x217412a884306ba 0xb6a018c0090026 0x14ac461812f0c9e 0x3dc25f84f1044e)) (q (w 0x11e419782cb0226 0x3c407083011332 0xc42e8013184e 0x210443180308073) (w 0xe4659883b016e 0x217412a88430036 0x24d400e80090026 0x2104430801b016e))) (q (q (w 0x4c00f401b8006 0xe7c15f800a803b 0x56c23c80950396 0x78c07980250026) (w 0xc004801d0036 0xc615f81be803f 0x19ec0e080e703de 0x9423c81e3003e)) (q (w 0x3cc0ad885d05aa 0x24009801d0036 0x2da422240398006 0x103c272810116ce) (w 0x4459f82ff0d6e 0x104012820b0d0e 0x209c4288353184e 0x187c12a884306ba)))) (q (q (q (w 0x19d4459802f0492 0xe420182a90032 0x3cc0ad82d508f2 0x2174009801d0036) (w 0x9ca024c0030012 0xb240838655162e 0x19d430f82490092 0x22cc00c8431005e)) (q (w 0xb5401c82a90806 0x9423c8c2710ba 0x7400d80f302b6 0x2a00cc0030026) (w 0x72c00f860f004e 0x4c0ad8479012a 0x6415280510c5a 0x6c0f180f3004a))) (q (q (w 0x7e0018009003a 0x134c1e3804b070d 0x126c2128065119e 0x4c23c81ef18b6) (w 0x6c0208011004a 0x218400c86bf0c5a 0xffc1af867b003a 0x39a017c0090006)) (q (w 0x94009815b0062 0x7400d81e301e6 0x2400f802f0cf6 0x9c02c40318006) (w 0x78c00f802f0062 0x144316801302b6 0x3cc0128019054a 0xc004801d0036)))))) (q (q (q (q (q (w 0xc7c54e81d0803f 0x64c41187710e76 0x14400f809d1166 0x82c00c86bf0be6) (w 0x10459f80110502 0x74430801b004a 0x24001801308f2 0xd7a009c8490023)) (q (w 0x11f4244852b09ea 0xc00486c907ca 0x25cc00282d08033 0xc36483b30032) (w 0x13e420284988033 0xfc40c0806c8037 0xc0bb817b034e 0x4cc19a8cd2803b))) (q (q (w 0x37c049818701ee 0x963438008803f 0x4a013c0d50025 0x5c085402f8972) (w 0xe62d080088063 0x22020c3530011 0xd7400440498416 0x1462d180088097)) (q (w 0x2202cc5730011 0x15fc00440618af6 0x19609d800280c7 0x4a034c1370005) (w 0x1074009406d882e 0x1d620c801280e3 0x4a03ec0d70025 0x34c009407f8186)))) (q (q (q (w 0x11600b80448107 0x4a02ac0550005 0x118c009408588b2 0x22e2558012810f) (w 0xa046c4570025 0x15f4004408f821e 0x25e1068008812b 0xa04cc12d0005)) (q (w 0xfd4009409b8222 0x2862518012813b 0x4a053c49d0025 0x12b400940ab896a) (w 0x2c62548012815b 0x2205dc5410011 0xc8c00940bd8a7e 0x30e4748002817f))) (q (q (w 0xa067c8e70005 0x1b8400940d1827e 0x3564ec800881a7 0xa06bc4510025) (w 0x2aec00940d98fea 0x3765ca800281b7 0x22070ca490025 0x6c2074c0130656)) (q (w 0x2fe400440f18022 0x3e6619801281e7 0xa07dcc3b0025 0x2fc400140fd8dde) (w 0x40e00b872481ff 0x4a082caa90005 0x4a083c009195e 0x32cc004410996fa))))) (q (q (q (q (w 0x4360f480028217 0x4a044c0170111 0x330c009410f964a 0x1ae03580128223) (w 0x22089c0171995 0x5c1b1411584de 0x4661328008802f 0x2208dc47f0025)) (q (w 0x152c004411f86be 0x48e58780088243 0xa092c6330005 0x11f4001405d80ba) (w 0x4a621e8012824f 0x4a096c4730005 0x9dc001412f8fd6 0x4d653980028263))) (q (q (w 0x8600180210011 0xa09bcd070025 0x230c0014139841e 0x4f614580128277) (w 0xa09fc2210005 0x301400940a5814a 0x51611280128287 0x4a0a3c3330025)) (q (w 0xb5c009414d90a6 0x31e063801282a3 0x288a0abc93b0005 0x441aa41598022) (w 0x2601f800882b7 0xbea01fc0eb0005 0x13c00140eb8022 0x5861ed8002809f)))) (q (q (q (w 0x75a0b1c37f0025 0x9f400141658022 0x5ae1d9800282d3 0xa04fc09f0025) (w 0x15c00140818102 0xb6008802c80af 0x4a006c00d0005 0x440374047808e)) (q (w 0x1be05180128023 0x4a001c0a90005 0x32c00940a38166 0x2a601782b48027) (w 0x534125875d01b1 0x113404c809b12e6 0x6f41cf840509f2 0xa6c431804303e2))) (q (q (w 0x33c02a868d1082 0x25c00b4099886e 0x1be437a870b0da6 0x5343ae87cb07a2) (w 0x1f4084829b0086 0x22c43180870236 0x5e42188410d82 0x59c05a409b886e)) (q (w 0x1a41e08335055a 0x274c047840710ee 0x210404c81cd0596 0x33c02a86c110c6) (w 0x49204cc09b086e 0x37404789730596 0x10dc02a80cf00ca 0x217404c8437002e)))))))) (q (q (q (q (q (w 0x17f463d4017865e 0x2d6c34e86a10d22 0x22143b48877103a 0x1b044318841184a) (w 0x7e449840658116 0x4840a783090cfa 0x40404b886e811f 0x13ec4bb818b0da6)) (q (w 0x25cc18f80570292 0x23c125827f0522 0x218c42081f1073e 0x58a02bc1bd00aa) (w 0x21dc44b881d008e 0x15c0e689d30eae 0xd840a687690eba 0x1f404586c110c6))) (q (q (w 0x2104032807f004e 0x1a4430b404790a2 0x25c3fc880700c6 0xf4401486df0176) (w 0x1f843d887cb0882 0x10c4218041029a 0x22c360829b10c6 0x274420806500fa)) (q (w 0x5c4288047011a 0x21741978065016e 0x76c1408000802f 0x1243608841029a) (w 0x218443180171076 0x1d640a886d88003 0x27c3b4882318d2 0x210414d8863029a)))) (q (q (q (w 0x600088610d82 0x1e9403d83b7073d 0x2174613812d09ea 0x53c184401782ae) (w 0x19e40cc827b05aa 0xc22023c6b50d6e 0x19e413d82cb0296 0x11e35a86b7008e)) (q (w 0x1ad4003813301e1 0x1e08384e5008e 0xcbc613801710a2 0x1ec442e80191086) (w 0x11e4318841029a 0x2614428818d0005 0x1a4c05f881d010a 0x35c069887701c2))) (q (q (w 0x11c0138129005e 0xa6c431814d0ed2 0x12c61388611082 0xe42e80191086) (w 0x1ca4088813701a9 0xa6c431804310e6 0x2c240a840479082 0x1bc0f587c1017a)) (q (w 0x1a5c02387b1020e 0x218c02180ab0142 0x21404e88410536 0x24bc44e40478082) (w 0x73419080bf01ca 0x224c61e815100da 0xa6c431887310fe 0x1ec400340579082))))) (q (q (q (q (w 0x274042804700ae 0xcbc613801710a2 0x1e42e80191086 0xe141cf89730191) (w 0x4b434687a502d2 0x1d5c44b812f10a2 0x1c0138129005e 0x6402588430006)) (q (w 0x309c4308841065e 0x47a001c85d0002 0xf94093838d019a 0xec2cc81230066) (w 0xc41d8281022a 0x44208c2710ba 0x1dc27b83748007 0x1a404080e30422))) (q (q (w 0x21bc02a81270202 0x1e401c80591086 0x22408181130c72 0x1d743fe81cd063e) (w 0x53441d800f0ed2 0x55c01b82890be6 0x400180c70d7e 0x6431884110c2)) (q (w 0xb2c1c1823d0149 0x61c02a897f0caa 0x5bc075861f05e2 0x314354812b033e) (w 0xe197822f10ba 0x50412f867d0611 0x25f4075802d0022 0x1c84346803500d6)))) (q (q (w 0x50c0cb875710a2 0xcbc00180270252 0x244420829b10c6 0x8bc42e80c50256) (w 0x8c0ad40038002 0x50c09a875310a2 0x166408581230066 0x1b8c116822b00ce)) (q (w 0x228c0ed82810eaa 0x244001883b0092 0x218c42e822f0256 0xe00088410536) (w 0x1ab40ae814f0035 0x7861e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2064564),(1,1474672),(2,132507057758304),(3,139102986625052),(4,1333122669205594129),(6,8560194581490151178336),(9,262472305795190178005935104029),(10,140754468438112),(11,118205016965148),(14,326707630152094281000842775073272195981340),(15,8707921659216876871708),(16,132503299235973),(18,119),(19,3557007381),(20,391831860822540292),(21,4722929494952453570640),(23,8389369885),(24,152837887811602),(27,7583735849),(28,7584161865),(30,99517144924272),(31,12147925020),(32,5839069255),(33,974901),(34,1188989885118226436),(36,335911),(37,1638599),(38,846776247694696476),(39,7969957311329196048529),(40,7584161833),(41,85844137570676889480306700),(42,13490266249),(46,103366241173637),(48,13208400238713250562086),(51,17181941788),(54,1531274456747098180),(56,1531274456344330260),(57,140754468380768),(58,1531274456747098132),(64,10872856604),(65,1946329093),(66,5973401673),(67,6510288969),(72,16980516960),(73,15638012073),(74,13208400242012188098598),(75,319523),(78,712787),(81,309520677302420254341676113940),(83,6510321755),(84,1711438235534499869),(86,6510321693),(87,13758963909),(88,6510321741),(92,12148088997),(94,876643),(95,5167980613),(96,9445723878068332396640),(97,12416622632),(104,110513066680486),(106,445905846233350148),(109,102762605813886852563894288),(111,1925347),(115,129757540286628),(116,93393688966289408882425874),(118,140753998930016),(119,14429323360),(121,10920981429183024775204),(122,61580101107728),(123,129757943185572),(124,216057591906325),(125,4612172460517216354336),(126,12148031637),(127,99517749076101),(130,110512596828297),(132,414379547988238355),(134,16980050101),(135,12618104422856315822150),(139,16980484301),(140,13208400243661657145414),(142,16175145161),(143,1753287),(144,1400999),(145,13422633001),(147,14564270176),(148,20669964317),(150,14564384864),(152,12148088979),(156,110513066737833),(157,11678261344),(158,1585329197751541789),(159,9445818455308767707232),(162,34155733324694293385183261),(163,1531274456746663955),(165,10403078172),(167,14698111004),(168,1788098380615295026),(171,10805313564),(172,1135028616763637789),(174,16980484314),(176,9445818454209255964768),(177,1531277205794644036),(178,1044959371787010180),(181,1153054009248178272),(185,6936696432327499284508),(195,1062978718166188201),(207,139103926198300),(212,1017926229217943721),(221,12685058076),(228,17180655702),(239,129757942816931),(249,1062977068898623634),(252,124258304204933),(258,3383639),(264,1017909734395904163),(279,17249050736),(304,11806492721256488894493),(335,140754468872373),(357,11342749842),(359,101167217844372),(360,9445818463005349118048),(362,16175177946),(373,103366241050772),(384,15234908292),(391,16980090908),(407,15637749872),(435,1711436585461620765),(498,132505178546272),(499,114912455172192),(568,279803768724218863350387703840),(632,14967070816),(634,14967038048),(644,21270041497080665636292930020198449222),(662,8191345279406278180960),(663,9445732885817342558304),(867,17249050720),(874,218255339962372),(876,3244048),(882,3449173),(886,3252489),(892,3285008),(909,3350811),(910,3416349),(913,3547421),(922,3449129),(925,3547433),(931,3416365),(941,3383607),(952,3547457),(958,26575380509),(971,3514711),(972,120407396147332),(999,3514721),(1007,3383655),(1014,111225344855152483302449200),(1030,10478313637148706947092),(1050,139103926198368),(1073,1474617),(1079,1396146674367512598),(1085,3911115109376611991556),(1097,3416445),(1099,3514709),(1114,2793781),(1131,38690238400125902027882528),(1132,1891580570556104733),(1136,58280156692496),(1186,2023510),(1205,131403519107230),(1211,26307469345),(1253,224308761567322),(1349,89464347826477860678582277),(1358,10920940896786848227363),(1378,17180778591),(1452,1711438235534319645),(1555,17247895648),(1566,20669964324),(1597,96718788413088096477347896),(1643,72845197051654290124554376)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2488214 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1c0cf86a3003d 0x20ec0008067061e 0x218c1448145006e 0x3e00188410536) (w 0x7404082ab0605 0x1ab40ae8117029e 0x47c01b883b0c5a 0x514000830f001e)) (q (w 0x210414d88630512 0x22d461e40118006 0x3dc19081cd02c6 0x67c35180df030e) (w 0x403380110936 0xa6c4318289028a 0x210401b883b0126 0x3e00788510006))) (q (q (w 0x21bc06d809701f1 0x1d3c3ab875b112e 0x1b6438581510062 0x17340ce89770df2) (w 0x126c0cf810908e2 0x5140008437000e 0x210c043829b0512 0x21040018863001e)) (q (w 0x1dc408c8c7a800f 0x1fb43fd88050fbe 0x29c05886ad0bbe 0xe436180430936) (w 0xa240a28001061e 0xc420829b10c6 0x210c00388510082 0x3a40a84011801e)))) (q (q (q (w 0x14240ce84e70db2 0x104008810908e2 0x10c0038851013a 0x21c1e782890536) (w 0x1b0c431800f1086 0x842003c8410006 0x4ec0aa87990596 0x19dc297849903f2)) (q (w 0x57407684f10cea 0x3e09386c70d4e 0xfcc04e89450d01 0xc841658071055a) (w 0x1a9406f818701ee 0x24c007849b106a 0xc01b883b002a 0x4a43ab8897004e))) (q (q (w 0x400386c700ce 0x464009400f9082 0x218c02180850082 0x19c094874f0fbe) (w 0x210400080070d8e 0xc00788430072 0x400386c70392 0x41431186528003)) (q (w 0x5840b5838d000a 0xe08e83e5024e 0xa940dd804d0591 0x20ea003c001007e) (w 0xc22007c001007a 0x15466b812102a6 0x77c0b282d501a2 0xcbc01080fd0602))))) (q (q (q (q (w 0x30c00781310172 0x4152885d1076 0x1c6c02f80528023 0x224c5ac89cb11c2) (w 0x1da42f585fd0e3a 0x65c360826101f6 0x4e1408007015a 0x4c430822f053d)) (q (w 0x442e801105d2 0xc2409080d0802b 0x203409e81411086 0x208c41087230f9e) (w 0xb3c43080b706ce 0x1c41d80c3021a 0x6600082a5002a 0x2dc0af81410605))) (q (q (w 0x1cd407981cd0592 0x1da43b5830d0e3a 0x124009826110c2 0x65c152801905d2) (w 0xa243618007015a 0x9a2009c001002a 0x1ccc129805b0e8e 0x52c116830702e6)) (q (w 0xbac164800b039a 0xfc15281bb00ba 0x4c000828102ae 0xba402480030246) (w 0x55c00b800f023e 0x4c42e8c27007e 0x1406040038002 0x21741f28c2705aa)))) (q (q (q (w 0x562002c013024e 0x4fc0b080af09e2 0x194c311896b001a 0xf940b5800505a2) (w 0x21740488c27023a 0x4c07740058026 0x2405e80f48017 0x1f7c39d8061012a)) (q (w 0x12401287a30f5a 0xa4220400d8082 0x1cec3cb8a9d0012 0x14dc03087e70fca) (w 0x124140802501ce 0x260208085013a 0x2a7434f869110f5 0x1f9c3f0873b1126))) (q (q (w 0xb5424180d500c2 0x24443080250bbe 0x3e00980490502 0x1f7c0878ac50129) (w 0x7341168731040a 0xc8405f800f0012 0x51c03a806d0106 0x2740428041001a)) (q (w 0x309c012800b10a2 0x21740488861005e 0x48c42180490502 0x441748013000a) (w 0x56429640038006 0x13c1f3839d09ea 0x6a40f982970c1e 0x18b40498139024e)))))) (q (q (q (w 0x4ec08680070006 0x30c16780fd0422 0x4c415280ff0602 0x4009883b0172) (w 0x1d41b48070800b 0x13d4346844907e6 0x28c0158851025a 0x1402588430072)) (q (w 0xbc054881d0dca 0xb3c43080b70d7e 0x1c0018025021a 0x400980c31076) (w 0x8c43768044800b 0x1cd40ca877d1516 0x17cc01788d911ae 0x14400382890d7e))) (q (q (w 0x1402482e90006 0x4c36380728013 0xdbc0a340018002 0x2a7454582310daa) (w 0xac39a86e50efa 0xbc46c800911ae 0x1c14486bf0be6 0x124174800300a2)) (w 0x44304003800a 0x6 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h3 h22 h30 h31 h32 h33 h58 h60 h91 h122 h124
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u95 := (R u31 Z1553 31)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u27 := (R (R (R Z4047 u60 60) u91 91) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u29 := (R u32 (R u31 (R u27 Z1554 27) 31) 32)
  have u23 := (R u32 (R u31 (R u27 Z1558 27) 31) 32)
  have u15 := (R u32 (R u31 (R u27 Z1559 27) 31) 32)
  have u63 := (R u32 (R u31 (R u27 Z1560 27) 31) 32)
  have u93 := (R (R (R Z4062 u29 29) u60 60) u124 124)
  have u127 := (R (R (R Z4166 u60 60) u63 63) u124 124)
  have u125 := (R u127 (R u121 (R u93 Z3144 93) 121) 127)
  have good : Claims4 f s2488214 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3829,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z913 u86 86),(R u121 Z2096 121),Z2781⟩,⟨(R u7 Z339 7),(R u32 (R u22 Z1193 22) 32),(R Z2274 u124 124),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨Z493,(R (R (R u93 Z1495 93) u95 95) u125 125),Z2435,Z3401⟩,⟨(R u71 Z736 71),Z1853,Z2626,Z3652⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,(R u1 Z45 1),(R u1 Z45 1)⟩,Z974,Z2145,(R u127 Z2837 127)⟩,⟨(R u1 Z392 1),(R u57 (R u27 Z1250 27) 57),Z2333,(R (R Z3184 u30 30) u58 58)⟩,⟨Z567,Z1712,Z2473,Z3456⟩,⟨Z785,Z1905,Z2653,Z3696⟩⟩,⟨⟨⟨Z161,(R (R Z4031 u60 60) u124 124),Z161,Z161⟩,Z1011,Z2194,Z2887⟩,⟨Z447,Z1331,Z2358,(R u32 Z3280 32)⟩,⟨Z599,Z1752,(R u57 Z2503 57),Z3524⟩,⟨(R u65 Z845 65),(R u101 Z1939 101),Z2685,Z3753⟩⟩,⟨⟨⟨(R u22 Z263 22),(R (R Z4165 u60 60) u124 124),(R u22 Z263 22),(R u22 Z263 22)⟩,(R u22 Z1079 22),Z2232,(R u57 Z2920 57)⟩,⟨Z470,Z1394,Z2379,Z3333⟩,⟨(R Z676 u30 30),Z1818,Z2579,Z3578⟩,⟨Z878,Z2049,Z2754,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u27 Z919 27),(R u121 Z2109 121),Z2793⟩,⟨(R u7 Z343 7),(R u32 (R u22 Z1197 22) 32),(R u37 Z2294 37),(R u57 (R u27 Z3015 27) 57)⟩,⟨(R u27 Z509 27),(R (R (R u93 Z1499 93) u95 95) u125 125),Z2456,Z3417⟩,⟨(R u71 Z749 71),Z1867,Z2639,Z3658⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3951,(R u65 Z65 65),(R u65 Z65 65)⟩,Z983,Z2158,(R u127 Z2850 127)⟩,⟨(R u65 Z421 65),(R u121 Z1271 121),Z2340,(R (R Z3206 u122 122) u125 125)⟩,⟨Z572,Z1726,Z2477,Z3477⟩,⟨Z797,(R u37 Z1910 37),Z2660,Z3712⟩⟩,⟨⟨⟨Z181,(R (R Z4137 u60 60) u124 124),Z181,Z181⟩,Z1018,Z2217,Z2897⟩,⟨Z453,(R Z1339 u122 122),Z2365,(R u127 Z3298 127)⟩,⟨Z629,Z1758,(R u121 Z2523 121),Z3530⟩,⟨(R u65 Z856 65),Z2022,(R Z2698 u124 124),Z3758⟩⟩,⟨⟨(R Z269 u5 5),(R (R u22 Z1097 22) u30 30),Z2241,(R u57 Z2924 57)⟩,⟨Z477,(R u32 (R u27 Z1399 27) 32),(R (R (R Z2406 u15 15) u39 39) u63 63),Z3339⟩,⟨Z684,Z1829,(R Z2589 u122 122),Z3615⟩,⟨(R u22 Z882 22),Z2056,(R u22 Z2760 22),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,Z944,Z2119,(R Z2804 u86 86)⟩,⟨(R u71 Z366 71),Z1215,(R u101 Z2311 101),(R u57 Z3110 57)⟩,⟨Z526,Z1545,Z2460,Z3434⟩,⟨(R u32 Z770 32),(R u37 Z1875 37),Z2643,Z3666⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3972,(R u65 Z71 65),(R u65 Z71 65)⟩,Z995,(R Z2167 u122 122),Z2865⟩,⟨(R u65 Z430 65),(R (R Z1310 u30 30) u58 58),Z2344,(R u127 (R Z3258 u125 125) 127)⟩,⟨Z586,Z1730,Z2485,Z3508⟩,⟨(R Z808 u96 96),(R u37 Z1914 37),(R Z2669 u60 60),Z3718⟩⟩,⟨⟨⟨Z185,(R (R Z4144 u60 60) u124 124),Z185,Z185⟩,Z1022,Z2221,Z2905⟩,⟨Z457,(R u31 (R u27 Z1348 27) 31),Z2369,Z3318⟩,⟨(R u93 Z637 93),Z1765,(R Z2537 u97 97),Z3564⟩,⟨Z866,Z2029,(R u37 Z2712 37),Z3763⟩⟩,⟨⟨(R u71 Z320 71),(R (R u22 Z1102 22) u30 30),Z2254,(R u57 Z2928 57)⟩,⟨Z481,(R u32 Z1406 32),(R u127 Z2411 127),Z3372⟩,⟨Z697,Z1837,Z2594,Z3619⟩,⟨Z894,(R Z2061 u103 103),Z2767,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3874,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z964 u67 67) u91 91),(R Z2140 u58 58),(R (R (R Z2831 u23 23) u39 39) u63 63)⟩,⟨(R u71 Z370 71),Z1235,(R Z2325 u125 125),(R Z3179 u58 58)⟩,⟨Z546,(R u32 (R u31 Z1614 31) 32),Z2465,Z3443⟩,⟨(R u32 Z775 32),(R u101 Z1891 101),Z2647,Z3677⟩⟩,⟨⟨⟨Z157,Z3995,Z157,Z157⟩,Z1005,Z2187,Z2883⟩,⟨Z441,(R (R Z1314 u30 30) u58 58),Z2348,(R u127 (R (R Z3263 u95 95) u125 125) 127)⟩,⟨Z595,(R Z1737 u33 33),(R u57 Z2490 57),Z3514⟩,⟨(R u1 Z827 1),(R u101 Z1934 101),Z2677,Z3724⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4156,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u93 Z1060 93),Z2225,Z2909⟩,⟨Z462,(R u31 (R u27 Z1359 27) 31),Z2373,Z3323⟩,⟨Z652,Z1799,(R Z2565 u58 58),Z3570⟩,⟨Z873,(R Z2034 u39 39),(R u101 Z2736 101),Z3780⟩⟩,⟨⟨Z334,(R u71 Z1167 71),Z2262,(R u121 Z2938 121)⟩,⟨Z485,(R (R (R Z1442 u91 91) u96 96) u124 124),(R u127 Z2420 127),Z3386⟩,⟨Z702,Z1844,Z2616,Z3641⟩,⟨Z906,(R u57 Z2074 57),(R u22 Z2771 22),Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3830,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R Z915 u86 86),(R u121 Z2100 121),Z2784⟩,⟨(R u7 Z340 7),(R u22 Z1194 22),Z2276,Z2999⟩,⟨(R u27 Z496 27),(R (R (R u93 Z1496 93) u95 95) u125 125),Z2437,Z3408⟩,⟨(R u71 Z740 71),Z1855,Z2630,Z3653⟩⟩,⟨⟨⟨Z61,Z3879,Z61,Z61⟩,Z977,Z2147,(R u127 Z2841 127)⟩,⟨Z410,(R u57 (R u27 Z1251 27) 57),Z2335,Z3198⟩,⟨Z569,Z1723,Z2474,Z3458⟩,⟨Z788,(R u37 Z1906 37),Z2654,Z3707⟩⟩,⟨⟨⟨(R Z162 u3 3),(R (R Z4111 u60 60) u124 124),(R Z162 u3 3),(R Z162 u3 3)⟩,Z1012,Z2195,Z2888⟩,⟨Z450,(R Z1336 u122 122),Z2359,(R u32 Z3284 32)⟩,⟨Z606,Z1753,(R u57 Z2506 57),Z3525⟩,⟨(R u65 Z849 65),(R u101 Z1941 101),Z2686,Z3754⟩⟩,⟨⟨(R u22 Z264 22),(R u22 Z1088 22),Z2234,(R u57 Z2921 57)⟩,⟨Z472,(R u32 (R u27 Z1395 27) 32),Z2380,Z3335⟩,⟨(R Z678 u30 30),Z1819,Z2583,Z3579⟩,⟨Z879,Z2051,Z2755,Z3789⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3837,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u27 Z926 27),(R Z2112 u97 97),Z2796⟩,⟨Z360,(R u32 Z1199 32),Z2299,(R u127 (R u121 Z3036 121) 127)⟩,⟨(R (R Z515 u3 3) u15 15),(R u93 Z1532 93),Z2457,Z3427⟩,⟨(R Z754 u95 95),Z1868,Z2640,Z3661⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3952,(R u65 Z68 65),(R u65 Z68 65)⟩,Z991,Z2161,(R Z2855 u103 103)⟩,⟨(R u65 Z424 65),(R u121 (R u93 Z1279 93) 121),Z2341,(R (R Z3207 u122 122) u125 125)⟩,⟨Z573,Z1727,Z2482,Z3483⟩,⟨Z799,(R u37 Z1911 37),Z2663,Z3713⟩⟩,⟨⟨⟨Z182,Z4140,Z182,Z182⟩,Z1019,Z2218,Z2899⟩,⟨Z454,(R Z1340 u122 122),Z2366,Z3304⟩,⟨(R u93 Z631 93),(R Z1760 u97 97),(R u121 Z2525 121),Z3531⟩,⟨Z859,Z2023,(R Z2699 u124 124),Z3759⟩⟩,⟨⟨Z288,(R (R u22 Z1098 22) u30 30),Z2250,(R u57 Z2925 57)⟩,⟨Z478,(R u32 (R u27 Z1400 27) 32),(R (R (R Z2407 u15 15) u39 39) u63 63),Z3351⟩,⟨Z685,Z1830,(R Z2591 u122 122),Z3616⟩,⟨(R u22 Z883 22),Z2057,(R u22 Z2762 22),Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,Z947,Z2124,Z2806⟩,⟨(R u71 Z367 71),Z1227,(R u101 Z2313 101),(R u57 Z3111 57)⟩,⟨(R (R Z540 u67 67) u91 91),(R (R Z1552 u86 86) u96 96),Z2461,Z3436⟩,⟨Z771,(R u37 Z1876 37),Z2644,Z3670⟩⟩,⟨⟨⟨Z141,Z3973,Z141,Z141⟩,Z996,(R Z2168 u122 122),Z2869⟩,⟨(R u65 Z431 65),(R (R Z1311 u30 30) u58 58),Z2345,(R u127 (R (R Z3259 u95 95) u125 125) 127)⟩,⟨Z591,Z1732,Z2486,Z3509⟩,⟨Z811,Z1931,(R Z2673 u60 60),Z3719⟩⟩,⟨⟨⟨Z186,Z4145,Z186,Z186⟩,Z1023,Z2222,Z2906⟩,⟨Z458,(R u31 (R u27 Z1352 27) 31),Z2370,Z3319⟩,⟨(R u93 Z641 93),Z1773,Z2541,Z3566⟩,⟨Z868,Z2031,Z2722,Z3764⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z1158 71),Z2256,(R (R u57 Z2929 57) u58 58)⟩,⟨Z482,Z1408,Z2412,Z3382⟩,⟨Z699,Z1839,Z2601,Z3620⟩,⟨Z899,Z2064,(R u22 Z2768 22),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3875,(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z968 u67 67) u91 91),(R Z2141 u58 58),(R (R (R Z2832 u23 23) u39 39) u63 63)⟩,⟨Z386,(R u57 (R u27 Z1239 27) 57),Z2329,(R (R Z3180 u30 30) u58 58)⟩,⟨Z548,(R u32 (R u31 Z1615 31) 32),Z2466,Z3449⟩,⟨(R u32 Z777 32),(R u101 Z1892 101),Z2648,Z3689⟩⟩,⟨⟨⟨Z158,(R (R Z3996 u60 60) u124 124),Z158,Z158⟩,Z1006,Z2189,Z2884⟩,⟨Z443,Z1319,Z2349,Z3264⟩,⟨Z596,Z1749,(R u57 Z2493 57),Z3515⟩,⟨Z833,(R u101 Z1936 101),Z2679,Z3739⟩⟩,⟨⟨⟨Z247,(R (R Z4159 u60 60) u124 124),Z247,Z247⟩,(R u93 Z1064 93),Z2227,Z2910⟩,⟨Z465,(R u31 (R u27 Z1360 27) 31),Z2374,Z3324⟩,⟨Z663,(R (R (R Z1813 u67 67) u97 97) u103 103),(R Z2566 u58 58),Z3572⟩,⟨(R u22 Z875 22),(R Z2035 u39 39),(R u101 Z2742 101),Z3782⟩⟩,⟨⟨(R u7 Z335 7),(R u71 Z1171 71),Z2264,(R u121 Z2942 121)⟩,⟨Z486,(R (R (R Z1443 u91 91) u96 96) u124 124),(R u127 Z2424 127),Z3388⟩,⟨Z703,Z1845,Z2618,Z3644⟩,⟨Z910,(R u57 Z2076 57),(R u22 Z2772 22),Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3832,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z916 u86 86),(R u121 Z2102 121),Z2790⟩,⟨(R u7 Z341 7),(R u22 Z1195 22),(R u37 Z2278 37),(R u57 Z3013 57)⟩,⟨Z497,(R (R (R u93 Z1497 93) u95 95) u125 125),Z2444,Z3412⟩,⟨(R u71 Z742 71),Z1865,Z2632,Z3654⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R u65 Z63 65),(R u65 Z63 65)⟩,Z979,Z2148,(R u127 Z2843 127)⟩,⟨(R u65 Z415 65),(R u121 (R u93 Z1268 93) 121),Z2336,Z3204⟩,⟨Z570,Z1724,Z2475,Z3469⟩,⟨Z791,(R u37 Z1907 37),Z2657,Z3708⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4132,(R Z163 u3 3),(R Z163 u3 3)⟩,Z1013,Z2196,Z2889⟩,⟨Z451,(R Z1337 u122 122),Z2361,(R u127 Z3292 127)⟩,⟨(R (R (R Z625 u5 5) u15 15) u29 29),Z1754,(R u121 Z2516 121),Z3527⟩,⟨(R u65 Z851 65),Z1957,Z2689,Z3756⟩⟩,⟨⟨(R u22 Z266 22),(R u22 Z1092 22),Z2236,(R u57 Z2922 57)⟩,⟨Z473,(R u27 Z1396 27),Z2382,Z3337⟩,⟨Z679,Z1822,Z2586,Z3613⟩,⟨Z880,Z2054,(R u22 Z2757 22),Z3791⟩⟩⟩,⟨⟨⟨⟨Z35,Z3840,Z35,Z35⟩,(R u27 Z932 27),Z2117,(R Z2802 u86 86)⟩,⟨(R u71 Z363 71),(R u32 Z1200 32),(R u101 Z2304 101),(R u127 (R u121 Z3037 121) 127)⟩,⟨Z520,(R u93 Z1533 93),Z2458,Z3432⟩,⟨Z758,Z1869,Z2641,Z3663⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3953,(R u65 Z69 65),(R u65 Z69 65)⟩,Z992,(R Z2164 u122 122),Z2859⟩,⟨(R u65 Z427 65),(R u121 (R u93 Z1280 93) 121),Z2342,(R (R Z3209 u122 122) u125 125)⟩,⟨Z578,Z1728,Z2483,Z3486⟩,⟨Z802,(R u37 Z1912 37),Z2666,Z3715⟩⟩,⟨⟨⟨Z183,Z4142,Z183,Z183⟩,Z1020,Z2219,Z2900⟩,⟨Z455,(R u31 (R u27 Z1342 27) 31),Z2367,(R (R Z3316 u96 96) u124 124)⟩,⟨Z632,(R Z1761 u97 97),(R u121 Z2529 121),Z3534⟩,⟨Z864,Z2025,Z2700,Z3760⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),(R (R u22 Z1100 22) u30 30),Z2251,(R u57 Z2926 57)⟩,⟨Z479,(R u27 Z1402 27),(R (R (R Z2408 u15 15) u39 39) u63 63),Z3353⟩,⟨Z690,Z1831,(R Z2592 u122 122),Z3617⟩,⟨Z884,(R Z2059 u103 103),Z2764,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,Z950,Z2130,Z2807⟩,⟨(R u71 Z368 71),(R (R Z1229 u86 86) u96 96),(R u101 Z2317 101),Z3158⟩,⟨(R (R Z544 u67 67) u91 91),(R u32 (R u31 Z1612 31) 32),Z2462,Z3437⟩,⟨(R u32 Z772 32),(R u37 Z1885 37),Z2645,Z3674⟩⟩,⟨⟨⟨Z155,Z3976,Z155,Z155⟩,Z999,(R Z2169 u122 122),Z2875⟩,⟨Z436,(R Z1312 u58 58),Z2346,(R u127 (R (R Z3260 u95 95) u125 125) 127)⟩,⟨Z593,(R Z1734 u33 33),Z2487,Z3510⟩,⟨(R u1 Z814 1),(R u101 Z1932 101),Z2674,Z3721⟩⟩,⟨⟨⟨Z187,(R (R Z4150 u60 60) u124 124),Z187,Z187⟩,(R u22 Z1030 22),Z2223,Z2907⟩,⟨Z459,(R u31 (R u27 Z1353 27) 31),Z2371,Z3321⟩,⟨(R u93 Z644 93),(R (R (R Z1787 u3 3) u33 33) u39 39),(R Z2562 u58 58),Z3568⟩,⟨(R u22 Z869 22),(R Z2032 u39 39),(R u101 Z2729 101),Z3776⟩⟩,⟨⟨(R u71 Z330 71),(R u71 Z1161 71),Z2258,(R u121 Z2936 121)⟩,⟨Z483,(R u32 Z1411 32),(R u127 Z2414 127),Z3384⟩,⟨Z700,Z1842,Z2613,Z3632⟩,⟨Z904,(R u57 Z2067 57),(R u22 Z2769 22),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3876,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z969 u67 67) u91 91),(R Z2142 u58 58),Z2833⟩,⟨Z387,(R u57 Z1244 57),Z2330,(R (R Z3181 u30 30) u58 58)⟩,⟨Z550,(R u32 (R u31 Z1616 31) 32),Z2470,Z3452⟩,⟨(R u32 Z778 32),(R u101 Z1901 101),Z2650,Z3690⟩⟩,⟨⟨⟨Z159,Z4026,Z159,Z159⟩,Z1007,Z2191,Z2885⟩,⟨Z444,Z1320,Z2351,Z3278⟩,⟨Z597,Z1750,(R u57 Z2497 57),Z3519⟩,⟨(R u65 Z840 65),(R u101 Z1937 101),Z2680,Z3746⟩⟩,⟨⟨⟨(R u22 Z259 22),(R (R Z4162 u60 60) u124 124),(R u22 Z259 22),(R u22 Z259 22)⟩,(R u93 Z1067 93),Z2228,Z2911⟩,⟨Z467,(R u27 Z1361 27),Z2375,Z3327⟩,⟨Z670,(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z2567 u58 58),Z3574⟩,⟨(R u22 Z876 22),(R Z2036 u39 39),(R Z2748 u125 125),Z3783⟩⟩,⟨⟨(R u7 Z336 7),(R u71 Z1174 71),Z2267,(R u121 Z2943 121)⟩,⟨Z487,(R (R (R Z1445 u91 91) u96 96) u124 124),(R u127 Z2427 127),Z3390⟩,⟨Z704,Z1846,Z2619,Z3645⟩,⟨(R Z911 u86 86),(R u57 Z2080 57),(R u22 Z2773 22),Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3833,(R u65 Z22 65),(R u65 Z22 65)⟩,Z917,(R u121 Z2106 121),Z2791⟩,⟨(R u7 Z342 7),(R u32 (R u22 Z1196 22) 32),(R u37 Z2287 37),(R u57 (R u27 Z3014 27) 57)⟩,⟨(R u27 Z503 27),(R (R u93 Z1498 93) u125 125),Z2446,Z3415⟩,⟨(R u71 Z746 71),Z1866,Z2636,Z3656⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3942,(R u65 Z64 65),(R u65 Z64 65)⟩,Z980,Z2154,(R u127 Z2847 127)⟩,⟨(R u65 Z418 65),(R u121 Z1270 121),Z2339,(R (R Z3205 u122 122) u125 125)⟩,⟨Z571,Z1725,Z2476,Z3472⟩,⟨Z795,(R u37 Z1909 37),Z2659,Z3710⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4133,(R Z164 u3 3),(R Z164 u3 3)⟩,Z1017,Z2201,Z2896⟩,⟨Z452,(R Z1338 u122 122),Z2362,(R u127 Z3293 127)⟩,⟨(R u93 Z628 93),Z1755,(R u121 Z2519 121),Z3528⟩,⟨(R u65 Z853 65),Z2011,Z2692,Z3757⟩⟩,⟨⟨(R u22 Z267 22),(R u22 Z1095 22),Z2238,(R u57 Z2923 57)⟩,⟨Z476,(R u27 Z1397 27),Z2383,Z3338⟩,⟨Z681,Z1828,(R Z2588 u122 122),Z3614⟩,⟨(R u22 Z881 22),Z2055,Z2758,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z940 u3 3) u23 23),Z2118,(R Z2803 u86 86)⟩,⟨(R u71 Z365 71),(R u32 Z1202 32),(R u101 Z2307 101),(R u121 Z3039 121)⟩,⟨Z523,(R u93 Z1536 93),Z2459,Z3433⟩,⟨Z769,Z1870,Z2642,Z3665⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3957 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,Z994,(R Z2166 u122 122),Z2862⟩,⟨(R u65 Z428 65),Z1288,Z2343,(R u127 Z3245 127)⟩,⟨Z583,Z1729,Z2484,Z3501⟩,⟨(R Z805 u96 96),(R u37 Z1913 37),(R Z2668 u60 60),Z3716⟩⟩,⟨⟨⟨Z184,Z4143,Z184,Z184⟩,Z1021,Z2220,Z2901⟩,⟨Z456,(R u31 (R u27 Z1347 27) 31),Z2368,Z3317⟩,⟨(R u93 Z635 93),(R Z1763 u97 97),(R u121 Z2532 121),Z3563⟩,⟨(R u22 Z865 22),Z2028,(R u37 Z2710 37),Z3762⟩⟩,⟨⟨(R (R (R (R u7 (R (R Z317 u3 3) u5 5) 7) u15 15) u23 23) u39 39),(R (R u22 Z1101 22) u30 30),Z2253,(R u57 Z2927 57)⟩,⟨Z480,(R u32 Z1405 32),Z2409,Z3359⟩,⟨Z694,Z1836,(R Z2593 u122 122),Z3618⟩,⟨Z892,(R Z2060 u103 103),(R u22 Z2766 22),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3873,(R u1 Z40 1),(R u1 Z40 1)⟩,Z956,(R Z2138 u58 58),(R (R (R Z2830 u23 23) u39 39) u63 63)⟩,⟨(R u71 Z369 71),(R (R Z1232 u86 86) u96 96),(R u101 Z2320 101),Z3161⟩,⟨(R (R Z545 u67 67) u91 91),(R u32 (R u31 Z1613 31) 32),Z2463,Z3439⟩,⟨(R u32 Z774 32),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2646,Z3675⟩⟩,⟨⟨⟨Z156,(R (R Z3977 u60 60) u124 124),Z156,Z156⟩,Z1004,Z2170,Z2881⟩,⟨Z440,(R (R Z1313 u30 30) u58 58),Z2347,(R u127 (R (R Z3261 u95 95) u125 125) 127)⟩,⟨Z594,(R Z1735 u33 33),Z2488,Z3512⟩,⟨(R u1 Z823 1),(R u101 Z1933 101),Z2676,Z3722⟩⟩,⟨⟨⟨(R Z188 u67 67),(R (R Z4155 u60 60) u124 124),(R Z188 u67 67),(R Z188 u67 67)⟩,(R (R (R Z1049 u5 5) u23 23) u29 29),Z2224,Z2908⟩,⟨Z460,(R u31 (R u27 Z1358 27) 31),Z2372,Z3322⟩,⟨(R Z647 u69 69),(R (R (R Z1791 u3 3) u33 33) u39 39),(R Z2563 u58 58),Z3569⟩,⟨(R u22 Z871 22),(R Z2033 u39 39),(R u101 Z2732 101),Z3778⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u71 Z1165 71),Z2260,(R u121 Z2937 121)⟩,⟨Z484,Z1434,(R u127 Z2418 127),Z3385⟩,⟨Z701,Z1843,Z2615,Z3635⟩,⟨Z905,(R u57 Z2070 57),Z2770,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3877,(R u1 Z44 1),(R u1 Z44 1)⟩,Z970,(R Z2143 u58 58),(R u127 Z2834 127)⟩,⟨(R u1 Z389 1),(R u57 Z1245 57),Z2332,(R (R Z3183 u30 30) u58 58)⟩,⟨Z561,(R u32 (R Z1632 u30 30) 32),Z2472,Z3454⟩,⟨(R Z780 u15 15),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2651,Z3691⟩⟩,⟨⟨⟨Z160,Z4027,Z160,Z160⟩,Z1008,Z2193,Z2886⟩,⟨Z446,Z1322,Z2356,(R u32 Z3279 32)⟩,⟨Z598,Z1751,(R u57 Z2499 57),Z3521⟩,⟨(R u65 Z843 65),(R u101 Z1938 101),Z2683,Z3752⟩⟩,⟨⟨⟨(R u22 Z261 22),Z4163,(R u22 Z261 22),(R u22 Z261 22)⟩,(R (R Z1072 u69 69) u86 86),Z2230,(R u57 Z2919 57)⟩,⟨Z469,(R u27 Z1365 27),Z2377,Z3328⟩,⟨(R Z675 u30 30),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2573,Z3577⟩,⟨(R u22 Z877 22),Z2048,Z2753,Z3784⟩⟩,⟨⟨(R u7 Z338 7),Z1182,(R Z2273 u124 124),(R u121 Z2944 121)⟩,⟨Z488,(R u93 Z1481 93),(R Z2430 u103 103),Z3395⟩,⟨(R u71 Z733 71),Z1849,Z2620,Z3651⟩,⟨(R Z912 u86 86),(R u121 Z2093 121),Z2780,Z3828⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
