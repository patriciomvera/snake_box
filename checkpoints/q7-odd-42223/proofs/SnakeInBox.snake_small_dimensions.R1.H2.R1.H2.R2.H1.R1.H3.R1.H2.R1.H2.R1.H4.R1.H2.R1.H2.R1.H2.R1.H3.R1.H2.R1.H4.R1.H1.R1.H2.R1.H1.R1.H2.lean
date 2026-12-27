import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s2478301 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 10201194520) (lf 286725) (lf 286725)) (lf 16040583343) (lf 122609976533143) (lf 1085498367919587536)) (node (node (lf 1237141) (lf 117660629778496) (lf 1237141) (lf 1237141)) (lf 33539064438813) (lf 139103053766869) (lf 139104060407996)) (node (node (lf 85837127663781805736280076) (lf 139653412798566) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 46734143692805) (lf 107598678058756990325784612) (lf 3522845)) (node (lf 24741763391493) (lf 14832738501) (lf 15906726059) (lf 3277149))) (node (node (node (lf 40133852274697) (lf 116558702215196) (lf 40133852274697) (lf 40133852274697)) (lf 132504104607917) (lf 53332287332377) (lf 1007667)) (node (node (lf 10537345173) (lf 13893173320) (lf 10537345173) (lf 10537345173)) (lf 106115557073053) (lf 1826911) (lf 8523620417)) (node (lf 6375596055) (lf 56630687899719) (lf 108203214782563847118798918) (lf 3522863)) (node (lf 26940786663433) (lf 1712209) (lf 68726792429613) (lf 3178861))) (node (node (node (lf 112711552868493) (lf 14362001448) (lf 112711552868493) (lf 112711552868493)) (lf 12819308695) (lf 119311307448473) (lf 974951)) (node (node (lf 18143619768341) (lf 15302516836) (lf 18143619768341) (lf 18143619768341)) (lf 12953575599) (lf 1843297) (lf 3285391)) (node (lf 53328528777241) (lf 114912455614661) (lf 57731273498697) (lf 3211591)) (node (lf 128655344124075) (lf 6107603027) (lf 139104127590605) (lf 3408249))) (node (node (node (lf 1187857) (lf 131952938975276) (lf 1187857) (lf 1187857)) (lf 34638576115739) (lf 16846119067) (lf 17114816731)) (node (node (lf 6789122479188201341064) (lf 125358687682646) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115691421873) (lf 6913040483) (lf 3162383)) (node (lf 123705863905425) (lf 1794253) (lf 62129453998121) (lf 3211601)) (node (lf 3288719403) (lf 102762974726248130400518164) (lf 140203907735727) (lf 12885426183)))) (node (node (node (node (lf 2483200005) (lf 123155503644696) (lf 2483200005) (lf 2483200005)) (lf 35737416622121) (lf 999917878962077846) (lf 1085497268139327664)) (node (node (lf 1728663) (lf 131954281152576) (lf 1728663) (lf 1728663)) (lf 68723839311917) (lf 139103322218709) (lf 140204578824415)) (node (lf 121508719730837) (lf 97926090784102505085681668) (lf 130307497681093) (lf 3227943)) (node (lf 15369347237) (lf 14832738445) (lf 15772442795) (lf 3391845))) (node (node (node (lf 79791760605864921497911300) (lf 126454307012636) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1080961229026328720) (lf 6510288969) (lf 111830139851395718072385586)) (node (node (lf 1237015) (lf 125357748158536) (lf 1237015) (lf 1237015)) (lf 16980091053) (lf 123710025195735) (lf 8389533793)) (node (lf 14966595743) (lf 127008023060679) (lf 128108608643239) (lf 3506491)) (node (lf 89464347826477860678582308) (lf 132505178579145) (lf 132507057873125) (lf 3211631))) (node (node (node (lf 112161730035853) (lf 16107044904) (lf 112161730035853) (lf 112161730035853)) (lf 12752191638) (lf 1008925627905540248) (lf 13872483031964266987576)) (node (node (lf 84628054252200188107210772) (lf 16912449615) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 140200686117023) (lf 123710025179345) (lf 3416479)) (node (lf 53330676293657) (lf 128107668906183) (lf 62129454243881) (lf 3408201)) (node (lf 59926672416805) (lf 1745107) (lf 8855504637150434525356) (lf 3506553))) (node (node (node (lf 3288604689) (lf 12482895930) (lf 3288604689) (lf 3288604689)) (lf 94905178124558541550665754) (lf 68725718605909) (lf 2072701)) (node (node (lf 7969822190145161560200) (lf 139652339056726) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 869299194305118384) (lf 6913024035) (lf 3293455)) (node (lf 8264866511433774596240) (lf 1925339) (lf 132506789404873) (lf 3391829)) (node (lf 7449468967) (lf 990910679573217476) (lf 8855513644349823500462) (lf 14362001415)))) (node (node (node (node (lf 73735) (lf 138548666662936) (lf 73735) (lf 73735)) (lf 62126769446957) (lf 5973401685) (lf 958547)) (node (node (lf 46731190542357) (lf 1695811) (lf 46731190542357) (lf 46731190542357)) (lf 139101174472891) (lf 139103322218653) (lf 140204511707326)) (node (lf 8117414157133615939724) (lf 125907840344261) (lf 128108474179749) (lf 3424553)) (node (lf 56628003282983) (lf 663631) (lf 62129722712109) (lf 3539301))) (node (node (node (lf 13423018121) (lf 11543085096) (lf 13423018121) (lf 13423018121)) (lf 12416491669) (lf 123709622509781) (lf 16779067602)) (node (node (lf 1253527) (lf 139651399532616) (lf 1253527) (lf 1253527)) (lf 35738356244527) (lf 123710025162911) (lf 7584096321)) (node (lf 14966841503) (lf 1646665) (lf 131407143297191) (lf 3408193)) (node (lf 89464347826477860678565896) (lf 132506252353737) (lf 130307900350637) (lf 3342703))) (node (node (node (lf 647215) (lf 105564659515436) (lf 647215) (lf 647215)) (lf 35737953443865) (lf 14967087323) (lf 8523833403)) (node (node (lf 88520954929301) (lf 117661971955796) (lf 88520954929301) (lf 88520954929301)) (lf 9371810785588751483038) (lf 123709890896033) (lf 3547567)) (node (lf 123705863954585) (lf 8560226109437932765320) (lf 7584161893) (lf 3539273)) (node (lf 90673421238059478307651620) (lf 1744981) (lf 69826438291503) (lf 3375485))) (node (node (node (lf 14026940557) (lf 131953878499386) (lf 14026940557) (lf 14026940557)) (lf 105016045559979) (lf 68725718556749) (lf 139105067180253)) (node (node (lf 10671595675) (lf 138553498501216) (lf 10671595675) (lf 10671595675)) (lf 869298094524989600) (lf 15772475619) (lf 3375385)) (node (lf 2617548835) (lf 6241755205) (lf 7449976939) (lf 3539285)) (node (lf 11879702695) (lf 990909030104334484) (lf 132507192107241) (lf 16912449543)))) (node (node (node (node (lf 1122313) (lf 102265050841116) (lf 1122313) (lf 1122313)) (lf 106114751783085) (lf 48934106505241) (lf 974931)) (node (node (lf 14295441557) (lf 16107044931) (lf 14295441557) (lf 14295441557)) (lf 139100906021037) (lf 139103053652125) (lf 8523849841)) (node (lf 4228128799) (lf 125358017413317) (lf 1044961022799544484) (lf 3162411)) (node (lf 15503581351) (lf 1712335) (lf 62129722662989) (lf 3457383))) (node (node (node (lf 42334217805837) (lf 13422362664) (lf 42334217805837) (lf 42334217805837)) (lf 12617973908) (lf 123709622509721) (lf 8389566565)) (node (node (lf 1302679) (lf 14362992726) (lf 1302679) (lf 1302679)) (lf 12953575611) (lf 140202699579551) (lf 3219847)) (node (lf 35736342749213) (lf 99135754527527676485877828) (lf 1071984270166769830) (lf 3178821)) (node (lf 58827831894059) (lf 8265082710607389065360) (lf 132507057823917) (lf 3359091))) (node (node (node (lf 1695889) (lf 116559775957036) (lf 1695889) (lf 1695889)) (lf 1581241) (lf 14967070931) (lf 16980599019)) (node (node (lf 119307817394325) (lf 131955623329876) (lf 119307817394325) (lf 119307817394325)) (lf 4362592289) (lf 1013431976714698912) (lf 3227913)) (node (lf 106113677893777) (lf 745551) (lf 7047258153) (lf 3260747)) (node (lf 130304812884133) (lf 102762089264516544363790356) (lf 140203907735787) (lf 3473789))) (node (node (node (lf 11879587985) (lf 109964048269376) (lf 11879587985) (lf 11879587985)) (lf 1548349) (lf 105181121531399715726917660) (lf 139105000063196)) (node (node (lf 1286173) (lf 138553766936676) (lf 1286173) (lf 1286173)) (lf 811075) (lf 59930162274341) (lf 3490073)) (node (lf 1351717) (lf 14027432133) (lf 109412288176133265261609002) (lf 3490135)) (node (lf 12819226795) (lf 103367511432038939215151126) (lf 132507192074417) (lf 94568200896536))))) (node (node (node (node (node (lf 1161964990027055108) (lf 13892780056) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 1450033) (lf 999917878962176198) (lf 1085498367919587504)) (node (node (lf 1269909) (lf 123158187999296) (lf 1269909) (lf 1269909)) (lf 68723570860077) (lf 121510733455517) (lf 2089087)) (node (node (lf 85837127663780156267462668) (lf 138554572243056) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 55530236715013) (lf 107598678076773038304034852) (lf 3359011)) (node (lf 55528357437477) (lf 15906480325) (lf 16040943843) (lf 3318163))) (node (node (node (lf 40134926082057) (lf 117658213859356) (lf 40134926082057) (lf 40134926082057)) (lf 132503030833297) (lf 5973385289) (lf 811091)) (node (node (lf 117108525703317) (lf 116561655005256) (lf 117108525703317) (lf 117108525703317)) (lf 139101174472877) (lf 69825498701915) (lf 1024113)) (node (lf 6375858207) (lf 98530627489893313900199942) (lf 108203214782563847118798886) (lf 3211569)) (node (lf 57727649128487) (lf 101553310987325458780586000) (lf 59930162339885) (lf 3244397))) (node (node (node (lf 112711552966797) (lf 15033172008) (lf 112711552966797) (lf 112711552966797)) (lf 12819161239) (lf 123709622395033) (lf 974935)) (node (node (lf 13745439023113) (lf 15436734566) (lf 13745439023113) (lf 13745439023113)) (lf 12953575583) (lf 123710025212121) (lf 3326211)) (node (lf 35736342732817) (lf 119310502125765) (lf 57731273498665) (lf 3227975)) (node (lf 1417261) (lf 6107619411) (lf 139104127590573) (lf 3424633))) (node (node (node (lf 1140957193) (lf 138550008840236) (lf 1140957193) (lf 1140957193)) (lf 67624193450011) (lf 9224371956933029675162) (lf 17114816699)) (node (node (lf 7969822190145161576596) (lf 126458199326806) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115691421857) (lf 7181475939) (lf 3211535)) (node (lf 123708011454617) (lf 1925325) (lf 7047028777) (lf 3244369)) (node (lf 3288719399) (lf 121510599237843) (lf 140203773485287) (lf 13422362631)))) (node (node (node (node (lf 4630683653) (lf 125354526933016) (lf 4630683653) (lf 4630683653)) (lf 35737416605737) (lf 999917328870719638) (lf 974965)) (node (node (lf 115459056910484) (lf 138551351017536) (lf 115459056910484) (lf 115459056910484)) (lf 68723839311901) (lf 123709890928797) (lf 140204578693311)) (node (lf 6936696433977169445004) (lf 97926681079912863791333380) (lf 130307497681061) (lf 3309863)) (node (lf 15302230181) (lf 15906480269) (lf 9224444023324234498218) (lf 3424613))) (node (node (node (lf 110511187435657) (lf 131951865233436) (lf 110511187435657) (lf 110511187435657)) (lf 3959840803) (lf 53332287234073) (lf 2056419)) (node (node (lf 47830836387863) (lf 126457259802696) (lf 47830836387863) (lf 47830836387863)) (lf 16980091037) (lf 140202833862875) (lf 925793)) (node (lf 10671579287) (lf 117661570236615) (lf 131407277777063) (lf 3309887)) (node (lf 89464347790445215167578120) (lf 132506252353741) (lf 139104396091627) (lf 3244399))) (node (node (node (lf 385041) (lf 16912449576) (lf 385041) (lf 385041)) (lf 12349390998) (lf 1794139) (lf 2056315)) (node (node (lf 84628054252196339615170568) (lf 16913129596) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 17114325179) (lf 123710025179297) (lf 3449251)) (node (lf 106113677910173) (lf 128106595131529) (lf 7047274569) (lf 3424585)) (node (lf 59926672416781) (lf 14698602707) (lf 9298226494919463764140) (lf 3539321))) (node (node (node (lf 9731940489) (lf 116560715481146) (lf 9731940489) (lf 9731940489)) (lf 94905178124558541550600218) (lf 51133398294557) (lf 8389501021)) (node (node (lf 32437673631771) (lf 125359358771296) (lf 32437673631771) (lf 32437673631771)) (lf 869299194305118368) (lf 7181459491) (lf 3326223)) (node (lf 8265006124671624773784) (lf 128657491869900) (lf 132506789388489) (lf 3424597)) (node (lf 7449600047) (lf 8117540287063797563540) (lf 9372022478413690945710) (lf 15033171975)))) (node (node (node (node (lf 188423) (lf 139648178307096) (lf 188423) (lf 188423)) (lf 35737416572945) (lf 48934106603545) (lf 958515)) (node (node (lf 46730922074117) (lf 14362001475) (lf 46730922074117) (lf 46730922074117)) (lf 12685107373) (lf 139103053717709) (lf 140204511576254)) (node (lf 8117414155484147122316) (lf 125908377215173) (lf 130307497435301) (lf 3457321)) (node (lf 56628003266595) (lf 647239) (lf 68726792478821) (lf 3359079))) (node (node (node (lf 1155085) (lf 12482723880) (lf 1155085) (lf 1155085)) (lf 12684927125) (lf 119311441764553) (lf 1024117)) (node (node (lf 14429659287) (lf 14227767375) (lf 14429659287) (lf 14429659287)) (lf 35738356244511) (lf 140202833862815) (lf 3162371)) (node (lf 8191210140627843104918) (lf 57729259987013) (lf 1071984270166999238) (lf 3440961)) (node (lf 32438747504683) (lf 123709085524113) (lf 139104127639725) (lf 3408241))) (node (node (node (lf 9961593105864873607174) (lf 109962706092076) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4362543145) (lf 14832853203) (lf 8255266875)) (node (node (lf 119307817394327) (lf 123159530176596) (lf 119307817394327) (lf 119307817394327)) (lf 1581121) (lf 123709622460577) (lf 3383707)) (node (lf 123708011454623) (lf 8560262142083443769480) (lf 62129454227529) (lf 3162443)) (node (lf 90673421238059478307602444) (lf 51132995625029) (lf 110621361578709332567638062) (lf 3391869))) (node (node (node (lf 10805715081) (lf 138550948364346) (lf 10805715081) (lf 10805715081)) (lf 1126004373065261226) (lf 51132995575837) (lf 139105067180221)) (node (node (lf 12550643867) (lf 139653010145376) (lf 12550643867) (lf 12550643867)) (lf 565315) (lf 128658297356515) (lf 3408153)) (node (lf 2886000675) (lf 7315497029) (lf 7315742763) (lf 3359063)) (node (lf 12819243183) (lf 990910679573102740) (lf 132507192107217) (lf 17046683655)))) (node (node (node (node (lf 22541666164741) (lf 105563585773596) (lf 22541666164741) (lf 22541666164741)) (lf 132503030849709) (lf 5973401625) (lf 974899)) (node (node (lf 1286293) (lf 16912449603) (lf 1286293) (lf 1286293)) (lf 12953559213) (lf 8265136760400524181660) (lf 1040497)) (node (lf 2080595991) (lf 125358554284229) (lf 1062975421309026468) (lf 3522861)) (node (lf 15436464295) (lf 1695943) (lf 62129722662957) (lf 3506535))) (node (node (node (lf 9887797121270329483268) (lf 647208) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12349374612) (lf 119311441666201) (lf 8389566549)) (node (node (lf 1761431) (lf 15033172047) (lf 1761431) (lf 1761431)) (lf 106115691405487) (lf 8265145767599913156766) (lf 3227907)) (node (lf 35736342749209) (lf 99135754527523827993837576) (lf 1071983720075411622) (lf 3227973)) (node (lf 10994736874783114616866) (lf 8855378520966094717072) (lf 139104396091597) (lf 3391859))) (node (node (node (lf 1433759) (lf 117659287601196) (lf 1433759) (lf 1433759)) (lf 1515673) (lf 16846151899) (lf 16980599003)) (node (node (lf 119307280490633) (lf 138552693194836) (lf 119307280490633) (lf 119307280490633)) (lf 4362575929) (lf 1013431976446263456) (lf 3293449)) (node (lf 123705863938193) (lf 876623) (lf 57731139051561) (lf 3293515)) (node (lf 6936768500368374268044) (lf 102762974726248130400632852) (lf 132507192090799) (lf 3383707))) (node (node (node (lf 14027071633) (lf 12885549120) (lf 14027071633) (lf 14027071633)) (lf 35738222026797) (lf 123709890978005) (lf 139105000063164)) (node (node (lf 51129505521691) (lf 139653278580836) (lf 51129505521691) (lf 51129505521691)) (lf 1613893) (lf 107598678076773038304280644) (lf 3522841)) (node (lf 24741763391523) (lf 14832771277) (lf 16040960235) (lf 3539287)) (node (lf 16040452267) (lf 103367511405016791359471638) (lf 132507191877809) (lf 102264782405656))))) (node (node (node (node (node (lf 872488965) (lf 116558433779736) (lf 872488965) (lf 872488965)) (lf 26941189365801) (lf 999917878962176150) (lf 1085498367919390896)) (node (node (lf 1728661) (lf 125357211287616) (lf 1728661) (lf 1728661)) (lf 68723570860061) (lf 139103053766813) (lf 8523735135)) (node (node (lf 85837127663781805736230924) (lf 139654083887216) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 55531042086981) (lf 130307766132963) (lf 3457315)) (node (lf 55528088969221) (lf 13758931085) (lf 16846282987) (lf 3514795))) (node (node (node (lf 79790579942186610048679940) (lf 123155772080156) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 132504104607889) (lf 48933972287513) (lf 811059)) (node (node (lf 14295441557) (lf 117661166649416) (lf 14295441557) (lf 14295441557)) (lf 139101174472861) (lf 69825498701855) (lf 1024097)) (node (lf 10805829783) (lf 98531217785703672605851654) (lf 108203214755541699262988326) (lf 3309873)) (node (lf 31338833174537) (lf 101553901350691461298487312) (lf 68726792233005) (lf 3309933))) (node (node (node (lf 94568470151309) (lf 15301640232) (lf 94568470151309) (lf 94568470151309)) (lf 104465954029718) (lf 1008925627905638600) (lf 8523800679)) (node (node (lf 18143619768329) (lf 16107044943) (lf 18143619768329) (lf 18143619768329)) (lf 17114341567) (lf 123710025212113) (lf 3350935)) (node (lf 53330676293661) (lf 128106595147973) (lf 7584161895) (lf 3342663)) (node (lf 59926403964941) (lf 14430150867) (lf 130307497500845) (lf 3449251))) (node (node (node (lf 3288473609) (lf 139649520484396) (lf 3288473609) (lf 3288473609)) (lf 94902964506261946789871642) (lf 1810525) (lf 16846250171)) (node (node (lf 7969822186296669536392) (lf 131955757547606) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115557171377) (lf 6778806307) (lf 3244303)) (node (lf 123708011454609) (lf 1794255) (lf 132506789404901) (lf 3342673)) (node (lf 7449485359) (lf 121510330785989) (lf 140203773485231) (lf 1695751)))) (node (node (node (node (lf 4630814725) (lf 126454038577176) (lf 4630814725) (lf 4630814725)) (lf 26941055115281) (lf 1777753) (lf 1007733)) (node (node (lf 1220629) (lf 139650862661696) (lf 1220629) (lf 1220629)) (lf 68723570745373) (lf 139103322218701) (lf 140203773386943)) (node (lf 8117288054694580748428) (lf 97926681115943859833552900) (lf 125909316706469) (lf 3326247)) (node (lf 1368103) (lf 8707854109071898083468) (lf 1941613) (lf 3457381))) (node (node (node (lf 10201727113) (lf 138548935098396) (lf 10201727113) (lf 10201727113)) (lf 12685090981) (lf 6510288921) (lf 2056403)) (node (node (lf 1252017190694215686) (lf 131954818023496) (lf 1252017190694215686) (lf 1252017190694215686)) (lf 9298023808194401632412) (lf 123710025195679) (lf 925761)) (node (lf 12819095703) (lf 126457663258823) (lf 131407143526599) (lf 3350935)) (node (lf 89464347826474012186542088) (lf 123709085556881) (lf 132507057873069) (lf 3285391))) (node (node (node (lf 647185) (lf 17046683688) (lf 647185) (lf 647185)) (lf 12752044182) (lf 6376104027) (lf 8389615707)) (node (node (lf 84628054252200188107210760) (lf 17046683727) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 17114325167) (lf 123710025113761) (lf 3482023)) (node (lf 123705863954589) (lf 8560262142083443769540) (lf 7047274537) (lf 3457353)) (node (lf 59926403915789) (lf 1761491) (lf 1957999) (lf 3187075))) (node (node (node (lf 10805715085) (lf 117660227125306) (lf 10805715085) (lf 10805715085)) (lf 94905178115550791936065562) (lf 68725718605853) (lf 8389500989)) (node (node (lf 50031738724379) (lf 126458870415456) (lf 50031738724379) (lf 50031738724379)) (lf 869299194305052832) (lf 15504023779) (lf 3227927)) (node (lf 8265006124671624741008) (lf 1679437) (lf 128108541542600) (lf 3473749)) (node (lf 91277957943850287122169894) (lf 990910679573217428) (lf 1974385) (lf 15301640199)))) (node (node (node (node (lf 319495) (lf 10469310492) (lf 319495) (lf 319495)) (lf 62126769446953) (lf 6510288983) (lf 1007735)) (node (node (lf 46731190509573) (lf 15033172035) (lf 46731190509573) (lf 46731190509573)) (lf 12685107357) (lf 121510330736797) (lf 140203706269886)) (node (lf 8117414157133615890572) (lf 125908377247941) (lf 1062977070778040516) (lf 3506473)) (node (lf 10846892702916925472774) (lf 778319) (lf 59930565189677) (lf 3408231))) (node (node (node (lf 24740957921293) (lf 12885426216) (lf 24740957921293) (lf 24740957921293)) (lf 103366442385556) (lf 119311441764505) (lf 958565)) (node (node (lf 10671562903) (lf 14228774996) (lf 10671562903) (lf 10671562903)) (lf 69823216705583) (lf 140202699612375) (lf 3187075)) (node (lf 1318945) (lf 40136939708425) (lf 1071984270166999206) (lf 3522881)) (node (lf 32438613270563) (lf 132505178546321) (lf 139104396091621) (lf 3457393))) (node (node (node (lf 1302673) (lf 11543371820) (lf 1302673) (lf 1302673)) (lf 4362543129) (lf 16846135515) (lf 8255135803)) (node (node (lf 119307280507017) (lf 125358553464916) (lf 119307280507017) (lf 119307280507017)) (lf 4362592317) (lf 1013431976714764496) (lf 3178761)) (node (lf 88521223381137) (lf 8560262142083443753096) (lf 62129454227497) (lf 3195211)) (node (lf 103915728511147) (lf 46734814781461) (lf 110621361574202983892762670) (lf 3416479))) (node (node (node (lf 11879456905) (lf 139650460008506) (lf 11879456905) (lf 11879456905)) (lf 1126004373065261210) (lf 68725718556701) (lf 139105067049149)) (node (node (lf 14698127515) (lf 126459138850916) (lf 14698127515) (lf 14698127515)) (lf 581699) (lf 1876069) (lf 3424537)) (node (lf 3422871587) (lf 5167947789) (lf 7449960547) (lf 3408215)) (node (lf 16040468655) (lf 1761367) (lf 132507192107185) (lf 85772107743256)))) (node (node (node (node (lf 40134925950981) (lf 109961632350236) (lf 40134925950981) (lf 40134925950981)) (lf 132504104607919) (lf 53332287332425) (lf 1007715)) (node (node (lf 14295474325) (lf 17046683715) (lf 14295474325) (lf 14295474325)) (lf 12953559197) (lf 9298167940976811278492) (lf 1040481)) (node (lf 6375596059) (lf 125358554316997) (lf 1062977070777794724) (lf 3359023)) (node (lf 31338833174565) (lf 1827023) (lf 68727060930605) (lf 3539303))) (node (node (node (lf 95118293082253) (lf 1695784) (lf 95118293082253) (lf 95118293082253)) (lf 12617810068) (lf 123709622493385) (lf 7852564565)) (node (node (lf 14429708439) (lf 15034081376) (lf 14429708439) (lf 14429708439)) (lf 106115691405471) (lf 9371954918371161129118) (lf 3252619)) (node (lf 18143888220177) (lf 99135754527527676485877768) (lf 1908841) (lf 3293509)) (node (lf 102266259734699) (lf 1728595) (lf 139104396091565) (lf 3252619))) (node (node (node (lf 1695919) (lf 123156845821996) (lf 1695919) (lf 1695919)) (lf 12953526425) (lf 14967070875) (lf 16980598971)) (node (node (lf 119309428007061) (lf 139652204838996) (lf 119309428007061) (lf 119309428007061)) (lf 4362543153) (lf 1013430876934635680) (lf 3326217)) (node (lf 123708011454621) (lf 12175328519692063703106) (lf 7584161865) (lf 3342667)) (node (lf 8707709976289488486540) (lf 102762974708232082422267924) (lf 140203907735783) (lf 3506559))) (node (node (node (lf 14027202705) (lf 13893107776) (lf 14027202705) (lf 14027202705)) (lf 35738222026781) (lf 139103322218715) (lf 139104999932092)) (node (node (lf 85835946946058649289785356) (lf 131956831289446) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 55530505183301) (lf 107598678076773038304280612) (lf 3277083)) (node (lf 55528088969251) (lf 15906513101) (lf 15906726115) (lf 3359067)) (node (lf 12819226791) (lf 103367511432038939215052822) (lf 132507057856689) (lf 105563317338136))))) (node (node (node (node (node (lf 4630585349) (lf 117657945423896) (lf 4630585349) (lf 4630585349)) (lf 35737416622125) (lf 972895731106496662) (lf 1085498367650955440)) (node (node (lf 1269911) (lf 126456722931776) (lf 1269911) (lf 1269911)) (lf 35738221912093) (lf 123709890928845) (lf 115457101795695841518534718)) (node (node (lf 121506840682651) (lf 139654889193596) (lf 121506840682651) (lf 121506840682651)) (lf 55531042021381) (lf 128108474425509) (lf 3211559)) (node (lf 55528357404677) (lf 15906611405) (lf 16040943787) (lf 3375461))) (node (node (node (lf 79791760533807327459983364) (lf 125354795368476) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 864788446912544912) (lf 5973385241) (lf 679987)) (node (node (lf 14295474325) (lf 123158724870216) (lf 14295474325) (lf 14295474325)) (lf 12684992669) (lf 52232909938719) (lf 1024065)) (node (lf 12819112095) (lf 98531217821735768159698950) (lf 108203214782563847118569510) (lf 3359035)) (node (lf 89462576903014139050622984) (lf 123709085556937) (lf 110016824881924623630434348) (lf 3162479))) (node (node (node (lf 112160656195725) (lf 15435874344) (lf 112160656195725) (lf 112160656195725)) (lf 12752191654) (lf 977398781112287384) (lf 7986798679)) (node (node (lf 31337759301641) (lf 16107823216) (lf 31337759301641) (lf 31337759301641)) (lf 140200686117039) (lf 123710025212065) (lf 3391749)) (node (lf 35736342700049) (lf 119311039013063) (lf 62129454243913) (lf 3375433)) (node (lf 26941055082509) (lf 14698586323) (lf 139104127393965) (lf 3473785))) (node (node (node (lf 5435957257) (lf 105565599039546) (lf 5435957257) (lf 5435957257)) (lf 94905178124558541550665770) (lf 53332555817045) (lf 16846119099)) (node (node (lf 7969822190145161576584) (lf 138552827412566) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115557105825) (lf 7181492323) (lf 3260687)) (node (lf 7084274890716363292816) (lf 1925327) (lf 128108608659657) (lf 3375445)) (node (lf 4228243495) (lf 121510330671253) (lf 140203773452463) (lf 14227767303)))) (node (node (node (node (lf 78582687194285503361908741) (lf 131951596797976) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 62125695672361) (lf 48934106603593) (lf 958563)) (node (node (lf 15944596496389) (lf 13422362691) (lf 15944596496389) (lf 15944596496389)) (lf 12953559227) (lf 123709890863261) (lf 140204511707358)) (node (lf 8117414157133615939732) (lf 117111747322053) (lf 130307766132901) (lf 3408169)) (node (lf 56627600613411) (lf 1695823) (lf 62129722712165) (lf 3506533))) (node (node (node (lf 13422952585) (lf 139648446742556) (lf 13422952585) (lf 13422952585)) (lf 12685090965) (lf 5973286937) (lf 1859795)) (node (node (lf 1252047977422446598) (lf 138551887888456) (lf 1252047977422446598) (lf 1252047977422446598)) (lf 1564735) (lf 140202833862871) (lf 794689)) (node (lf 14966579351) (lf 126458200178887) (lf 127008828350631) (lf 3375425)) (node (lf 89464347826477860678582280) (lf 132505178579089) (lf 139104127639781) (lf 3309935))) (node (node (node (lf 647199) (lf 102266124582956) (lf 647199) (lf 647199)) (lf 1515577) (lf 104576584825608357357961242) (lf 8389615675)) (node (node (lf 84628054252200188107194376) (lf 17047347326) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 17114325151) (lf 123709890961617) (lf 3514795)) (node (lf 106113677910169) (lf 7969930299079227113608) (lf 57731273269289) (lf 3490121)) (node (lf 90671650296583557193433100) (lf 1794259) (lf 62129856929895) (lf 3219847))) (node (node (node (lf 11879456909) (lf 123157785346106) (lf 11879456909) (lf 11879456909)) (lf 94905178124557991190806554) (lf 53332555767837) (lf 114852565098911132447113276)) (node (node (lf 1270046982769180699) (lf 131956428636256) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 869299194036617376) (lf 15772459235) (lf 3277079)) (node (lf 8265006124671490523280) (lf 5436448837) (lf 1925227) (lf 3490133)) (node (lf 11879702699) (lf 972894631594852500) (lf 111225344864161882050265136) (lf 16107044871)))) (node (node (node (node (lf 581639) (lf 94568469331996) (lf 581639) (lf 581639)) (lf 91882494649641645491191824) (lf 5973401673) (lf 974947)) (node (node (lf 1253525) (lf 15301640259) (lf 1253525) (lf 1253525)) (lf 16980091067) (lf 139103053717661) (lf 1040509)) (node (lf 2214846487) (lf 116561924391109) (lf 1062977070778040484) (lf 3522857)) (node (lf 10847144907794593103878) (lf 909391) (lf 68726792478765) (lf 3424615))) (node (node (node (lf 24740957888517) (lf 548904) (lf 24740957888517) (lf 24740957888517)) (lf 12617973924) (lf 123709622509769) (lf 958549)) (node (node (lf 14429659287) (lf 14362001487) (lf 14429659287) (lf 14429659287)) (lf 11732696719620923834398) (lf 140202699612319) (lf 3195139)) (node (lf 18144022470681) (lf 57729259970569) (lf 1044962122311188646) (lf 3547567)) (node (lf 58827831877675) (lf 132506252353681) (lf 132507057823949) (lf 3482023))) (node (node (node (lf 1433745) (lf 13892943916) (lf 1433745) (lf 1433745)) (lf 3825541145) (lf 14832853147) (lf 17114833147)) (node (node (lf 101715631349909) (lf 126458065109076) (lf 101715631349909) (lf 101715631349909)) (lf 4362592305) (lf 1013431976714764448) (lf 3211529)) (node (lf 123705863938201) (lf 647245) (lf 7047258185) (lf 3244363)) (node (lf 103915728511141) (lf 102762974726248130400632900) (lf 132507192090855) (lf 3441021))) (node (node (node (lf 14026940553) (lf 12885450816) (lf 14026940553) (lf 14026940553)) (lf 1126003273486385306) (lf 68725718491165) (lf 139104127525053)) (node (node (lf 981886983952629915) (lf 131956697071716) (lf 981886983952629915) (lf 981886983952629915)) (lf 680003) (lf 59930430971973) (lf 3473689)) (node (lf 87650737709102135901454371) (lf 7315628109) (lf 7449960491) (lf 3473751)) (node (lf 11745452199) (lf 103367511432038939215151174) (lf 132507192074449) (lf 10200875032)))) (node (node (node (node (lf 22541666230281) (lf 13892812828) (lf 22541666230281) (lf 22541666230281)) (lf 106114751766673) (lf 6510288981) (lf 1007699)) (node (node (lf 1745045) (lf 13422420040) (lf 1745045) (lf 1745045)) (lf 16980123837) (lf 9298154428528259072156) (lf 1040449)) (node (lf 4228112407) (lf 1630279) (lf 1892455) (lf 3440943)) (node (lf 22542605918217) (lf 1958095) (lf 68726792429645) (lf 3441003))) (node (node (node (lf 112710479126669) (lf 14227767336) (lf 112710479126669) (lf 112710479126669)) (lf 12819308711) (lf 123709622493337) (lf 1040503)) (node (node (lf 1253401) (lf 15301640271) (lf 1253401) (lf 1253401)) (lf 140200686117051) (lf 9371950412022486253726) (lf 3260675)) (node (lf 35736342732825) (lf 99135754527527676485861384) (lf 7047274597) (lf 3342661)) (node (lf 128654538801323) (lf 5839167571) (lf 132507057627309) (lf 3375481))) (node (node (node (lf 113261375897744) (lf 125355869110316) (lf 113261375897744) (lf 113261375897744)) (lf 12953526425) (lf 14698569883) (lf 17114816747)) (node (node (lf 119309428072601) (lf 123159664394326) (lf 119309428072601) (lf 119309428072601)) (lf 96716463925156082222497824) (lf 1859683) (lf 3178765)) (node (lf 106113677861009) (lf 1695949) (lf 7584161833) (lf 3178833)) (node (lf 8707709976289488437388) (lf 102762974726246480931749908) (lf 132507192058031) (lf 327687))) (node (node (node (lf 7674638256168252833928) (lf 116561118134336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 68723839311931) (lf 123709890977949) (lf 1139548160517701820)) (node (node (lf 85837127663781805736280084) (lf 138553901154406) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 55531042054213) (lf 107598382910851810972958756) (lf 3391773)) (node (lf 55528357404707) (lf 14027432077) (lf 16846266603) (lf 3490139)) (node (lf 16040452263) (lf 122610110881991) (lf 132507057660081) (lf 109961363914776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24262a8853f11f9 0x242447a854511ed 0x242e18983e891eb 0x2436468841511a5) (w 0x243e20a842d100d 0x2446242849906d5 0xf661ec861107c1 0x244e0ad814d00bd)) (q (w 0x245632f866106d5 0x136a48bc7d50f81 0x127a48cc3b702ca 0xa7c33d491b86d2) (w 0x1aec3de8756923b 0xdaa48fc00306ba 0x1da2490c47d091a 0x153441c49238faa))) (q (q (w 0x124c1b548ab9156 0x1b4439a49258902 0x249e1e5840a8e6b 0x1aea494c7b70f19) (w 0x1b8a495c0030d7a 0xc02986b70f9e 0x1f0c3e28732925b 0x24c60c5823a925f)) (q (w 0x66c499c0810495 0x1e4e3ed8792926b 0x13cc31849378f0e 0x24ee058824a9273) (w 0xedc26c493d84b6 0x1f4e3ea87d2927f 0x250623d848706d5 0x1dba4a1c1c103b9)))) (q (q (q (w 0x80c304476f8d9e 0x16e40c48516928b 0x252617d83dc928f 0x17a4a5c47f09b1) (w 0x253e0a9894d82ca 0x1b1602986c50dd5 0x1b52375c0a70479 0x14c01486e10f9a)) (q (w 0x6a40bc85168053 0x254610185f90bea 0xfb24a9c7b90c51 0x255e04c89558792) (w 0x100a4acc7d50de5 0xa2443c495b878a 0x257e20d88a492bb 0x88c0ef80710c11))) (q (q (w 0x17041b549618b72 0xf961f2863092c7 0x1efa4b2c3c90c61 0xf9428d49678f26) (w 0x1f0a1f2c92509de 0x2a412449698f8a 0x29414f823892d7 0x25be058824892db)) (q (w 0x1f143cb4971855e 0x25ce04f823a8f2f 0x8e24bac50d0c61 0xf142034977813e) (w 0x25ee32b867a92f3 0xfb24bec4970cf9 0xda424e497f8916 0x1b8c3e78754893b))))) (q (q (q (q (w 0x1a024c0c05306ba 0x21431849838702 0x261e04b823a930b 0x92c12481fd0335) (w 0x258e2d789629313 0x262e32b84ab0cf2 0x1e2a4c6c25f1069 0xf24045478b8f8a)) (q (w 0x264631783e8931f 0xf744c9c9230f81 0x265e14d8236932b 0x19224ccc5c30cf5) (w 0x264c324499b8f82 0x267e04b8238933b 0xf824d0c09f131d 0xf721f0c46f083e))) (q (q (w 0x269620889a3877e 0x19ec34086591249 0x26a61e383ec934f 0x9d24d5c5bd0cf5) (w 0x26741f049ad857e 0x1f543c443e1883e 0x245e48b8788935f 0xd4a380c6d10e01)) (q (w 0x17a4d8c3990736 0x26d60f989b3824e 0x26de3c687b70ed9 0x1a4215ec2bd00bd) (w 0x14fc28049b9858a 0x1edc3ec49bb89c2 0x26f61e483ee8fb3 0x1f1a4dfc329080d)))) (q (q (q (w 0x177434849c18d9a 0x271632b86789387 0x8da4e3c5e100bd 0xe0433c49c98552) (w 0xb3c12449cb8706 0x16342328678939b 0x27463ea86fe939f 0x17a4e9c4ed0a29)) (q (w 0xae412449d583f2 0xb1c164805e93af 0x1abc35688ee93b3 0x277632d836a93b7) (w 0xe9c26e49df8cb2 0x278e165824893c3 0x27524f2c4df0a01 0x275613a8277024e))) (q (q (w 0x241a15dc2bb0579 0xfb215ec65d0cc6 0x10124f3c497078a 0x12bc34949e98c5a) (w 0x27b632b869293d7 0x9d24f7c27b10e5 0x1d541ae49f18526 0x27d6194840a93e7)) (q (w 0x10124fbc3130a29 0x96c11c49f9877a 0x27f60b182f093f7 0x1f5c3b5c7c50ed5) (w 0x2806328826693ff 0x280e19d80670671 0x13ea502c3bf07f1 0x5ba2b8c5710aea)))))) (q (q (q (q (q (w 0x27720b5c16b00aa 0x1a0433e85ab0b76 0x18d427084fc82df 0x18a41e984fa8aeb) (w 0x1ad43a9835c87a7 0x1e40fa805e8d6b 0x2084211881c8ea7 0x27b616289ec93bb)) (q (w 0x1ab4351881b105a 0x20bc3218823095e 0x109c4104a078d36 0x13540b184870fea) (w 0x282620683ab09b6 0x1784164891900bd 0x282448a868f0d26 0x17a48cc40d103e))) (q (q (w 0x135c26a8127076e 0x1a4c2f085d91242 0x1a9c41686570d1e 0x103440f89191036) (w 0xecc24489dc9233 0x17c0b284db09ae 0x1a3c34982010592 0x1a8c40d882d0cae)) (q (w 0x12bc48c882b0d5a 0xdaa48cc40d103e 0x2cc20249dd8b76 0xfa2505c3c51413) (w 0x2836492836b1396 0x1814507c3b500bd 0x25ec34882e1058e 0x12d450685ab0bb2)))) (q (q (q (w 0xf1432b8a0b0972 0x206c416881d0fea 0x10a421688211056 0x107c35586af0d4a) (w 0x103440f8919104a 0x19e42d589dc9233 0x12403f4a0b8912 0x1a42506c2250056)) (q (w 0x283402f8a11858e 0x17a506c81f0b5a 0x1812509c225043a 0x250450985d9141a) (w 0x206c0b184dd090e 0xec4505882d0d4e 0x250625984ab103e 0x1224506c29f0cf9))) (q (q (w 0x1ab4351881b105a 0x1fd420689411056 0x208420b881d0836 0x208c20a88250822) (w 0xfa24a0c6491232 0x18b448a8487061e 0x285e356882a942b 0x13540b183b11036)) (q (w 0x58c26d4a1989ae 0x20ac40d8a1b8762 0x122441686a30d4e 0x208450a89411432) (w 0x104441287f5103a 0x208c20a841b082e 0x1924206881f1232 0x1fd450d881c9233))))) (q (q (q (q (w 0x250620684270846 0xec43fa842f1039 0x122426b84d502c6 0x250620689411042) (w 0xde450ac65906d5 0x58c1f48a0b09ba 0x1fd424483c50952 0x105c21788211046)) (q (w 0x2504206881f0846 0x124151867a9433 0x176c02f802b00fe 0x208c2588a130c0a) (w 0x208432c85ab0822 0x13742448921091a 0x2504206881f02c6 0x286e50c881d0762))) (q (q (w 0xfa4505830f1429 0x208c24483c50952 0x1fd4213841b1042 0x250450c881d1436) (w 0x206c412882b105a 0x1a7c34e869b0d2e 0x19242068919105e 0x1a9c40d4919903e)) (q (w 0x1a5432b82c5105a 0x12bc41585dd0d1e 0x20a431f882f140e 0x246432188230c82) (w 0x270e32b89c29283 0x206c416882b058a 0x209435786a50d56 0x190441788291282)))) (q (q (q (w 0x207248cc9190c7e 0x16d41da88270aae 0x17c50986030c0e 0x14f440f82c70592) (w 0x153440a49418d22 0x25042ee8a079052 0x282e34e882e9283 0x282a4a0c9191282)) (q (w 0x20524a0c9410cae 0x28564138a0b8ab2 0x14cc50cc62b0d21 0x1a944164a1b858a) (w 0x20524a0c941143b 0x206a50fc81d0ac6 0x25064a08a218d5e 0x2464511c55f1029))) (q (q (w 0x28944a0882a944b 0x16a427785149283 0x289e0b184dc944b 0x17a514c4ab0d1d) (w 0x288c4154a2b816a 0x175c27885329447 0x28be34d882e945b 0x28c62eb85e31056)) (q (w 0x14ca519c5ab0c01 0x246429e84f11462 0x246251ac919140e 0x4a44a64a379446) (w 0x206c49084d509ba 0x20bc34b869f105a 0x253640f85df0bba 0x206c4908a270059))))))) (q (q (q (q (q (q (w 0x207c34b869f105a 0x24545144a2780ea 0xe0c1b58a27105e 0xd4c4a686010c0e) (w 0x207c51b83b1069a 0x24644a088250a7a 0x245648c8a07146a 0x271e0a98165138d)) (q (w 0x1a9c26d882f1036 0xdac41684a90d2e 0x14fc41385b70b6a 0x15ec4a68829065e) (w 0x14f440f86070c12 0x16ac2eb8600929b 0x20bc34b882d1242 0x136c26e88290966))) (q (q (w 0x284c40a81530a9a 0x28ca513c53d103e 0x16ec3004a378bb2 0x12cc255875306d6) (w 0x28dc49084d509ba 0x1a9c34f882d105e 0xec44a68a271036 0x2504412853d103e)) (q (w 0x246451189151232 0x17c1d984d8922b 0x1a4c2f382c905c6 0x1ab4414881b0d1e) (w 0x262c2da882b0a8a 0x209440f86790cfa 0x285432b89191282 0xc441b5494d9232)))) (q (q (q (w 0x19e4315865b0a2a 0x20ac50588270b6a 0x24844a6882f0d36 0x2504412853d103e) (w 0x16bc28a494d9232 0x28cc4158551104e 0xd0c19784f11462 0x207c4a68a35068e)) (q (w 0x209448a84370a7a 0x1a521a3c9191282 0x181c50982c90966 0x206c1d88a070bba) (w 0x1a5c353882b105e 0x207c1a3882d0d46 0x250441289190a7a 0x206a1a3c919143e))) (q (q (w 0x1ab432d8915941a 0x1704415836b124a 0xa7c4bd49198b5e 0x25361e383f09283) (w 0x24524c5c29f1035 0x16d448c49158d5a 0x209c319882d103e 0xd1c31b88210c6a)) (q (w 0x281e04f83f09233 0x146c315862f07ca 0x18cc416881f1232 0x18dc4108635104e) (w 0x277c33c43e5868e 0x208431a8827062a 0xd1c319882d0c6e 0xa7c5104919903e))))) (q (q (q (q (w 0x12241f38825047a 0x20841f28633105a 0x20aa505c3470c6e 0x282c48c85b5122a) (w 0x207c1f2831513be 0x18d44138633105a 0xf961a386371042 0xf241f885131231)) (q (w 0x18d441383e5013e 0xf961a386371042 0x207c357898b134d 0x122449288250b5e) (w 0x20b4413882107ca 0xd1c31986350c6e 0xc541f44347903e 0x4a403c805e87cb))) (q (q (w 0x1dce3ed8772922b 0x277a48cc4811299 0x25360b7867b0702 0x13b419485670a6d) (w 0x19ec32c89209317 0x11f433e4a0b8d02 0xa7c50589630cb6 0x285605b824a92c7)) (q (w 0x287e337861d09f9 0x18ac27789210cf1 0xaa435389069443 0xfaa511c20b10ca) (w 0x2374117843d061e 0x18b44ef846b048e 0x168c2ca867906ba 0x233c44e88cd0b1a)))) (q (q (q (w 0xfae23282a910ca 0x13f42ba84e5032d 0x9b40ba8002944f 0x19540768101038a) (w 0x168c2ca83eb06ba 0x1adc3aa8709144e 0x1b8c37286b90d7a 0x21d443282b300a6)) (q (w 0x241c47982970552 0xabc0f3818d1162 0x7c00d86a70d5e 0x6c416f81a90046) (w 0x1fcc46682791446 0x1b4c393813f113a 0x1b243c486ff0f7e 0x1f0c36587330f82))) (q (q (w 0x19243e386cd0e26 0x1e1437c41758ab2 0x324136c7c9038b 0x7060fb81c087d7) (w 0x1d6235cc04303bd 0x6c2360c35d0d82 0x110c4f046ff8302 0x1d6649081630eab)) (q (w 0x1922511c3110a29 0x19042118a278a96 0x28d632089009463 0x109c47987591025) (w 0x28ee01180ce9473 0xbec1ec4a3d884a 0x29060a08a3a947f 0x1a02521c0b70491)))))) (q (q (q (q (q (w 0xf62522c911054a 0xbfc4d14a4785fe 0x1ac635889049493 0xf72523c41d148d) (w 0x13f2525c5010c46 0x140a526c4e10b36 0x204a2a9c2ff0aa6 0x138427d4a4f812e)) (q (w 0x294e4d7870e94a3 0x8440c181b10a06 0x16ec2e3890510ca 0x25643b44a558b1a) (w 0x52452380cf12b3 0x282c34088f308ca 0x1bda52bc425119e 0x292a52cc7130f6e))) (q (q (w 0x296e31e87690f12 0x2232527c257149d 0x282c47986af04b2 0x195c467823714bb) (w 0x192430b850094bf 0x223443282530306 0xf72530c29f0552 0x1b34324876d0c32)) (q (w 0x2984446878d04a6 0x18f432b8a5f053e 0x29862ca891e94bf 0x2972531c6ad1209) (w 0x1d5c1ae4a5d919e 0x1aec23586bd0eaf 0x138c272800307ae 0x296c28080950c46)))) (q (q (q (w 0x1aee3c487690c7a 0x6344748a151025 0x6c40d486430046 0x1af6129820b0c92) (w 0x189c1e08a6107a5 0x61c0bf86190c46 0x1e2435d83dd07b2 0x1b4c36487b90ed2)) (q (w 0xf4e31e87bf0f82 0x20ba369c0bb0495 0x96c15588130122 0x195c046823b047a) (w 0x297c1e988648f73 0xaac33982a9105e 0x22743f988cd0c96 0x195c46789df06da))) (q (q (w 0x8c52a8a5687a7 0x96412d888d1026 0x277c3dc83d3046e 0x108c17f863d119e) (w 0xf723dcc657109a 0x185c30c8501136e 0x296c36487c10c92 0x24443404a578c7a)) (q (w 0x8c0488a55105e 0x96412d888d1026 0x233c4ef86590472 0x23417f863d0cae) (w 0x1c3c3e086bc94ab 0x20bc43286bb0d92 0xaac154822d111a 0x5e452b8a55053e))))) (q (q (q (q (w 0x22743f988cd0f72 0x18f446789df06da 0x195c426842305fe 0x223414f899e8d77) (w 0x93c12b82531026 0x1aee32b884d0d76 0x21323dcc2511099 0x1aee32b86bb0ab6)) (q (w 0x1f241ed86190c91 0x1be436486cf0ed2 0x204c12b8a410de6 0x18dc11c899f011a) (w 0x2445204a558846 0x297e357888c94b7 0x14f44268a5d14a9 0xe04479882f0a2a))) (q (q (w 0x1a0450584651222 0x23ec2e086590c56 0x195c46789df0d76 0x1f24518890094ab) (w 0x1be448286cf0aca 0x93c01180cf0d5a 0x96c409813f0122 0x145c42686370846)) (q (w 0x204a367c62b045a 0x4d409f84dd0872 0x25c64b882de8df3 0x5e4530c5650a2d) (w 0x1f0c51886bd1202 0x25c439986cb0e22 0x18dc31586ad120a 0x213410582530ac6)))) (q (q (q (w 0x9e4155882f0d9e 0x1aec47d85c10846 0xa7c44688cf13be 0x195c52a82a910ca) (w 0x5e4530890492e3 0x28c435e86ad1202 0x18dc31587110f86 0x1af612985630846)) (q (w 0x23a4321899d1349 0xbec1bc808d0df2 0x18dc315851b0476 0x3823e1c14511e6) (w 0x6c400c8a658162 0x94c3e386cd0e26 0x23a41d586f894cf 0x19243568643120a))) (q (q (w 0x1f0c0bc823314ce 0x25c409a814511e6 0x82c12985630c6e 0xaac41786cf109a) (w 0x23ec2e084230cea 0x223446789df0d76 0x29541548865053e 0x1c4c0d746f98cae)) (q (w 0x1bdc12386cd031a 0x8c16f80cf055e 0x1be44098091027e 0x82c35e86cb0e66) (w 0x1b3c426856304a6 0xaa4446882f10ca 0x295413c829f0556 0x1aec47d85c10846)))))))) (q (q (q (q (q (q (q (w 0x1aee32b88cf13be 0x1c4235ec1890479 0x267c40946cf8f8a 0x8e237cc24f04ae) (w 0x63412c824b0102 0x107c4b188f28f87 0x1c4c36687c70c92 0x83c37c87c30352)) (q (w 0x241443286370c82 0x15ac0bc81891202 0x145428d853d0ace 0x277c31585c10622) (w 0x195c35d88b1119e 0x2341ed46f9853e 0x192452e86190472 0x282c23288f3083e))) (q (q (w 0x1da432b88cf0d02 0x1b343e3870f0d92 0x107c51c49638e26 0x163427e86170c92) (w 0x233c4ef865912c6 0xa7c32b86bb1162 0x1c3c36487890c7a 0x258e38986cd0f8e)) (q (w 0x6a44b8c29f0f85 0x258e37c88fb12c6 0xefc324899307b5 0x29564748a398c86) (w 0x258e32b817912c5 0xe240b480571285 0x62c2e386811416 0x2414107886494bb)))) (q (q (q (w 0x2444522816f0b8e 0x11bc52a4a67919e 0x23cc25e8405083e 0x29743ac80d101b2) (w 0xbc40938a67105e 0x196c32c862d05d2 0x18f446789df0cba 0x258c11c808d0406)) (q (w 0xa7c37c88fb0ab2 0x36632b86bb1162 0x36237cc62309f9 0x96411b40d984b2) (w 0x36614f80d90eb3 0x93c11c8657149d 0x92206cc29f01b2 0x20449a824b03fa))) (q (q (w 0x1e2437c83da926b 0x2132364c6c90ed2 0x204a06cc65701b2 0x1be609a813f0eaa) (w 0x2412059c0b30115 0x5be46786ad02de 0x5ba3b4c6af11e5 0x196435788f31242)) (q (w 0x195c06c888d119e 0x23ec2e08a228f13 0x277c315853d0ab2 0x213435d88b1119e) (w 0x96c50a49218cae 0x1b36366871292c7 0x24fc26e8437097d 0x7d4113805500f2))))) (q (q (q (q (w 0x298c511c6010c12 0x196c35788f3074e 0x1aec45888cf13be 0x293e32b80d9111a) (w 0x6c400c80b701c9 0xb7c1578a4294ab 0x295438886cb0e66 0x109c0ba46cb84a6)) (q (w 0x190436587119026 0x15ac2b488fb1202 0x94c25f86ad120a 0x13544f081290c6e) (w 0x197443a827d0cb6 0x36444688650416 0xaa4527853d109a 0x22c41d386730cea))) (q (q (w 0x195c46789df0d76 0x24142b588fa8d97 0x94c32186ad02ea 0x110c47488130c6e) (w 0x22c4365840d086e 0x213406c888d0d76 0x19d41548a4f0cae 0x233c4ef86f90ce6)) (q (w 0x36444686bb1162 0x8b43b486750cae 0x223441787890466 0x1b2e0bc865701b2) (w 0x223237cc09b0471 0x233c48880d902de 0x195c36582ab0cb2 0x1b2e4e0871282df)))) (q (q (q (w 0x1c42389c5c70d01 0x24040c1864104b6 0x288c2b5856911f6 0x22341298637119e) (w 0x23cc5318865109a 0xe32388c88d0d5e 0x5842038045068a 0x278440988e901a2)) (q (w 0x18b420684270822 0x5843aa40d1874e 0x5d41c68813008a 0x60c1e9864105f6) (w 0x15ac2b488fb1202 0x23406886ad120a 0xe9c388823b149e 0x20bc43286af11e6))) (q (q (w 0xaac33986750552 0x18dc12989210f12 0x22c446789df0cb6 0x213406c888d0d76) (w 0xfa2068c16f0cae 0x10fc06cc4dd06f2 0x3741f8416f8c5a 0x36206ec62d07d2)) (q (w 0xe0c4d340d98c5a 0x29c1a2c2ab07e2 0x18b4446813f105e 0x1964492825b1026) (w 0x233c4ef80d111ba 0x190c32443d38cae 0x10c445888e90ac6 0xf4a203c40d087a)))))) (q (q (q (q (q (w 0x20c08a43d384b2 0xa941c581118222 0x524417888d148a 0xa9609a88cf0282) (w 0xbac26c8131097d 0xf4c32d867306fa 0x249409a80d90862 0x277c06888dd0cb2)) (q (w 0x269a06cc657119e 0xa9447980d9053e 0x277c06888dd124a 0x36632b8659119e) (w 0x8e2152c2fb0675 0x4fc41782ab014e 0x34446e80d9111a 0xd1206cc3d30cae))) (q (q (w 0x364409862d0146 0x34446e8659124a 0xd1632b88cf13be 0x22321c5c0a50471) (w 0xd14417814512da 0x364409816f11e6 0x24944ef813507a6 0x233c32c80d111ba)) (q (w 0xa7c52f40d98cae 0xe0c4798145934e 0x2941f683f1087e 0x237449289df0c5a) (w 0x195c467865901a2 0xd16270852082df 0x269c1f882330a35 0x18ac1e9c5c1062a)))) (q (q (q (w 0x237449289df0c5a 0x195c467865901a2 0x277c1c181448ce7 0x195c06888dd119e) (w 0x2374492862d140e 0x195c467865901a2 0x34404f88dc828b 0x1b8c02946758cae)) (q (w 0x1b8e356888c8d77 0x1bea388c657053e 0x1f2c06786d18da2 0x95c20380230df7) (w 0x2344588635109a 0xfa41f8840d087a 0x18b438889a70706 0x34446e892513be))) (q (q (w 0x204c06c88cf0cb2 0x195c0a288f302de 0x21340c1817481b3 0x103421888e90c86) (w 0xaa443282ab105e 0x204c14f888d04aa 0x16ec505863502de 0x233c4ef80d9120a)) (q (w 0x34446e814511e6 0x27c1f640d98cae 0x249431680d9028b 0x233c32c80d111ba) (w 0xf4c47d40d98cae 0x277c316862b01b2 0x196406888dd124a 0x1bd206cc657119e))))) (q (q (q (q (w 0x10ac520416f8f8a 0xf4e3ec878c82eb 0x86610f821900bd 0x6ba203c3210a49) (w 0x27fc1ed442b831a 0x294237ac63b0cde 0x634125471185fe 0x1e2617f88b08eab)) (q (w 0x247a3c6c61f07b5 0x13ea3ecc4e709d2 0x103c17f83dd136e 0x7f44d94911877e) (w 0xfca490c24b0492 0x8f2492c48b087a 0x1d741ae49a78526 0xfcc1e284488ebb))) (q (q (w 0x1dcc3a349b387e2 0x14ca4e0c33907ee 0x264c1eb49e18bba 0x27fe16586909327) (w 0xfea36cc7bd0db1 0x1ef439d4a0b8152 0x1f3435980028e77 0x6fe2c381be8d67)) (q (w 0x1452511c4ed13c1 0x167447b4a418ad6 0xefc1fd459d8b42 0x293e30c83da948b) (w 0x29461cf83990c0d 0x1efa48dc3631235 0x2dc0734a558ee6 0xb34167805e94bb)))) (q (q (q (w 0x158c2a5884694bf 0xb0402f48479156 0xdec1a648ab8586 0x18fc51a4a678702) (w 0x114c2288402946b 0xe1c2bd836a94d3 0x38a535c6070c12 0xefc1ed4a6d811a)) (q (w 0x188c1ea850094df 0x10dc4f4869287ab 0x16b430249e9895e 0x3e424f4a718bb2) (w 0x29d62ee860694e7 0x16fc3024a778ad2 0x115422b827494f3 0x107c20888de94f7))) (q (q (w 0x107c213880894fb 0x177450c89e094ff 0x1b9e3d686e69433 0x1022540c0a901c5) (w 0xe6426d4a838652 0x178c3484a85873a 0x2a262ee8602950f 0x1472545c5570c91)) (q (w 0xe1c3024a8d8b72 0x2dc2044a8f86f6 0x2a4e2f086049523 0x1a8c54ac6971209) (w 0xe1c1c481dc952f 0x115422886929533 0x2a7605e82489537 0x2a7e2088427100d))))))) (q (q (q (q (q (q (w 0x9ca550c3cf0115 0x86c02f4aa38cca 0x1f6c4a9421b8446 0xec421b84d492a7) (w 0x1922553c4af154b 0x2ec1244aa98ac6 0x26d603c89b49557 0x140a393c7db0e4d)) (q (w 0x148a556c7c71252 0x157c47b4aaf8b9a 0xbfc19d4ab18ab2 0x1ade35b80029567) (w 0x14ca373c6e700a5 0xb141774ab58652 0x6fe0fd81be956f 0x12ea2f5c39f0bd5))) (q (q (w 0xe7425f44bb873a 0x12f61ce84bc897f 0x17a2486ca7d1219 0xe641dc45e9873e) (w 0xeee1cc83ba8773 0x1d4a48ac39d1229 0x4c0574753873e 0xe961c883a4815f)) (q (w 0xc8a1d1c3910745 0x5c1924323802e 0xc9e00b8326864b 0x9a012c0110049) (w 0xbcc18440278022 0xc36179830c8613 0xc2a2eac3970ba9 0xe5c2e9430b85e6)))) (q (q (q (w 0x2b600980ac8ba7 0x65a0cac0150329 0x18d44dd4197802a 0x269631b89a49377) (w 0x15d2518c6371461 0x18f42a945758a7e 0xf5630883d48aa7 0x28e2014c0110051)) (q (w 0x18f44884a398822 0x107620e8a5a9223 0xf823ecc2f90fb1 0x18f452543e18c6e) (w 0x29465288a6a9497 0xa361c6c30005 0x1b1c00740038d7e 0x1afe3728052801f))) (q (q (w 0x14a363c6e100a5 0x1c140bb40538dd2 0x5de38181768dc3 0x7b2372c71d03d9) (w 0x1c840f646e98e3e 0xd763ad835c83db 0x113a381c77f089d 0x1e7c2bc444f8efa)) (q (w 0x18a63dd86288af3 0x1b920bbc7db02ed 0x1f6c22746e58fb6 0x1c163db874c889f) (w 0x1ed238ec7b70f31 0x1edc370471f8f6e 0x1c863c2874e8dc3 0x1c0a3a6c7850ef1))))) (q (q (q (q (w 0x1f5400747038f0a 0x18a63ea8628801f 0x1c6a3a5c7c50e95 0x1cdc38b471b8e6e) (w 0x7b639b81ec8e2f 0x1e9a38cc7cd0e31 0x1f3436347378f9a 0x1ade3e786b68d8f)) (q (w 0x1d0a3a7c7cf13e5 0x1ef437647438f7a 0x1c263de87088ddb 0x1b6a001c7ad0005) (w 0x1e0c39e46db8f06 0x14e3c180528e7b 0x1b721aec78306b9 0x1cb438646dd8e5a))) (q (q (w 0x1b0e39686c28e1b 0xc92191c2f50645 0xbd4193432585ea 0xc8e1c98322864f) (w 0xc9a192c3930649 0xe6c19643278726 0xcae1cd832a865b 0x28e2197c39b065d)) (q (w 0x198c4d6472d8c6e 0xe1c1c183f08eb7 0x26604c80b28ef3 0x2ce01583b500fd) (w 0x1ffa3bec4ef0c61 0x229a3bfc42d0852 0x1dfe3bf8809085e 0x1e0e20b842f100d)))) (q (q (q (w 0x1e0e3c1895f0ffd 0x1e16409842f1161 0x243c46f841b1011 0x228421488bc8f33) (w 0x178c278858a8f3f 0x1eb61db86088f4f 0xfb23dac3b709b9 0x156442147b78c5a)) (q (w 0x178c29947bb91d6 0x1f160c181b08f7b 0x1f3613e8287109d 0x146428b8383062d) (w 0x205c13d88188f9f 0x18f452647cd8f9a 0x6cc49647d58306 0x740c0800e8fb7))) (q (q (w 0x3e04a80370602 0xca4299862f0805 0x257e2ad8ab2921f 0xdaa4d6c59b0aa5) (w 0x171c2d989f390fa 0x19f432d86811473 0x6c438b8750949b 0x215c4ee886094b7)) (q (w 0x83401a81d294d7 0x6d4274817694fb 0x8c2b081b089d3 0x128c25289808ac3) (w 0x12962de86808947 0x18c2559c4e10a49 0x147c0cd4ab9879a 0x2af617f85009577)))))) (q (q (q (q (q (w 0x26fa55fc1891391 0x11bc1ed49bf879a 0x2622210c4210122 0x1dcc3784ac18176) (w 0x52409f88249587 0x2b1e2bd85e8958b 0x234564c0a90195 0x5e40c6823b0496)) (q (w 0x13f2565c1b1035e 0x1b445654acd8306 0x248c5234acb8e2e 0x231c1b54acf8de6) (w 0x2b4e2de85c715a3 0x26bc3a44a6b94d6 0x2b5e19d850115ab 0x2442378acf0839))) (q (q (w 0x4c00880ca959f 0x2b66054824c8023 0x1ad436f4adb831a 0x1b7e155867c8d6b) (w 0x6a426f818d0a69 0x1044a14add89fa 0xc442b3851495bf 0x9640c5823695c3)) (q (w 0x29061888a4095c7 0x119e1e0846707b5 0x163e2c784e309f9 0x1be2572c53d0c11) (w 0xb0c5094ae7853a 0x2bae41e836a95d3 0x163c28183050e9d 0xf7418386b695db)))) (q (q (q (w 0x13941ea895295df 0x1bbc0574af182fa 0x8ac57846e78dce 0xf0422683da8ddf) (w 0x2bce10181a895e3 0x2bd617b82f307b9 0x3b42358af1089d 0x96437c444f8782)) (q (w 0x1b043c0847895e3 0xf6c1b883dc88f3 0x6c00681b086e3 0x170e2e188f68d83) (w 0x1e0615482ab102d 0x206a57bc2590471 0x6b257cc29f0556 0x6244754afb8046))) (q (q (w 0xa7c57b4afd90ba 0x277e40189de95ff 0x2142580c17d09f9 0xfe210ac20f042a) (w 0x2934428496b92d6 0x20ac2da8826949b 0x21842da885e9607 0x2c1e1d884d8960b)) (q (w 0x148a584c6431409 0x170a585c24d031a 0x23044ee45c38b7a 0x170456849dd91ee) (w 0x4f40674b0d8b6a 0xeac26c4b0f803e 0x27cc2dd88889623 0x2c5610681b09627))))) (q (q (q (q (w 0x19e24eecb0d13b9 0x22d41b54b178b6a 0x2c6e04d823c9633 0x92258ec8cb06d5) (w 0x2c8612c8b1f858a 0x2c8e12c82c5048d 0x16643a74b25831a 0x6ba2c7c58f15da)) (q (w 0x1afa0b8c1b102e2 0x9641754147828e 0x6c37f4599858a 0xbc457482ea8dff) (w 0xb1434a4ae984b2 0x8601080ce95db 0x16ec2d5865b15d5 0x2c9e14f8a0d0d02))) (q (q (w 0x2602594c3cb0c61 0x1fb645f88970fda 0x260244bc08d1291 0x145a008c01115ea) (w 0x2c024a4c4ed0ace 0x1b041854af589ca 0x47c08d826e8617 0xbdc17983d684df)) (q (w 0x2c0604d88248d83 0x2cae14e829b102d 0x2602596c42f1145 0x2602597c7ef1132) (w 0xf5a598c7f3113a 0x1c9410b4b338782 0xc1c0c28a4a8e4b 0x265a59ac9af1246)))) (q (q (q (w 0x139449549978312 0x197c3474b378eae 0x188c2924b398bb2 0x2cf627184fa9677) (w 0x6a259fc1170195 0x18a25a0c1e903ca 0x1812314c22b09ca 0x138c5664b438bb6)) (q (w 0x23f40c48948968b 0x251a4a4c8f7115a 0xca446f494789da 0x10dc26e4b47914e) (w 0x23cc45888e90762 0x2d2e1a086009693 0xefc1fd80a9163d 0xefc4b54b4d849e))) (q (q (w 0x2d461e78630969f 0x2d4e075813701fd 0x1db2537c41314dd 0x104c4d14b558e0a) (w 0x26fe05d89be9347 0x2d5e42e82a11049 0x944048813f1479 0x13ec31183d696b3)) (q (w 0x2a360c48a8c96b7 0xbc25aec5a11599 0x1be25afc2210536 0x173429046f9854e) (w 0xe8428a860109be 0x191c19d833d05f6 0x1a425b0c54f0642 0x18b42014b638bca))))))))) (q (q (q (q (q (q (q (q (w 0x2d9e31783ee96cb 0x29e611183af14f1 0x1afa496c0ab1259 0x9ba253c757094e) (w 0x96c1254b69836a 0x2d162ca8b4496d7 0x91c12481991455 0x33a515c25d1156)) (q (w 0xfa25b6c01b011e 0xec41aa4b6f8632 0x2dce17d834e96e3 0x140a5bac0f304e9) (w 0xbfc2ad8a47136e 0xea41c64a478c7a 0x1adc3a0832296ef 0xc8e30c83bf0a4a))) (q (q (w 0x1d060fe81ff0d21 0x2c5a5bcc44107dd 0xe0418c4b7b81b2 0x29640664b7d87da) (w 0x2e0639982de96ff 0x14525c1c74d0f35 0x16d433d894d0c56 0x2e161e28630929b)) (q (w 0x2b0e1fc8ac30191 0x5d63e586d102e9 0x15825c3c129097d 0xf5a2b0c7910e2e) (w 0x2e2627d89b7936e 0x1dd25c5c2010bd1 0xefc1ed83f71246 0x2e3e32c867a971b)))) (q (q (q (w 0x14925c8c08d15fd 0x1c74280833b033e 0x1dd43bb89af0e0a 0x196c240867c9727) (w 0x2e5e1908520972b 0x2e4e2a084e11725 0x182430081f50bd5 0x2e6e3c985209733)) (q (w 0x18c25cec48107d9 0x645b94b9f89e2 0xf141f44b738a02 0x14843c987469743) (w 0xefc1fb4ba38672 0x2e9e154899e974b 0xc725d4c3170a29 0x8641744bab8702))) (q (q (w 0x2ebe14d8758975b 0xbec27d4bb182f2 0x2ed60c68b6a9767 0x2eb25aacb55067d) (w 0x2eb60ac814b1156 0x1a525dbc1250491 0x4bc4e64bb983fe 0xb1450985f90d2a)) (q (w 0x2ef604f8af69777 0xbfc4e04bbf8536 0x2f0649183d69383 0x2b5627d8ad50671) (w 0x1ada375c2a70dd5 0xbec5b34bc38126 0x2f1e053897e978b 0x2f262c9817d123d))))) (q (q (q (q (w 0x25fa25ec4510979 0x271c34a497f8792 0x178434849c785de 0x2f36048872c9797) (w 0x26e24e6c0b51399 0x245c3244bcf8bb2 0x2a4a5e9c57517a3 0xbbc4e3894f099a)) (q (w 0x1a3c0988690938f 0x12bc3474a938bba 0x288e2b28a2297ab 0xbac1748bb70ea5) (w 0x2a4c5074bd7858a 0x52c02f4a0f94ee 0x175c27885348297 0x175c2788ab497b3))) (q (q (w 0x52e0ac814a97b7 0x19fa0acc5dd17a9 0x251a5eac4990b76 0x15944e949478aca) (w 0x7940f1852297bb 0x79648b84fc83c7 0x1ce635987390611 0x270c50982c7141d)) (q (w 0x19225efc6571526 0x2f8e0d48be18d96 0x25e605b843512f1 0x192259bc4e3166d) (w 0x79630d862503ca 0x2f961ee862309f5 0x118a5f3c2c505d1 0x9a25f4c3cf0106)))) (q (q (q (w 0x97c4cf4beb8502 0x2ca63308b2897db 0x2fbe43a8285105d 0xf14218848916dd) (w 0x207e40f836a96df 0x39a5f8c47514dd 0x175c29d4bf3805e 0x19843494bf589e2)) (q (w 0x6e435f4bf78956 0x2e412441b98eae 0x2fee18e834c97f3 0x2ff61af83990736) (w 0x2ffe1cf839d0d1d 0x30064558bf900bd 0xba25e5c2c71795 0xed43044c038572))) (q (q (w 0xa61838028980b 0xc72603c29d15ed 0x9d2604c3510706 0x126a605c65d052e) (w 0x2cec1fd4c0d86d2 0x303e04082489677 0x30461e4808107e1 0xfea2c1c5830c61)) (q (w 0x187430f85251706 0x5e411d4c138c8e 0x2df41f74c15811a 0x1a3c09884ba96fb) (w 0x18f43884c178d22 0x1dac3c58b5a8e23 0x30323c5c66f0fae 0x24437a4c0d86c6)))))) (q (q (q (q (q (w 0x52a60cc3bf08ea 0x306e17882e9058e 0x173c2bcc1b70af1 0x27fe33189fe8b9f) (w 0x307617e8303123d 0x101e2a084e1080d 0x307e1e680bb0815 0xfc2610c7d30cdd)) (q (w 0x15045594c238632 0x2d565aa83d69567 0x30964558a9d00bd 0x1012613c5af0cf5) (w 0x2eca1a4c40b0692 0xae41234bb38b1a 0x13842a084fc9853 0x30b6467836a9857))) (q (q (w 0x19ea1e9c3d30cdd 0x81c4c04c2f8b66 0x30ce2ca85d29863 0x2a400c808d01c9) (w 0x1dbc1fd833b07ba 0x1e1c3c787730e42 0x13842a082ff0a02 0x103c19083bf0c7a)) (q (w 0x30de22884be986b 0x25320d3ca59034d 0x28fc28a494d853e 0xe140234a3f88ca) (w 0x296642b836a808f 0x1e9a3dec4f10f79 0x170c58247a78cbe 0x2c362d78b0c960b)))) (q (q (q (w 0x2f72569c5b315a5 0x15a45ed4bdd8b6a 0x2661e6809897b7 0x2902584c4111611) (w 0x13b45704a418b6e 0x29862768a6095c3 0x13a2388c5410e21 0x18e45ae44e98456)) (q (w 0x2da61158b6896bb 0x2cba61cc2cf176d 0x23345984b2f918a 0x1ce617987389663) (w 0x128a0f2c61303c9 0x195422744a3872a 0x129e1ca84a6889f 0x2eb232ac0131259))) (q (q (w 0x18f45f242a18542 0x2eb61798c1c925b 0x163a5f2c6471869 0x18ec3c5458f8c7a) (w 0x1bbe31e86ee8f17 0x14e2191c6230645 0xc8a60ec39b073e 0x120433c432385ee)) (q (w 0x16b458e4c3581b2 0x156c3e24c3b8b7e 0x2e063678b808f8b 0x2b3261ec25d0491) (w 0x30fe31a84e117a2 0x31062db85a91639 0x30c27c84f70361 0xefc5378a0507ae))))) (q (q (q (q (w 0x13de1e481448187 0x2a8a27cc5ab0cf5 0x16a428b45818b02 0x168417f878a9547) (w 0x311631586929887 0xbc4175822513b1 0x312602987ae988f 0x24b2625c5ab0d01)) (q (w 0x29d2626c2ff0846 0x17643024a758aca 0x25a43244c4f8b52 0x314e196840a98a3) (w 0x3156303837d0c05 0xf6a62bc04303b9 0x34433e4c59877a 0x3645064c5b8922))) (q (q (w 0x317e0498b3498bb 0x19f224ec3630939 0x26ea630c67b070e 0x5e427e4c63922e) (w 0x76e0ee81db0b1a 0x1b521d1c7610745 0x156446a46b38d66 0x1dbc38a4c65907e)) (q (w 0x319e55888488e2b 0xe7c1ce868f119d 0x57424884d898d3 0x108c5fe88a098d7) (w 0xba25fec8b5081a 0x109c4014c6d84b2 0x195c5ff4c6f916a 0x18d44ee88ca98e3)))) (q (q (q (w 0x31ce1b283670c66 0x21f463acaed119d 0xe741cf86a70d2e 0x31e60cd824c98ef) (w 0x2a1263dc9af0e21 0x1a5c63a4a8582c6 0x232a63ac39d073e 0x31f65868c7798ee)) (q (w 0x2b4c1134c7f86ca 0x21f435386071196 0x17402c8399073e 0x135202cc8c706ca) (w 0xe742068bfd0912 0x234488405d8732 0x228445c823909be 0x10e414f8533116a))) (q (q (w 0x200c542843f0886 0x1745f1824f04ae 0x63431f869d117a 0xe7c50d8c1d119e) (w 0x2ff646085590736 0x10e445089111171 0x3172488ca850886 0x244445e849b0d3a)) (q (w 0x23405280a1116a 0x95c401829f0472 0x15641b2835f049e 0x644d8879e9223) (w 0x19240d8840d00ba 0x26bc38b87c11222 0x138432085750f22 0x172c0c18bfd1186))))))) (q (q (q (q (q (q (w 0x181c101822110ae 0xd9c1cc835f073e 0x17646085590b1a 0x1624d8c29f15c5) (w 0x20f44638c7f00ba 0xe7c576405998e6 0x2ab4324405d873a 0x31ba556c42305fe)) (q (w 0x22f426a8a850912 0xe7461f869d081a 0x1384488863f0732 0x291a488c05d119e) (w 0x22f440f88b508de 0x27f404680a1014a 0x95c401829f15ee 0xd941b3835f049e))) (q (q (w 0xfdc4bc88b893fb 0x8c19a84a31006 0x6a40d68205041a 0x188c17e853b031a) (w 0x2d14566850309be 0x1f043b98717135e 0x1e7c32487bf0f96 0x1f941cd839f117a)) (q (w 0x18fc55688b51122 0x195217ec1831142 0x2db457a8205041a 0x1c5c4d787c5019a) (w 0x1f2c3e080230da2 0x10fc09a86491006 0x22e426a84d9082e 0x31ac5b78489103e)))) (q (q (q (w 0x27f455688b505fa 0x244446185691142 0x60c02e88cf0c7e 0xe741af8c7714d6) (w 0xe3c1b283670732 0x31cc41e858d1122 0x231c02c85fd0a7a 0x2f843e2420d9182)) (q (w 0x228445c80230c86 0x1354206843d0862 0xbf61cc839d0912 0xe3e31f8c71119d) (w 0x2ab446185691141 0xbf445a8427187e 0x31a217ec38f0a7a 0x110c26a86710d3e))) (q (q (w 0x1352251c399073a 0x2ab445a8489087e 0xbf440184a31142 0x14f42c68399073a) (w 0xbf61c7820b04a6 0xe3e0c684df0a75 0x172c17e86af1179 0x23041b3835f0386)) (q (w 0x128e1e483f085fb 0x1a9c61d4671814e 0x21f4463836515a6 0x60c17e479f841a) (w 0x83443e879f10ae 0x31cc41e88c71182 0x1661b28c7d00b2 0x31dc106c29f17d9))))) (q (q (q (q (w 0x1e7e12b880305fb 0x22f434e805d119d 0x1a0417384d880bb 0x22e2173c399073a) (w 0x22d4048872d183e 0x207c17384650912 0xd7c63a88cb18d6 0xe6c1b28367073a)) (q (w 0xbf4401879f0a7a 0xe6402c839f0c0a 0x29c60342e7918e 0x21f4173805c85fb) (w 0x5e45f1405d907a 0xd7e353805c85cf 0x233a1b2c189134d 0xd7c4658c710d3e))) (q (q (w 0x6440d7405d80ba 0xd9e05089fa86bf 0x164463805d0c01 0x27ea02cc39f0732) (w 0x96c11d405d812e 0xe6e14f8bbc8733 0xe761908b9307ed 0x9a1cfc29b17d9)) (q (w 0x20c57b46d98db2 0x1a6c02c427584ea 0x233a3cfcbff119e 0x232c3cf86570d36) (w 0x97c1c5479f80b2 0x164351879e8fcb 0x1e7e19083f680b3 0x1d12023c04703bd)))) (q (q (q (w 0xaac1b347458d86 0xa46148867a86cf 0x125c2408493103d 0x12542418b1c9007) (w 0x2ba241c8db105a 0x16e448140af8dda 0x18c224acb0510c6 0x155427e483d88b6)) (q (w 0x21f6219890a90af 0x224602c8a7b06d5 0x228624285b31859 0x17a45ac0591225) (w 0x16415d405f80b2 0x22e602c89d48577 0x288245ec059129d 0x16450948c180b2))) (q (q (w 0x231e02c89209187 0x276210dc0590435 0x16452f48cb80b2 0x244602c89b4919f) (w 0x862455c0591155 0x1641b5421980b2 0x244e02c8ae886d7 0x2f7a490c0591455)) (q (w 0x1640a5494f80b2 0x25e602c8bba8297 0xa824d3c059141d 0x1644e342a180b2) (w 0x271e02c8c24936b 0x311a4eac0591801 0x16460d49d980b2 0x16602c894c93fb)))))) (q (q (q (q (q (w 0x239a43ec3c510f9 0x8fc29c494d8c8e 0x2baa507ca190bba 0x124c4f94a138cc2) (w 0x28ae32f8b1c9443 0x1822523c5dd0a69 0x208252fc2030742 0x26e2542c8d30922)) (q (w 0x178402f4ae397ae 0x1a4c34884b915d3 0xea43004b05919e 0x157c4564b6f8b76) (w 0x16ac5894b938ac6 0x15a44f04b139112 0x2bce0c68af293c3 0x2eee2ee85690c01))) (q (q (w 0x180418f83a10679 0x2f5e2ee85651446 0x2c1c5efc9110d29 0x2ff61d88bba97c3) (w 0x2ffe11283b514a1 0xca42ee85691435 0x306e2f189b89803 0x26e260ec5c11389)) (q (w 0xc541b54c258bba 0x158c2ac88a8862b 0x2b660cc8ad8988f 0x107621089590839) (w 0x10aa210c48d1839 0x8c56449598406 0x306e32f8c1a9593 0xdaa28cc3150a31)))) (q (q (q (w 0x31762d78c1d8b82 0x120a634c58d09f5 0xdaa241c3d11006 0xd0c1f848038926) (w 0x197c3be434387da 0x190432188e298d7 0x31be32b8ae291c7 0x31c62f184f10a75)) (q (w 0x1a3a596c4271659 0x22844324c738cae 0x19f4630867b105e 0x182c2ad8abc9143) (w 0xac02f460b8c2e 0x66405a805e957b 0x31d646782470492 0x31de40386471019))) (q (q (w 0xc5263ec77d0629 0xd045dd4c7f8cc2 0x288c2da8bdd0656 0x320e03e86029903) (w 0x294c3054c858c02 0x321e2d9836a8c17 0x1a3a14cc2990cf5 0xcfa644c661096a)) (q (w 0x53c02f4c8b8742 0x8943044c8d82be 0x324625c805e991f 0x230a543c65f150d) (w 0xed453b4c93939a 0x16c62d8851a992b 0x1a9c64bc6ad1205 0x1a9c35788f09933))))) (q (q (q (q (w 0x220435788de9937 0x32466488692993b 0x9619d8a030049 0x2e7a4f3c0a713cd) (w 0x18402f4b9f8cb2 0x49c01780e0993f 0xc5c5ee4ca180aa 0x32960c68be29947)) (q (w 0x124c1f18b9f06d5 0xe0465143e38902 0x4e40a186be994f 0x50e0548b088273) (w 0x66a654c69f11e5 0x7de126827303ee 0x32ae009801707f9 0xa62656c4991859))) (q (q (w 0x12141b542998cba 0x32be63088ef0b56 0x138417f89b70a01 0x26260588988936f) (w 0x18d447c4cb184b6 0x1c1c0ca4cb38c66 0x1cc46347078d6e 0x2dc072c0e501c6)) (q (w 0x96c28f8988996b 0xc4c2b5834c9313 0x13842a18b5c996f 0x32ee05880e29973) (w 0x32d24dec3131379 0xa4c4314cbd84b6 0x32fe04b8cb48527 0x12045104cc184b6)))) (q (q (q (w 0x330e1de83f69443 0x228a662c4ef0b15 0x331e50283fd0642 0x2352524c63d1491) (w 0x1f1a664c6370c6a 0x333619d8ccb8e0a 0x26ea5dac0b11769 0xbfc6314ccf85fe)) (q (w 0xaa435e4c639462 0x334e183850099a3 0xc9266ac5ab15d5 0xc541f843258e8a) (w 0x200e24088028e8b 0x2c620c2c18519a5 0x9fc4274cd38b56 0x16ec66a4cd790c6))) (q (q (w 0x13fc307850299ab 0x140e17d89af09ff 0xd1266cc5ab06d5 0xc645d043458a7e) (w 0x15c62ab857099b7 0x33625cec3c71739 0x16ac6164cdd8b76 0x199c332874499bf)) (q (w 0x29fc40246658c5a 0x119462c4667885a 0x329c5ee47458c62 0x12144f94c59962e) (w 0x1b743b24ca78932 0x79e0f385228dbb 0x1fda3b2c5bb0d01 0x7ec2f54ce184a6)))))))) (q (q (q (q (q (q (q (w 0x338e10587c483f7 0x6c23c6c60d0f19 0x1012672c0230ac6 0x1b9a673c3cd0176) (w 0x16b41b546e78026 0xa4e14b829299d3 0x33ae1df841107b5 0x33b627085431599)) (q (w 0x33be1df840f0f3d 0x33c6239830507ad 0x1d563c987551565 0x2ace04b8ba71261) (w 0x22a679c48d0cf1 0xc7267ac0b901e2 0x8c0d74cf79396 0x4ee09d814699f3))) (q (q (w 0xdaa0a3c47d103d 0x1c4a67dc5ab08fa 0x196c40f4713891a 0x321c4294cfd8cb2) (w 0x33fe32d836a990f 0x196c680c5bb06d5 0x103e2078a489a07 0xc843b98a0b0ea9)) (q (w 0x282e2c686008eab 0xefc52487550ecd 0x29262be84f28eab 0x7de0fb808713e1) (w 0x8d24f8cadb0199 0x291256dc17904b6 0x2440644d058152 0x307c4034d07827e)))) (q (q (q (w 0x342e05e805e9a13 0xf7a5d3c25b174d 0xe1418c43df8c46 0x31062da8c409a1b) (w 0xa4261dc5bd1875 0x13d424a42918cba 0x199e2608666892b 0x101a687c6570cf9)) (q (w 0x191c67744078c8e 0x33ae31b8cea99df 0x15c20c2c63d0309 0x194c2e745718c6a) (w 0x194e12e8c928b9f 0x2cda650c12d1941 0x191c66342f985f2 0x150e2a18c3e966f))) (q (q (w 0x26da556c6351559 0x18f406149b78c7a 0xdec1be86808187 0x16462c885ce987f) (w 0x2ab22a1c6410a85 0x15044db45cf8aae 0x30e20980c2936f 0x2ae2381c3c10e05)) (q (w 0x25c0714aad89da 0x344655e834e998f 0x412689c437137d 0x13ca68ac3d906ea) (w 0x10dc54145898b12 0x345e08d86e69507 0x346647380b71021 0x1ec268dc59f09f5))))) (q (q (q (q (w 0x54292470d8e1a 0x14fc4544017802e 0x29449847b18a96 0x347615489aa9263) (w 0x4e268fc5bb13bd 0x13bc55141398db2 0x25fe053897e8db3 0xe92551c5b70a29)) (q (w 0xd92363c6c70ebe 0x165c3ae4365813e 0x2e043e2475f8b4a 0xaa42524b818416) (w 0x348605580cc894b 0xc625c0c27b1701 0x2e02691c3f10ef2 0x8444244b818046))) (q (q (w 0xc3e187836a8423 0x27c4de4d2587d2 0x349e04f83ee937b 0x1efa694cd1701fd) (w 0x96c5214b9b9736 0x1c440e48cce9a57 0x347e68f86808393 0x2c5a599c4691665)) (q (w 0x19ea696c65b08fa 0x34be2da865d052e 0x335c144c28913dd 0x14045e484fa93df) (w 0x33fa599cb3305f2 0x16d433d4bc98cb2 0x1940e4802899af 0x8ac0da8a008053)))) (q (q (q (w 0x33fe17c85008393 0x20ac41481591045 0x1c0a698c82f104a 0x2602381c64d08d2) (w 0x2dd23f4c8930fd2 0xfc088489384f2 0x12cc574403f891e 0x22da088c6930d22)) (q (w 0x314a574c393174a 0x27a6257862d13d2 0x2dd645a848f127d 0x22d2629c2a718ad) (w 0x315e34a84d90bc2 0x34ce11d82a70315 0x34d632f866106d5 0x315430285b70ad9))) (q (q (w 0x137445a81f10332 0x34de24783ab088e 0x314e2df821b18a5 0x315e1d5848f18ad) (w 0x86c3024d39895e 0x34f625986891a77 0x2b0a3f4c8b70fd1 0x195208cc119023e)) (q (w 0x462275c98109d6 0xe5457441198246 0x6860d085228247 0x34fe32b866310e5) (w 0x318433d8cfb1a1d 0x239c472886d052e 0xdaa67dcd3f13d6 0x318425a8d418bb2)))))) (q (q (q (q (q (w 0xa5c6a1c6930d22 0x33626a2c6af11e2 0x343c630867b14f6 0x34fc473886d052e) (w 0x1a9c69f8d4494f7 0x1abc4374cd9855e 0x1a9c1578a7b19b2 0x19f42c3889094f7)) (q (w 0xa5c139869118c2 0x34fc53d890310e2 0x1ab415786a719f6 0x239c4f588f09123) (w 0x29ee35782af0d4e 0x3366416848f11e1 0x22bc29f8a4111f1 0x7143e48a310c92))) (q (q (w 0x23fc05486411a0e 0x1a5441685dd13d2 0x240c64d84af1a72 0x197c58e862b055e) (w 0x1ab435386370cc2 0x29ee35388e714f6 0x33ee0bd818f09d1 0x15562aa81830351)) (q (w 0x350e4f58d4311dd 0x343c3488a9b1a81 0x178c55a4bd597aa 0x319c5c988fd09de) (w 0x2ad6424853d0a9a 0x1b443808d291a0d 0x271404887cb08ca 0x15342dd88250c92)))) (q (q (q (w 0x1841b582ab0c82 0x210c6a184b511da 0x270c58285d91176 0x276c35786930d22) (w 0x1a7c31b80d113d6 0x350a582c2af0562 0x2c140a48ac50556 0xabc34f80d113d6)) (q (w 0x2c161e083da8293 0x29ec44886ad0291 0x22461558bd48293 0xdac2dd848d1389) (w 0x1a442ec8c9d17ee 0x2f5634f80d105a6 0x5245ea86ad11c9 0x52621382af14f6))) (q (q (w 0x2c2453dc0a918f1 0x153432487bf0ee6 0x12842ee88ff1096 0x44402b86930d22) (w 0x2f5648186430c6e 0x1a9c20982af1936 0x177453d8ac2993b 0x15c34986910942)) (q (w 0x15645f14a7b8222 0x218c47c820b0306 0x70469b8c531482 0x314e126884b031a) (w 0x3104425855911f1 0x1efc324853d0c02 0x2a45028d298ee6 0x128434484b318a6))))) (q (q (q (q (w 0xfd41e883ab18ae 0x18ac48186430c6e 0x197c3308b1d0cc6 0xabc05f8c9b18a7) (w 0x34de64e86a70826 0x23e42ac817d17c5 0x2db445786551482 0x23242098b59161e)) (q (w 0x4fc32186371136 0x29044574d418122 0x19242ac856311f2 0xb5c6a081c50f92) (w 0x2a4126884b031a 0x18dc3538413055e 0x23fa6a0c2b10c86 0x290447c89e10a7e))) (q (q (w 0x192418f8333115e 0x248c3e48a451346 0x1bc437981c50ee6 0x20b40488d411a0e) (w 0x197c69f8b1d1a6e 0x104c64e862b0cc2 0x1a9c48186430c6e 0x316a199c1490d5a)) (q (w 0xaa44cc49e18556 0x31842c3836a9333 0x302c14b827308ba 0x302e2bd836a8b0f) (w 0x327641881891089 0xaac62d889113b5 0x2246157869f01a2 0x302e6308c0b0cf5)))) (q (q (q (w 0x2a1c558842106d5 0x2fdc0bd819b17c6 0x34de34881ff031a 0x2db400d8181034d) (w 0xac435d8d370d6e 0x20ac43888611092 0x6341578899118a 0x2184424813f0416)) (q (w 0x1840cd89c31056 0x47c12681ff00be 0x12cc32180130152 0x302c15486930b0e) (w 0x6e1578bf70d22 0x2b0c3df8091068d 0x6c50282d90ee6 0x104c1df86930942))) (q (q (w 0x1a7c321863701a2 0x2a6c605401b855e 0x209208fc6910cfa 0x2a456186af0122) (w 0x276c4e185e118f2 0x2b1434986910942 0x104c1df82af0036 0x1ab4321869f01a2)) (q (w 0xb540a483331122 0x15642e189488037 0x1cb20a4c5630a9a 0x6a0d3c09108de) (w 0xfac324401b84aa 0xcce2dd881e85b3 0xfae4e585c113a5 0x161e24685c71389))))))) (q (q (q (q (q (q (w 0x19ec23e85811859 0x170e14b867d18c2 0x3fc08280631a2d 0x4fc36887011a0e) (w 0x10dc5b848918122 0x1ab429e88b1120a 0xf6432482fb066e 0x6444887710f96)) (q (w 0x6c34f88e9119a 0xcde31b84270122 0x113c01c80351661 0x1bcc4e88923020a) (w 0x1dc452740358de2 0xd40678891066e 0x11f44328c2d0ade 0x19e41548465091a))) (q (q (w 0xacc15888cd0cf6 0x170c43a827d027e 0x20bc04882af01a2 0x1a7c353890713c2) (w 0xd631b84270036 0x30b435685ab1209 0xcde33e8c6108fa 0x1e222e1c5bb14c5)) (q (w 0x60c2548a57154a 0x16ac47d8c2d0ab2 0x213435689050b6a 0x19dc15488650b86) (w 0x23a42138035066e 0x2784417809101a2 0x6c34f86a7120e 0x2244067403584aa)))) (q (q (q (w 0x1da219bc0910da2 0xd634f801b006a 0x9e413d827d1141 0x4fc04880fe8b87) (w 0xaac62d87688f13 0x1a7c353801b120e 0x224600d869f105e 0x2414450c47d19bd)) (q (w 0x318435786ad11e6 0x241c068867b0cfa 0x252634f86a70036 0x18c01c84eb12a5) (w 0x98c0768261000a 0x341c0678789020a 0x1d9c3b886d10e02 0x227446687f314de))) (q (q (w 0x4fc31b869f0036 0x104c32180910232 0xac412a8035077e 0x9340548d0680c7) (w 0x2f8c3e5818d0da2 0x21342ac81830c92 0x11945bd88fb05ae 0x2194356890500c6)) (q (w 0x252414b82a910ea 0x1a9c48382af1122 0x190c31b82550826 0x6e01a801b0d3e) (w 0x6a01ac2ab0cf5 0x123c588401b85aa 0x1a3c2ec836b00c7 0x2fdc69c8a2a8233))))) (q (q (q (q (w 0x111c26b426193d6 0x34a41fc4263960e 0xedc25084ab0d1a 0x13ae32f811885ab) (w 0x1e261d585bf1a79 0x24fc23f84eb1639 0xb3446788b516ea 0x326c2578c9904c2)) (q (w 0x13ae6298bd484c3 0xc423f84ab160d 0xf4538807f163a 0xedc101820b10c6) (w 0x17745148c409123 0x22bc47f88f917fa 0x25262b1854d0ab2 0x31c432a819111fd))) (q (q (w 0x6c44d1823f001a 0xc7c56581af02e2 0xfdc58e80c50182 0x232425084ab05aa) (w 0x233c03083bf1136 0x1f2c38b87bf0ee6 0x109c32487c11246 0x24fa006c6370c86)) (q (w 0xb7a060c11908fe 0x1f2c0608735001a 0x109c00d89490c92 0x98447386430c6e) (w 0x3616688b5119e 0x3600686611455 0x233c45a803f1122 0x326435684eb059a)))) (q (q (q (w 0x9844738427017e 0x1a9c4168c9b1096 0x16dc2b586008183 0x22465e18aee8233) (w 0x6c24e5c6a71095 0x1cd438b82df018a 0x192447c87cb0306 0xb5422389490232)) (q (w 0x18c3da868b0d1a 0x3445a83b7091e 0x17b427582cd119e 0x109c00d83d1017e) (w 0x190c1df820b0c6e 0x326c64c826111ce 0x20b415388631396 0x91a006c0c10d4e))) (q (q (w 0x15243ea40638596 0x3162508cee8183 0x1a4a130cb3906d5 0x15dc37044b7896e) (w 0xf62275c7d90a46 0x155c17f8c4d139e 0x1084696881e8a93 0x51e24681468dc3)) (q (w 0x1ed62578aa71672 0x1c442c681470cf1 0x12bc59c86e1104e 0x130406888231a62) (w 0x31459c47d58bda 0x209c5eb86e11052 0x1e024e7c5ed1606 0xf5c232867d19c6)))))) (q (q (q (q (q (w 0x158c01189cf05fe 0x3443ea83bf102a 0x1efc3b98637084e 0x26bc49187cb0e2e) (w 0xd1c3e487210f82 0x31ca3eac69f13c2 0x207c41484ab0bba 0x273e2c685bb0aea)) (q (w 0xec4370856b146d 0x1e040c189ce8dc3 0x51e0a3867d138a 0x20a423280c30a85) (w 0x19e425082030f02 0x2ce4302867b17fa 0x209c0a385d90b56 0x208c32188150dc2))) (q (q (w 0x1f5440e83b10f6a 0x1efc3b9842701a2 0x26bc49187cb0e2e 0x344f083470f82) (w 0x344f08a170d3e 0x13b45a840c38d3e 0x27742d588f6828f 0x16ac47746e1961a)) (q (w 0xf3425d47b586d6 0x302c2be868f0c62 0x47c242836b059e 0x34436f867b18c2) (w 0x30c00682ab0d3e 0x343578824801b 0x6cc372400d8186 0x47e165811e8187)))) (q (q (q (w 0x33ca006c2550019 0x24bc16f46e58b76 0x14f410187d58c92 0x17642d58a370c0a) (w 0x24be2d587a69053 0xb7a4e7c0ab0051 0xcb460f49dd840e 0x28ae0ac84af154e)) (q (w 0xf6c1e080af0371 0x99c5a98d071246 0x1ccc39389d102de 0xcb2057c72f0e62) (w 0x99a0dcc40b0692 0xd26393833703c2 0xd42527c47d1455 0xef42054aa599ee))) (q (q (w 0x248c68383dd0152 0x1f2c3e082fb0da2 0xcb40368a31071a 0x244553893f115e) (w 0x23fc2578637084e 0xd243e543dd876e 0x14f432483498f7e 0x4fc00d82030f5a)) (q (w 0xb7a577c637084e 0x4fc00d8aef015e 0x18431b84270122 0x27444918d14815f) (w 0x2bc57782df0e62 0x109c048813f0036 0x80c29e87ac815f 0x1cd419b82df03c6))))) (q (q (q (q (w 0x27463b387710f26 0x6c312862707b6 0x18dc2138091027e 0x27443c64aef8c82) (w 0x6c57780af0c3a 0x19042138091027e 0x27462a6884a815f 0x190431b8aef8c92)) (q (w 0x4fc00d83489607 0x2c0e58188fe8693 0xf6c313878d0691 0x1cd449182df0693) (w 0x119458187cb0f82 0x56416588731456 0x4fc00d83f513d6 0x232431b84270122))) (q (q (w 0x4420acc00d0d4e 0x4fc53d4111919e 0x190c1df84270122 0x1a9c481815911ce) (w 0x25246284a2b801a 0x80c16f884b0e66 0x1f640d0884a9293 0xb7c06789a3000e)) (q (w 0x1e4c39a86d11246 0x1f2c3e0846b08e6 0x1734324872d0f7e 0x6c3d686050a7a) (w 0x18dc2138091027e 0x239c32188c90fe2 0x212a0d0c3b70d4e 0x16fc47c88630a86)))) (q (q (q (w 0x218a3d6c58d0b6e 0x30ec055856f1862 0x1fc425582d5163a 0x184321889b1192) (w 0x248c3e08aee85ab 0x111c1a882fb134a 0x98c26a85f100e6 0x109c1e880bf0d1e)) (q (w 0xedc47386430c6e 0x14f4628873284c7 0x1a3416a860705be 0x1194235847304c6) (w 0x25240d087ad077e 0x6c09f86370c86 0x109c35388e7076e 0x274439641a18122))) (q (q (w 0x23fc1978a2b0342 0x56447381110122 0x68600686a71206 0x23e42ab899d081d) (w 0x68464a8a75115e 0x190c08883b71292 0x4fc00d815911ce 0x240c31b84270122)) (w 0xacc00d0d4e 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741036036),(6,9408222319298352480281),(7,126033652970105136648265733),(8,2084403467049405538270549240874693975910806444111651045392),(11,13208400238713586335751),(13,46733606772761),(16,693273021061321329719944314897),(18,54503702640835042062978554688285376516),(19,9740205143287027277828),(20,3969672858456849990580679957162054674584682505),(26,139105000063133),(31,8301958174457740894353),(35,584367245076084010607212462224),(41,14942214005766452543494),(44,1139543212447015105),(46,1540249),(47,11678236816),(49,140200283406502),(76,118211795435673),(86,152834129723415),(87,99153502126033572163417175642749945046817292736235505377037459462),(89,72845197015620544632070284),(96,107598567373788947568500777),(97,1022571720197425513278413840422),(98,12618577305764924923977),(104,139105066270805),(108,16980598910),(110,9261256434031359631513),(114,972878684850667668),(136,1148555360108028048),(140,8892402626147359760585),(143,1148557009979146427),(145,12618536781614682906703),(156,106180062849765389539109875396269857357828),(157,119686534126683053747281926),(161,1540314091997552725),(162,120960776315090),(163,137454457495771),(164,9335133460322874892329),(165,106114550341789),(172,42374254151902339522252659311820341273),(181,1008911880453062808),(183,3449113),(184,89464347826477860678557704),(186,933436108765779240914088304660),(187,124825206662251983023669283),(194,107598235323386772274356229),(202,1324083581899038754),(203,1324114368627269666),(211,31435650370190558779121689),(220,8597218688323167076502),(223,16040427691),(224,128655344099495),(226,3514649),(228,94905362591999278646140963),(237,59154459341241429000934858529748852834),(241,108203214755541699262816303),(242,32644834507274263938359332),(243,886400735498763035597200678959),(246,130870278536229392593797158),(251,9224407969235293659309),(253,1144045712696983723),(262,16980123801),(264,1080899647985524776),(266,864785694038827049),(268,106114751766686),(269,132503030833310),(304,1148550411030577356),(310,3088665),(311,94905178111042243969409047),(314,1126006022466928827),(324,1135009365041324077),(328,139104060186811),(329,103916399198252),(332,139104060137645),(336,869295894763413661),(338,99139185693987378546917384),(349,106115691405456),(350,138001259675772),(364,2393611566755329507406056668708884),(371,3346889773514483057635307064467494),(380,30529029805962833669701636),(382,14295769245),(388,11953868503918762827780),(389,441055131074998500295708946842028263940121),(390,11953940565911115702276),(391,1053962173867958469),(394,1053968221517553861),(401,59485062437015105915108400262820184068),(402,30830265051111517839212548),(403,179227241136199),(405,14362935495),(406,15436677319),(407,15436792007),(409,76473450488750592482312220),(411,39552914014340376713874713016945464397788279447577),(417,8117526774615044055188),(418,13208400242012121243718),(419,206718655463452),(420,18933823114671716652697607056282032277088181355664591949078548),(430,14942340130748496445506),(431,732891939128536610253557800968),(434,125908377100461),(435,16979828889),(437,15705260236),(440,102762974708232082422341652),(453,117110606332057),(455,1071983718195552295),(460,11007107220),(461,16980287681),(462,160632553081960117511931400151276110512169),(463,12953428121),(465,14462679743887837822992),(466,12396716473473078755344),(476,1008921229187940496),(477,1080978823225868432),(489,107901241636127014692552764),(490,107598235323379625314517013),(492,12544200349672429617172),(494,12806832476053191321771627857561205873256547971074528544792601),(495,102762974757775526815367188),(496,292185284921710918889868861460),(497,1139537714150580437),(498,8449599696438547857613),(501,9335178528762728587469),(515,13208332683068834390054),(519,12544240881519320178708),(526,2352999700083914394583731783573529),(528,1148557008570163405),(533,89466672332408328712167432),(551,8377477000597060416286307802914836),(563,102762974748767778006278164),(572,2515281263158786803703400460992540),(577,1053963823134769180),(586,1067479014090604588),(590,1135036313747824796),(593,120960574849172),(594,139104395952301),(595,8032096675049588280127517135863814),(603,1148555358631346335),(605,1008928926708973726),(606,1144037465621504158),(607,1144036915530088606),(628,124825391170226766032961571),(629,2605510317655895071148595694027008517016150246384830824452),(635,14765719765),(636,1139548160853369020),(639,13134568226422339960868),(641,15385471825980966084644),(652,70730720768154582065520804),(673,32644797613786116519206953),(676,7221379694600490647086249519161364),(681,107598567396306945705582628),(682,732894659137843766874228465702),(688,883923342897642492283918254105),(696,13134581738870489555012),(698,1603340847884836900),(700,1039906509295987820911399493677),(704,1067482317055295675),(705,137454994415826),(707,1148557008301564077),(708,126459139874987),(711,65305546110558776927524043133746167844),(712,126941380505638513257439277),(716,140200686092448),(718,1080989263283986477),(728,8671001163216125796516),(737,76776124723999430064709691),(743,35667296630261778424987684),(745,13503584177088541573166),(746,13503584176538450182190),(756,1080995317913796782),(757,1144045712696983726),(773,89767132886386055603101732),(788,1032478869355459469938767912995),(809,1148550409084084377),(810,1764762774112797123438590556241924),(818,9261296970277437530260),(819,116558433886297),(824,120960574849181),(825,139105067114622),(826,139105066459262),(856,1144046255203950657),(857,1193490187418648580),(858,9924825742699498405954),(859,1769950939722072068),(860,71334187369106840803901597),(861,14462598659850004201478),(862,125906699264148),(863,14610172612439680614406),(864,12544308438262711230531),(865,1842008533760000004),(866,15089787958356128956422),(867,2271867584580155762065474714730502),(868,69288362307229247752488923074279014420),(869,3088681),(870,3481897),(871,3449129),(872,3547417),(873,14429913254),(876,1085496718383685796),(877,3318025),(878,2760969),(879,139104999932061),(880,1139541012483276900),(881,139650862661745),(882,1139548160853287117),(883,3173191286739758669840),(884,126941269622481847776002086),(885,117109599535261),(886,3252503),(887,562205623273948927328412147479558953918485),(890,2535603290470436162648534027829268),(892,12349448349),(893,113944505377854945593819144),(895,732891937394506636878170759173),(896,3547421),(897,15827869416879370706970),(898,3481929),(899,19948973304261590514712580),(900,3252519),(902,3006759),(904,13134568225872584286281),(905,1139534414541717677),(906,2793769),(907,3547433),(908,3186987),(909,3547437),(910,3481959),(911,3481969),(912,3514697),(914,122105640140007374858846224),(915,3383611),(918,3837337146331765342228),(922,3547457),(923,3187055),(924,25390246441303525124259844),(925,3252549),(926,3318085),(928,140204511191207),(929,3252551),(930,841874792916708181866770505748),(933,3449161),(934,3514711),(935,14499618272979467206722),(937,131403519107230),(938,3732255552054745201495362677317652),(939,14610298737421724516418),(940,12953551012),(941,1148524020469555354),(942,15053020595190753755202),(943,123315045777652445849600045),(946,1139543211641512124),(948,139653010145345),(949,3449173),(951,3514709),(953,3383639),(956,1067470223769706644),(958,137454725931218),(959,123158725328985),(960,139100904849436),(961,117661167190105),(962,1144024266716463193),(964,77078282351448832303800493),(965,20771662155537440301522509057554415676),(966,12544339963460102823956),(969,3383655),(971,3449191),(972,123159664853081),(975,846786653983331405525146026057),(979,1148547663124029610),(984,125357748199527),(986,76473302856242410617176160),(987,1130524467246309524),(988,1143983578947199001),(989,125359358812256),(990,1148547113166889158),(993,12953550887),(994,732891031327367254858969456648),(998,837764099160416317),(999,8560320698774942449828),(1001,3416445),(1002,19608465954859659656846936789391638560),(1004,31133492715770148257054724),(1005,12961311744027297408778765592730583044),(1010,117110941909145),(1012,529870376669163829950157144080),(1014,564532698138107373520033136656),(1025,139103926198485),(1039,1053962173263609884),(1044,23295503717300131385892878443151408015305297297440),(1054,124259781009618),(1059,15436677225),(1067,881448370989410184924271812644),(1086,1031445275377049801),(1096,534980375342545728000057058022040392638470),(1097,1126004372997906493),(1099,102765963355508643472253010),(1104,628950013407461925293636812926),(1109,12953575568),(1114,123706736386205),(1116,9224218816399864447120),(1118,123708011561121),(1120,1139540463466602721),(1121,132504104607902),(1123,101165875511440),(1125,140200686117008),(1127,17114325136),(1137,15436791927),(1146,131956832239721),(1156,131956831232101),(1157,8449599696438547857609),(1158,123159665344601),(1159,71939646596774211337511113),(1160,12819243169),(1161,132504104698016),(1162,122607426191521),(1163,3088741),(1164,1139531116543770772),(1165,1135036313546424476),(1166,139105000063169),(1167,262470492037476332791580901380),(1168,127006546272400),(1169,3416405),(1170,8301994210404001357972),(1171,999919528229519510),(1172,3481957),(1173,1787965338231554052),(1174,7221379650771543236786418746949652),(1175,9408979020804519682218),(1176,1026937825378271385),(1177,12349390997),(1178,15436546197),(1179,2941285),(1180,1126028565139980498),(1181,12349391001),(1182,1360025),(1183,8892344075504718184593),(1184,140204713017537),(1185,584378427639960483573290868876),(1186,1085497268139327537),(1187,132506655170733),(1189,8302034752697057673373),(1190,1135024762164011111),(1191,9408979020804251001025),(1192,49186324496560925470323257069090971686),(1193,124826092412252981700476978),(1194,120960776315028),(1195,120960776315033),(1196,89467041551042968243478536),(1197,999917878962200774),(1198,7379562389336584855597),(1199,812119194395164532798566768648),(1200,72846340952459289380028561),(1201,14429765785),(1202,16779067605),(1203,3088743),(1204,3449209),(1205,846808417636565098480897024082),(1206,1139527816666611865),(1207,12752191641),(1208,16980123687),(1209,14295695524),(1210,1126025815018479781),(1211,14295728312),(1212,9408924973208125767857),(1213,140204713017532),(1214,1139548158973935773),(1215,123709555384477),(1216,2150158270771006118235229424582662),(1217,1139540461855744188),(1218,16779067541),(1219,12349374617),(1220,1253479),(1221,1040457422434017446),(1222,101715093749800),(1223,117108324352148),(1224,1022438076189417668),(1225,113945538557683450266665028),(1226,113945538539667402288300052),(1227,125907034898605),(1228,139105000005805),(1229,15348222557861031116856),(1231,12617973913),(1232,14295449750),(1233,102762974703728481855021076),(1234,1531271707766587412),(1235,77078245457963981942948014),(1236,990912329042010260),(1237,1139548160852983981),(1238,107598567364772951415431204),(1239,3416421),(1240,139103523315884),(1241,67707963425188350933532820),(1242,631422266524052340429020397744),(1243,255046176864330879080394727460),(1244,140204511707329),(1245,1603338098971279396),(1246,125908578640073),(1247,127008090284233),(1248,160630559199384287956843076351652633583686),(1249,1148557009375518910),(1250,140204713017564),(1251,968380035106193552),(1252,139100570362020),(1253,16911966248),(1254,140200081875097),(1255,266400235982674719308472587297164416634707483897815049),(1257,1062977070912282820),(1258,106115221536912),(1259,106115422945430),(1260,9408924951217557668000),(1261,16107962433),(1262,792301272474878625566635171872),(1263,1139548708125474840),(1264,1139534411319984213),(1265,140200283406486),(1266,107602773289986198843457572),(1267,1139529467410686109),(1268,77078282301909235865731222),(1269,1148555359034204350),(1270,140204712902849),(1271,1135009372222005309),(1272,693303849223123828823946371080),(1273,1053962173263904832),(1274,8523395679382683590806),(1275,8707908163813708046537),(1276,999917878961684563),(1277,12617719956),(1278,9408708775686396313757),(1279,17114710203),(1280,94905362591999278646181930),(1281,99135754527523827993837585),(1282,103367511432038939215175702),(1283,120960574963908),(1284,999917878962176153),(1285,1085498367650955373),(1286,139104999932097),(1287,9408924972660920205497),(1288,1148555359906439343),(1289,1148555909393907752),(1290,118209849376921),(1291,131951864848412),(1292,9408924972660920205502),(1293,9408911461862038094017),(1294,138548934877212),(1295,63145550647122476612680803369643114532),(1296,9335106465120168443968),(1297,1148550411634647238),(1298,1085496718383685828),(1299,113643380997850725406548024),(1300,1148555359906701531),(1302,1085496718383702214),(1303,139648446636060),(1304,1693410090444988472),(1305,9335137999664885596368),(1306,17047535735),(1307,9408979020804519690448),(1308,9335119974268373672000),(1309,693273021061321334668216442900),(1310,693272114366956623696335413268),(1311,6896603643066257808001086658355220),(1312,1085493419445952713),(1313,118210252177561),(1314,103367511405016791560798230),(1315,9408924972660920434854),(1316,130307564798179),(1317,7221379649562506678158901750562836),(1318,9335043398780787884076),(1319,77078356178966320015696087),(1320,8892375600152220139696),(1321,2924841),(1322,3088727),(1323,257522056795314166894040481812),(1324,1053962173263740972),(1325,99437985838298551369891848),(1326,7969961814928219381896),(1327,1085497268138287153),(1328,1085497268072390820),(1329,139654083887169),(1330,828750302635262088),(1331,8560284664479895593158),(1332,995415928669397190),(1333,9335119983066211024940),(1334,7969822190145161576469),(1335,102762974726247580644352020),(1336,9408924974308643963053),(1337,9298154428528259072029),(1339,9408924972109620912304),(1340,1085498365838729361),(1342,742796666782169733297973993489),(1343,123155503587413),(1344,7969822190145161560087),(1345,8523409194030191943830),(1346,9335047913369357680668),(1347,140203505017022),(1348,9408924974860010840240),(1349,113643380997849625894920248),(1350,1085495068914647213),(1351,1085498366912733360),(1352,999917878962077849),(1353,1148555360108077215),(1354,139654083879024),(1355,17047617661),(1356,8154384221869138354346),(1357,140202565394622),(1358,118210252177567),(1359,117657945448533),(1360,120406859235476),(1361,8892375604550803497156),(1362,5132068669869625515219691528306824),(1363,9408924968811891450057),(1364,113643380997842478062567465),(1365,14429962424),(1366,137454457495767),(1367,108207678930658481849253926),(1368,131956697014313),(1369,139103523242137),(1370,9408920470709485830249),(1371,1148524020201029792),(1372,16779067607),(1373,11678310503),(1374,905319193217540233),(1375,139103590351021),(1376,15436800184),(1377,19608019702233996458672799008914849812),(1378,1008892082800304153),(1379,1080995318115123374),(1380,693292062196459156729611100180),(1381,8782738951750948502675624271486984),(1382,881448370804924729788666847273),(1383,250093207523047756379608817689),(1384,1080992568060772464),(1385,1139541012483776624),(1386,19275996696640531701773554442528407620),(1387,19275915559573569796012425065751937032),(1388,127006345125911),(1389,103364361879589),(1390,32521712264889338068391967769173069236901710733348),(1391,4787228084364564846807963481251985),(1392,1062976521022054601),(1393,1148555356886499512),(1394,1085497266528452713),(1395,12953518237),(1396,103371053314990781107970127),(1397,128657491853352),(1398,140203706269889),(1400,12953551005),(1401,89467041551042968243478564),(1402,107598678076773038303813667),(1403,12953550996),(1404,139100905013276),(1405,732891938021731961982089986073),(1406,1008897032951955500),(1407,16980123796),(1408,123155302318108),(1410,102762974726249779869425684),(1412,1540282755446382614),(1413,886422497639318679062586384482),(1414,1139541013222342768),(1415,693273020434064475570141560849),(1417,9335119974268373172288),(1418,732891937394493123879929782280),(1419,1139548160853319900),(1420,1053962173800874068),(1421,12617810077),(1422,1135035763589218428),(1423,140200686059670),(1424,17114341526),(1425,17114341542),(1426,17114341415),(1427,1139543211641413672),(1428,140202900938967),(1429,106115556016156),(1430,116561655046169),(1431,594245072691046850945888796688),(1432,628911625031406149845175746576),(1433,2182528079817327424325728816345920223819373986132485259268),(1434,1032473428561955796012945801221),(1435,846815067318801235305653002262),(1436,140203907703006),(1437,59489889687644719326815724927050891286),(1438,107598678076774687773073476),(1439,693273020434028447872634224648),(1440,89464606297072073175277604),(1441,8892393622246639665327),(1442,107598678072269438676475945),(1443,8523404677778193956936),(1444,628946385854892998704788848712),(1445,72846562344937562421387461),(1446,6937215492203931453302013296164921),(1447,846808417636565098480897024085),(1448,16779067611),(1449,703177749821822150881258446868),(1450,19275915537287626663686616996913905672),(1451,8265010643660253265948),(1452,84627943648315082530856985),(1453,59157542118928731860879056489618776132),(1454,107599010100150317097525289),(1455,1085473625417818272),(1456,3992279881050162409759403015751275290189701128),(1457,1148555359705088175),(1458,1130525566757953734),(1459,1022435876964696212),(1460,94905178111039494720577559),(1461,11141324950),(1462,693273020434064477219677478917),(1463,9335137999664684048585),(1465,484597983870541474001862198804141142474761),(1467,72846488485888830138253452),(1468,7859258841836089974932),(1469,1139543212245614718),(1470,8412688192243150422164),(1471,89765988985562362099712008),(1472,16782984223636575101623001793100513305),(1473,2941271),(1474,137454121836757),(1475,1144036915530088609),(1476,19275996696640531701791573239889805380),(1477,1080995317913796799),(1478,2393611563733162676467502080901140),(1479,139104060530876),(1480,16980123669),(1481,131954817966121),(1482,139102919499964),(1483,886400735498763035597200875593),(1484,76775681939150651088748752),(1485,113945612425733335698653254),(1486,1139531116745236628),(1487,139103993389266),(1488,990910679707459780),(1489,19608344260406572436250161416688418884),(1490,103367511432038939215175750),(1491,16979959961),(1492,71335183677961896250147016),(1493,125359158362309),(1494,262473817026211141840735059974),(1495,12953428132),(1496,12953428005),(1497,107603142589665840122863714),(1498,1253415),(1499,104465953988767),(1500,1148539963522277543),(1501,9408924974859943542985),(1502,14295769276),(1503,14295769261),(1504,126034796753829742013726788),(1506,1022435876964302917),(1507,1013428677710069917),(1508,16980598988),(1509,1148555360107765935),(1510,31435465902749821683605529),(1511,1148555360108110017),(1512,13171506757163304026168),(1513,2393611567964845834538164414775332),(1516,1085496718383702182),(1517,1085496718316462281),(1518,1139543212379906244),(1519,1148548761762799777),(1520,631422266597839332668790612145),(1521,2393611566755329507414853835604004),(1522,4381456082568430915963916080717860),(1523,1148524020469530800),(1524,1126021967399051413),(1525,777463219196379063835288641562),(1526,12953551001),(1527,9371783744745506840637),(1528,841837009925958029092501790740),(1529,65289373785569761890058384),(1530,1085496718316322982),(1531,140202833830078),(1532,12752191647),(1533,574473094970082798742581878982),(1534,9408924974859943682249),(1535,72846340916446986914766993),(1536,9408924972110090674369),(1537,869298094726381744),(1538,8892393620596902461585),(1539,12953297044),(1540,586853704731478073889575714952),(1542,1058469072567173276),(1543,12752191637),(1544,120960574849175),(1545,304564685535939171768556896278),(1546,12348334101),(1547,9408965508355631825110),(1548,2535603290470288584192343247396889),(1549,140203505017025),(1550,1139541013557977306),(1551,14899929286),(1552,126035128930346452313145404),(1553,68916889244808478203642004),(1554,1148555360108077249),(1555,1139548160450666684),(1556,106115422945446),(1557,107598678076772488548261924),(1558,1144042962843959422),(1559,1139548160450330797),(1561,906210194052786854044901949485),(1562,1139540462795399294),(1563,1144036915731415198),(1564,140200081891487),(1565,1085497816955330684),(1566,106115624018070),(1567,139102248345788),(1568,1085497817693896828),(1569,20771662145633012960815346511126167597),(1570,140202968072382),(1571,125357748199465),(1572,13540261456164526620678),(1573,1139543212648267964),(1574,881516070650823149021578207252),(1575,9408924974310053511344),(1578,1085498367650930864),(1579,77077913344508113599316125),(1580,76473782548156669234938056),(1581,9335065914577821614165),(1582,139104127590618),(1583,1032473428561955796012945842181),(1584,139104999809212),(1585,3800484189480675639332),(1586,125358553505876),(1587,131956697071721),(1588,107603142224867673034735684),(1589,140203505000658),(1590,106115624304816),(1591,1148557006153941176),(1593,140204713033950),(1594,1148544910921769104),(1595,1035945572240908312),(1597,15385071002865149583433),(1598,9224403481030506987717),(1599,9408970009756571443397),(1600,9408979020804251230422),(1601,8892402629997261103249),(1602,1085498367919587473),(1603,76473302829213116002795564),(1604,140203706245335),(1605,99139628415845147576139784),(1606,106114550341785),(1607,8892393620597372362897),(1608,9408965495708966043792),(1609,9408924951217289175193),(1610,9408924972109150945425),(1611,138554572243009),(1612,16913399873),(1613,16913268801),(1614,90716420538408),(1615,11678236689),(1616,7379557918178389729428),(1617,76473450461726245536760008),(1618,3387454592721786398483201567039524),(1619,9335106465118758871104),(1620,139653009899585),(1621,12618104422856315822087),(1622,76776124651994073097543806),(1623,5132068671380635256306786896838752),(1624,1884313),(1625,16913301621),(1626,972895729361297556),(1627,72846230213461798211363014),(1628,13134644787066249257001),(1629,972878685320454292),(1630,118761685459092),(1631,118761685713049),(1632,14497276057),(1633,103370942634526338850676806),(1634,9224444023324234522794),(1635,972878685320454294),(1636,15302557813),(1637,3088713),(1638,113945095817803035383988232),(1639,13134545706773861965860),(1640,139103590260884),(1641,76473450488741795987030100),(1642,1139543212782469160),(1643,1139548160853319868),(1644,9298154421375527026716),(1645,68916889258322026468835528),(1646,139104396091610),(1648,83567246254104),(1649,732891031327407791653662302216),(1650,89463204128345290686365721),(1651,14899937495),(1652,1085497816955584685),(1653,1531274456680013844),(1654,107598678076772488548032553),(1655,12618036868861838139465),(1656,841834289289466077568756719645),(1658,115459392512148),(1659,1139548159980765381),(1660,732891938021731965830582026265),(1661,15237474508084322050083),(1662,1139548708125507612),(1663,484581366410975943123420892806868367360004),(1664,1139543212782600410),(1665,1139548710609199338),(1666,103368729025234195102474310),(1667,693273021504083733080027897878),(1668,999907979128651800),(1669,118209178165392),(1670,125357748953229),(1671,140204712886460),(1672,534852968530387177594783252633),(1673,127008694264009),(1675,3173191286739557343248),(1676,1134990127547465752),(1677,881451091183166767883663024196),(1678,139105000104109),(1679,76473819441638766588133400),(1680,693273021577830163784214454280),(1681,71637267518373420261245076),(1682,70730277996751719241498825),(1683,118761551708356),(1685,14429962393),(1686,1139543212245655771),(1687,139104396026043),(1689,1026924631238615188),(1690,17114816716),(1693,8892402629995650195614),(1695,140204577882170)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478301,get4 s2478301 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478301 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27a434a85e11a15 0xf720d0c4af119e 0x23243f880af08ca 0x1a9c47f83f51136) (w 0x192448b8710815f 0x23e4553853f115e 0x2bc2c68c41070e 0x109c47f86410342)) (q (w 0x197c58e8d3f0c6e 0x22ba057c6a70cc2 0x341c5ac80a91506 0x82c16f873302de) (w 0x212c4678a7910c6 0x12bc05785dd0d2a 0x2c74213813f0036 0x2be35386610cbe))) (q (q (w 0x1940f180ab0d75 0xb7c68380cf1122 0x1cd436889230c52 0x1efc3e587c10f26) (w 0x6c270853f0c92 0x18dc2138091027e 0x13520d0c643077e 0x1cb42328773018a)) (q (w 0x111c518854b0f7e 0x68447c8a41115e 0x1fc404883d1017e 0x239c1d5889b1192) (w 0x2b6402f40c58d4e 0x1a5425084b31586 0x14f450741a1919e 0x25a45d28649063e)))) (q (q (q (w 0xb7c39787330ee6 0x2a4124884b0416 0x6c34a84a11586 0x18dc2138091027e) (w 0x177432183bf0d4e 0x22bc5f08c9484c7 0x5bc6758b5908ca 0xb7c39887331246)) (q (w 0x98c345884b0416 0x17740d08a7910c6 0xefc32180c511fe 0x34fc58e80af11ce) (w 0x18ac32586610cbe 0x4fc00d890302b2 0x3435384270122 0x2ce4527836a815f))) (q (q (w 0x2a92062c6e5095e 0x1a3c2f8844700e6 0x12ac4e284d5127e 0x20a41b5847d1a5a) (w 0x238c1978111076e 0x4fc00d83d1017e 0x3143728637084e 0x34057869f01a2)) (q (w 0x18140ea81bc818b 0x24bc33d8679098a 0x1a3c255836b0b56 0x270c2ee82cd0596) (w 0x2bc06886e5018a 0xaa443040c58d3e 0x1cd419b82df040e 0x231409f801b0f96))))) (q (q (q (q (w 0x56455a864882b3 0x15ec33d867908ca 0x3447e85e90c82 0x1a3c1fa8637084e) (w 0x3444f582cd095e 0x2e0442441598d3e 0x13544308437115a 0x12342c383ad11ee)) (q (w 0x233c257801b0842 0x3444f582cb10e2 0x14b459441a18d3e 0x178c0d08ad1183e) (w 0x4fc257868f02b2 0x56634f80d1001a 0x33c4d181e3139d 0x248c4d782df1a0e))) (q (q (w 0x1f043c987350da2 0x16342a187bf0f96 0x271443084e10c92 0x12342c388f711ea) (w 0x24409f801b0842 0x231431b8427001a 0x27720d0c8fd0c86 0x1f2c0308b2f0e6a)) (q (w 0x1924467846b08e6 0x218448486910e5a 0x1b84055856f0af6 0x12ac5618ad115a6) (w 0x24409f801b0942 0x1a7c0688637084e 0x2b1a0eac643077e 0x754349868f059a)))) (q (q (q (w 0x21220eac69f01a2 0x19e4232872d0a9a 0x24447e81a103aa 0x239434f80d1001a) (w 0x82c3ea41a182b2 0x756430884918ce 0x4fc00d84210b0e 0x190c31b8427001a)) (q (w 0x2bc062815911ca 0x2b4c58681d484c7 0x17220eac6430956 0x15ec1548ad1028e) (w 0x19f44e281d50d1e 0x18dc213813f0036 0x239434f80d1001a 0x2bc0d0826302b2))) (q (q (w 0x12845c64147818a 0x178c3de868f063e 0x11f43968ad10a7a 0x684131814708ca) (w 0x3140ac88e50c86 0x109c31b80af01a2 0x1ab400680910d3e 0x6437d8648815f)) (q (w 0xe24304807f0a7a 0x12e424d805f06f6 0x1a443498a9b0bc2 0x1144547849a818b) (w 0xdec57241478d1a 0x2a6c46f849b0e5a 0x119431b83d1018a 0x229c29e8c04818b)))))) (q (q (q (q (q (w 0x190431b8a310c92 0x248c675834882b3 0x233c43781590f82 0x19e423280c50596) (w 0x2fc0b58091027e 0x34431b82d301f2 0x80c34f800d1936 0x3f2062c6411176)) (q (w 0x24b40e380290236 0x26bc68380cf0aea 0x1f0436887011246 0x81c29f86490f96) (w 0x16d442e88eb0a86 0x1904062858d0b7a 0xb7c35788bb11da 0x18dc048813f0036))) (q (q (w 0x210a014c00d1936 0x23b432086490a9a 0xa439986af12d2 0x195456140298c6e) (w 0x61c0bf83bf0c86 0x322452b820711be 0x1ed417f855710ba 0x271447585bd0b76)) (q (w 0x12840a388a718b2 0x233c34789a700c2 0xa44e185dd059a 0x80c35788951176) (w 0x3e400d83d105be 0x326c0688091027e 0x2bc21389db0d3e 0x60c56e40c5801a)))) (q (q (q (w 0x16342da88eb0f76 0x80c10d860110ba 0x229c4d38569076a 0xb34467884316b2) (w 0xa44e185dd1526 0x1abc4d7816f0d9e 0x276c06287310e66 0x326c0688637084e)) (q (w 0x1ab434f800d015e 0x171c643400d84aa 0x18ec5f8402990a6 0x259c32440af8122) (w 0x3f622c84be818b 0x30b20a3c45b097d 0x19f438985b308fa 0x248c4d7854882b3))) (q (q (w 0x18dc2ab86490f82 0x19ec450867c82d7 0x15ac51f41a18dca 0x71e58b85b51182) (w 0x190c51a8d1311d1 0x71c47d85590c92 0x5bc4b48b591162 0xb7c39887331246)) (q (w 0x4fc04888650416 0x27840d0882f0552 0x1abc35688f3120a 0x18dc213801b109a) (w 0x34353890701a2 0x1a7c00687b90d3e 0x29ac2d58860801b 0x9e408f401b95a6))))) (q (q (q (q (w 0x224a08fc0d1001a 0x252a0d0c00d0596 0xfc5388b1d0956 0x4440ad8223076e) (w 0x27bc3538c9b1932 0xfe00682790342 0xb2c34885dd03ed 0xa1c43186ad1206)) (q (w 0xfc13c86a7105a 0x9fc40c4111801a 0x9f441641a18516 0xfc08881a110e6) (w 0x123c0b6403f801a 0x93404381130216 0x15c02d81f90382 0x1ae44a181dd0462))) (q (q (w 0x1e2462b40438086 0x10c10d82cf1936 0xb4c35689030b7e 0x198432f8b1d0cc6) (w 0x21cc13e882d0df2 0xfc33189ef0d4e 0xfe0068279017e 0x10e36f8caf0cf5)) (q (w 0x42e34f811f007d 0x316c06886af0085 0x1a7c01f800d04f2 0x1ab443840438d5a) (w 0x44413e8a168223 0x34413c89ab001a 0x10c3e6869f007e 0x241a01fc00d0216)))) (q (q (q (w 0x1a7c01f86a713c2 0x10e34f803f0ed2 0xaf413c81590531 0xa2c483828710ca) (w 0xfc0068043105e 0x3474358410b8d3e 0x219414582bd120e 0x42c479800d050e)) (q (w 0xfc34f8043105e 0x241c06885c28087 0x1a7c021887504fe 0x2c5a006c03f001a) (w 0xc54551403f8cae 0x42e006883e8087 0xfea088c3c706d5 0x174a08fc2f505ee))) (q (q (w 0x2f1a0acc3971892 0x101a0b6c3c50862 0x105c3208635018a 0x68612c8246818b) (w 0x190c190854b0a49 0x8ec12d8448838f 0x19844ba831883ab 0x198423141dd86c2)) (q (w 0x81e699823883ef 0x20d2111c6ad1091 0x1a9444142638d4e 0x41c4c7427f9116) (w 0x90412d80a71366 0x62a083c2cd116a 0xd8c1c189111286 0x8b40838d0d0632))))))) (q (q (q (q (q (q (w 0x3382083c2cd0596 0x95c3fe424184aa 0x240a14cc241106a 0x326c13f42bd8d56) (w 0x122c24b827f85fa 0xcde0c1884a85ab 0x222c428828310cd 0x82c108434993de)) (q (w 0x6b41c78b5c8423 0x1f2c3e08717135e 0x22242ee832b0c92 0x10bc2a186a3110e) (w 0x15642d088790046 0xe3e44086430306 0x192449285030f81 0x2204321838f0836))) (q (q (w 0x1ff42d085590306 0x32cc4458885106a 0xf7621e897e871f 0x166c47f8bfd1205) (w 0xbec27f89bb0b1a 0x26bc67288af124a 0x19243e587c10e2e 0xcdc10586430836)) (q (w 0x212c40888e70ab2 0x29c1c786a711f2 0x5b4659825b049e 0x218a0b6c2fd04fe) (w 0xe3e42883378d4e 0x9320b6c2fd02da 0x41c265805f1772 0x44c08a808702b6)))) (q (q (q (w 0xfc45e38d0d19ea 0xf7416a80a70792 0x9fc0b686eb054e 0x2ec25581d4820f) (w 0x77407a898f03ee 0xfb46358313062a 0xb5405383c907e2 0x31fc3184107820e)) (q (w 0x1b7a089c3f118d6 0x1a4a0b6c2d50cae 0x294c27f41d5919e 0x41e0b6810683bb) (w 0x44a0b6c0a7040e 0xb540b6850d0792 0x128c08380a70476 0x20d2083c0a705aa))) (q (q (w 0x44e44288510306 0x15520b6c55b16b9 0xda42e541f7841e 0x197433e420786c2) (w 0xb5634b888a84ff 0x19221eec42f1515 0x7e40de4503885a 0x1e9c543827184e2)) (q (w 0x14b61e48c6a8a1b 0x16022a4c4ab18e5 0x198451445558576 0x161e14f87588b03) (w 0x15262a48b8b17ed 0x255207ec12901f9 0xed430345c3881a 0x206c2d58ca68cab))))) (q (q (q (q (w 0x1ae62a78cf88d63 0xcaa372c07506a1 0x7e42c543ff87fe 0x74c1ba84fe83f3) (w 0x95c2a143758b46 0x1ff444388850836 0x2d8a375c881106a 0x24dc61546f98cbe)) (q (w 0xd2c1f746fb880e 0xf4e2d083d28e27 0x3ac3ed416d82da 0x1da632882691402) (w 0xbc4174815f0575 0x18e41e98cb88f13 0x1e9e0588c3c87a7 0xb1469547ad858a))) (q (q (w 0xe161c2831c8f73 0x5ee0bd8181123d 0x287a0c0c6a51115 0xfda3dec9af0fa6) (w 0x32c44064325864a 0x221a3e6c887001a 0x1a7c48047d58d5e 0x1a9c44347db910e)) (q (w 0x15241b5480d91fe 0x108401f86790b5e 0x23b440684890cae 0x24e2210c7db0faa) (w 0x23f22a4c657078e 0x20662dd880d8d5a 0x20322a4c54906d5 0x19e440c85490b56)))) (q (q (q (w 0x23b444384890cae 0x108621087db0faa 0x221c21086a711fd 0x10843e688d68843) (w 0x152605889e28843 0xd3a3e6c09714c9 0x87445e47d599ee 0x23f416282e905d6)) (q (w 0x1a94351890111da 0x1f6e21082590d2e 0x26d41b585b70315 0x6840cd81f10df2) (w 0x23b447e82c517ee 0x1a5c35286a31202 0x108412c87db0536 0x924040823a8337))) (q (q (w 0x96434b8901058a 0x33aa0cdc19b0842 0x96449a47db88ea 0x108447f829f15ee) (w 0x3ac134419b8336 0x203631a83dc8843 0x140a40cc451093d 0x5a2414c6350ab2)) (q (w 0x1bfa443c05700b6 0x15ac4fb4893841e 0xf1421a83ec9143 0x22d64658c90886b) (w 0xbac17882250575 0x230621d8a5c917b 0x17aa46bc2a3185d 0x6fc13948e38402)))))) (q (q (q (q (q (w 0x17520dfc6630d22 0x13bc2d842738e1a 0x34450645b18312 0x2f8c03281ac91db) (w 0x23d62348b0480cb 0x18022c0c5dd0b01 0xa3c3ad48fd8b52 0xafc33186908eb7)) (q (w 0x15962b2819a91ff 0x17aa196c51f0659 0x147c19745eb8a3e 0x13b6276819a865f) (w 0x13ca278c4f10335 0x14a40cd44f38a3e 0x14be297819a8a53 0x66a2eec5dd0335))) (q (q (w 0x14dc0cd45338a66 0x14d629a819a8a6f 0x66a29cc5390335 0x147c2f4453b8a76) (w 0x15a62b4819a8bd3 0x15b22b3c5670335 0x175c0cd456d8a3e 0x178e2f1819a8baf)) (q (w 0x66a2f3c5e70335 0x177c0cd452b8a56 0xca6194819a8bbf 0x66a298c5310335) (w 0x262c0cd41998332 0x242628f89349203 0x211a48bca770335 0x2b740cd48478a3e)))) (q (q (q (w 0x24b6544819a924b 0x66a49acae10335 0x147c5604937968e 0x24fe4df819a9273) (w 0x66a490c9210335 0x253c0cd49499446 0x253e549819a9297 0x66a4b3cbdd0335)) (q (w 0x29840cd49759386 0x262e5ec819a92ff 0x66a4c7cbdb0335 0x269c0cd499d9432) (w 0x26ce28f8b98934f 0x66a4a3c9470335 0x27d40cd49b597ea 0x270e50d819a937f))) (q (q (w 0x66a4e7cc250335 0x32040cd49d19802 0x27865fe819a93bb 0x66a4f4cbbb0335) (w 0x306c0cd49d393a6 0x27be543819a93d7 0x31da4fac51f1469 0x31d40cd4a018a3e)) (q (w 0x285e5cf819a941f 0x66a50ccca30335 0x31640cd43e387c6 0x287e28f8a489437) (w 0x66a487c90f0335 0x28b40cd4a23955a 0xfae1f5819a9453 0x6e2497c92f0335))))) (q (q (q (q (w 0x291c0cd41b98a3e 0x1436286819a9457 0x1622375c51f0dd5 0x147c0fd45898a3e) (w 0x147e28f88e283f7 0x19ba0cdc5810335 0xb1c34a45818f1a 0xa5c13f478d8bc2)) (q (w 0x238e219840284ff 0x248c62f88f5123d 0x109c3244a2d8c76 0xa043b44a358c6e) (w 0x96404389e28ed3 0x105c513475b8eb6 0x25b612f896c947f 0x17a3bcc09f0ef1))) (q (q (w 0xbac0f8812500f2 0x1dcc3c98b3a948f 0x10d605284349493 0xa92527c0b50489) (w 0x232c3494a53863e 0x29862d789c494bb 0xbac17882251155 0x97455b4a6584ba)) (q (w 0x29d645582ee94d7 0x299417482c11919 0x1a4464288ce94ef 0x2a0e228836a94f7) (w 0x1da2543c32b0a6d 0x175c2c547698392 0x3492544c65909e2 0x12dc02f4a8b9006)))) (q (q (q (w 0xc4c22444b79196 0x17743474a9387e2 0x202400688d29547 0x2a964788367020e) (w 0x18c44dd809f1789 0x305c21983c5131e 0x195c40184810bb2 0x15a44924aa791e2)) (q (w 0x27142c68ced0bba 0x1b3c67288a7154e 0x23c43988733135e 0x210c0c185590c6a) (w 0x1ed425a87988e63 0x27142c685bb0a86 0x1a4434985d91006 0x1cc416f82af12ea))) (q (q (w 0x2b1446986ad13b6 0x82c12980bf001a 0xa1c47886571086 0x1cc66548aa5104a) (w 0x96c27a81c31261 0x2daa498c7311012 0x1efc0c687730286 0x190c208864917c6)) (q (w 0x6a43058be2954f 0x103421d818d114e 0x18d405b8cb50496 0x61409c443b8ab2) (w 0x318c0c882df00c2 0x177415788cf09c2 0x156412986930d1e 0x1cd438b89af0362)))))))) (q (q (q (q (q (q (q (w 0x12844ed87cb0f82 0x190c553864917c6 0x22ec21d88df121a 0x18d410582530fd6) (w 0x195c42181830ab2 0x2a94412828711e2 0x1cc4404825b1952 0x202404b893111a6)) (q (w 0x265432441398e62 0x2624511443b8c6e 0x3440488f10cae 0x276a305c13911d6) (w 0x23c4305898913ba 0x34404813911d6 0x16d44bf460b91a6 0x243627686308e63))) (q (q (w 0x23bc01f852d1005 0x4e447586ad11e2 0x276a09ccca90c16 0x1a7c47986571356) (w 0x23c409c885d0552 0x4e41cd88828273 0x1d94477452d91e2 0x220c47688f08c17)) (q (w 0x1a6c29688d30272 0x4e410688829007 0xa7c57848ed91e2 0x24c647881391106) (w 0xb0c55d84bd137d 0x2ec55586d30582 0xf34453825918de 0x1cb452b88df05fe)))) (q (q (q (w 0x2bf449888250122 0x4e4441829f02f2 0x200c232855f11e2 0x95c29688d314fe) (w 0x1d6442188ed1012 0x23c409c8883053e 0x63431f8be2879b 0x31bc369817911e6)) (q (w 0x1cb446f82590eb2 0x220c14f88250122 0x157c31b88f10272 0x234c53f880308ca) (w 0x23b440482570a5a 0x2bc442183cd041e 0x23c409c8883053e 0x1a0432d87b4879b))) (q (q (w 0xf3414f860b0cfa 0x12f609c888311e2 0x177a305c56500b1 0x2a64547894303f6) (w 0xa4432d849b0712 0x16f411089410cf6 0x62a0fdcc0d053e 0xa4614f87590c16)) (q (w 0xe2653b814f1185 0x96457b89090521 0x23bc296829f03f6 0x4e444188f1079a) (w 0x1ed45c741fb897a 0x7ec24c848506d6 0x220c14f83cd097a 0x154a09cc8f10272))))) (q (q (q (q (w 0x4c417541fb8ac2 0x12f60c189ac879b 0x14b64e285f10d1d 0x2fca2a9c4751885) (w 0x17743484561816a 0x1ed634b88f28be3 0x200e09c825b163e 0x200a476c8c3156d)) (q (w 0x326c44148038162 0x4e4334880311e3 0x253c46189a69007 0xdac498c6611796) (w 0x220a4a1c4ed1482 0x193c353886f051e 0x265609c86330cde 0x232a3c4c28f0f11))) (q (q (w 0x269e4ec82e902be 0x200c40482571085 0x23be35188ee935b 0x100434a49d98272) (w 0x177412c8b1f058a 0x190c479894911be 0x276e4ec863f0c82 0xf2405d8a930289)) (q (w 0x2bdc58f899508ca 0x200c3e087d304b2 0x27ac4a140bb813e 0x2aa432488a70a9a) (w 0x276c4d688430176 0x2ee4ec81390c66 0x2ec12c818b12e5 0x1a5c479885d051a)))) (q (q (q (w 0x13cc49b40bb8272 0xc4c1878a691652 0x170c1e2849d07de 0x1e643bf842f0836) (w 0x1a5c47980bb081a 0x202409c8669013e 0x91a05dc0f91006 0x2f2c162849d9576)) (q (w 0x2284315869711e6 0x23ac12c858d13b2 0x4e442e80bb0b42 0xc8415283ee8b87) (w 0x63436988df0892 0x1f2438b8721035a 0x1dfc0118aa90f96 0x27c1e485c3114e))) (q (q (w 0x23ac4ed863302f2 0x95c09c885d0b42 0x210c2a688031012 0x9644b982590176) (w 0x339452f833e854b 0x1f2438b87210b87 0x158c0118aa90f96 0x5e4453877f05f6)) (q (w 0x15944bf88a113a6 0x210c12b82a509da 0x16342d088eb13b6 0x4e4319885d0176) (w 0x2ee4ec88031012 0x2ee05d82fd1049 0x15a44758c43114d 0x217409c853d0aca)))))) (q (q (q (q (q (w 0x200c404842713b2 0x1dfe12c823a854b 0x1e660f88887156d 0x198409784010975) (w 0x273c4ce84018d2a 0x1e6455d85dd054a 0x9641628b1f048e 0x193c34b847511e6)) (q (w 0xa3c14e886f104a 0x234c4ec813904f2 0x1e6657b88030176 0x248c14684750b01) (w 0xb0455d48878fa6 0x228612c8aab0da6 0x202409c80af1601 0x1e6405d88d31006))) (q (q (w 0x24dc45088de926f 0x95c32487c11246 0x210c2a681390c66 0x202405d88d3084e) (w 0x1ed2401c6411006 0x4e414782b9037e 0xb1420089c2837f 0x23cc2ee89cf163e)) (q (w 0x2c0423a82a50d2e 0x1e6405d88d313b2 0x21bc141864f1006 0x96442e8139037e) (w 0x2ee09c866911e2 0x12da056c26f0159 0xdfc1dc41bf8cc2 0x180c0c78aae84df)))) (q (q (q (w 0xdcc2c68593145a 0x248c3e983d90b02 0x19243df87c10f26 0xa9631d864109c2) (w 0x24b46448c5519d1 0x1cb446f82a50bba 0x22543f588eb0f76 0x2ec11088431176)) (q (w 0x26b409c869711e6 0x11a152c00d1106 0x6242dc8a8d12c2 0x2ec14d8221054a) (w 0x11e0068883084e 0x220c05d8189175d 0x4d448942a5801a 0x19243e58701020a))) (q (q (w 0x26b405d829b0c82 0x1814038826e86ff 0xcc1bf85690bba 0x1a5c47980bb0442) (w 0xea137c53d0272 0x2c3c47a85930d6a 0x1f0436889230f7a 0x19041bf86490f96)) (q (w 0xc1c17f88a713a2 0x22ec44a8a57060a 0x18ec42180bb0386 0x1a5c479800d1106) (w 0x14f439688df084e 0x26b404880f9008e 0xa94475813908ea 0x1f4c2c685808077))))) (q (q (q (q (w 0xcc3e081df1246 0x26b4320837f0c92 0xa6c11084270c76 0x14f405d800d1106) (w 0x4e423a8091008e 0xce01d817901f2 0x1e2c2c6826f03bd 0x23fc17f886f0c9e)) (q (w 0xcc2b485dd114e 0xa94475803b02f2 0xa6c47980470a7a 0x109c44186970442) (w 0x18ec05d8091001a 0xce09c847501f2 0x88414d825f134d 0x2ec09c86a71106))) (q (q (w 0xee09c869711e6 0xce46980331012 0x31b2023c6970271 0x88402388f3057e) (w 0xa14145886f1106 0x4e405d803304f2 0x3412c88828067 0x2d5c110882513fa)) (q (w 0x70c019800d1106 0xce46988090176 0xce019804711e5 0x11e09c866911e1) (w 0x4e4477803b0065 0xee14d8af68067 0x11a019c09f0065 0xce01980bb0076)))) (q (q (q (w 0x244a01dc3a913d1 0xe5c29040478536 0x105c3cf40bb8726 0x77e2178a268273) (w 0x28fa137c6971191 0x22ca145c13914aa 0x2e0c1fb42a5801a 0x188c05d42bf8176)) (q (w 0x1dcc3c983f706ff 0x153c19e87470803 0xe541c983910046 0x150417f8ba2896f) (w 0xe5c1c9839109c2 0x1e2e1df89c08d6b 0x8c19e8ccb0c91 0x20023ccc563085e))) (q (q (w 0x2345c642a5854a 0x196432d8a8a8f6b 0x252c46247bb8c5a 0x21ec34e86ab119a) (w 0x170449a47eb8d5e 0x20262eb8a329007 0x23144f0819b19b9 0xcc34f86ad119a)) (q (w 0x10f4019419b8fd6 0x5760ae8032887b 0xca244c4890065 0x130c019443f887e) (w 0x124624880328987 0xca0adc15b0065 0x122c019415782ae 0xe9e1d380328917))))))) (q (q (q (q (q (q (w 0xca246c48d0065 0x121c019448f891e 0xeae1d58032890f 0xca257c4af0065) (w 0x12b401944ab8956 0x12ce2598032895b 0xca258c4b10065 0x131c01944c5898a)) (q (w 0xec61d88032898f 0xca1d9c3b30065 0xedc01944cd899a 0xeb61d68032876f) (w 0xca269c4d30065 0x134401944cf899e 0x1326264803289a3 0xca221c4430065))) (q (q (w 0x10e40194437886e 0x10c621880328873 0xca265c4cb0065 0x11ec019416382c6) (w 0x11f623e803288f7 0xca23fc47f0065 0x54c01944a98952 0x5460a8803282a7)) (q (w 0xca0a6c14d0065 0x584019416582ca 0x137626e803282c3 0xca26ac4d50065) (w 0x136401944d789ae 0xce26d803289b3 0xee225dc4c10975 0x130422443b98982)))) (q (q (q (w 0x126e260849a8893 0x11120b4c4c102d1 0x122454244458982 0x136e21e87ba8983) (w 0x2eda08cc3a90231 0x150406247bb824e 0x20963238a3e818b 0x2a2a3cfc6470f3d)) (q (w 0x9741c44843887a 0x10e1b080428713 0x1c1a3dec6390f79 0x191c1454707802a) (w 0x9461288b808517 0x1d520b6c63902d9 0xa043b447558c8e 0x217631c8b328ed3))) (q (q (w 0x21be221816309b9 0x230c441c5df0c0d 0x4a40b2889580be 0x22ca450c4d509ba) (w 0x10b420f880112da 0x22ee244867c914f 0x30fc1b548d389b6 0x137426b845b0cb2)) (q (w 0x1a3a22dc29f141a 0x11f41b548df895e 0x23be33e8c6111d7 0x23ba478c5591075) (w 0xa7c46680d113d6 0xdac246876491e7 0x202447788ff8cb6 0x1a6c46285690762))))) (q (q (q (q (w 0x1fac46988b311e6 0x12244ab47eb853e 0x24de129883a91e7 0x66e3f5819b10f5) (w 0x182c3f5c69b1189 0x13c3f6869f10f6 0x134028835706b2 0x122422d494386b6)) (q (w 0x108c40088b302c6 0xba24b0c40d085e 0x59446189739156 0x93c4bfc91302a6) (w 0x19f46818680932b 0xbfc45984891896 0x19243e487210672 0x21ec14f8961132a))) (q (q (w 0x1a6c462869f0d3a 0xe4431f86350aae 0x250c0cd889f0726 0xdac2d588c49287) (w 0x258624484810d56 0x16bc46286ab11dd 0x19ec33e89611436 0x250c466865718c2)) (q (w 0x188c5e049ad8336 0xbfc19c8ad50e92 0x18dc4d688bf0aae 0x11944b088b30846) (w 0x318433d867d0b1a 0x66c44f83930722 0x26b64a188cd0cae 0x2b8a4e0c6ab1189)))) (q (q (q (w 0x1abc21849c384b2 0x82c52d833c93a3 0xe4c1c885630046 0x20ec4ecc255085e) (w 0xa7c43d82a910aa 0x26b40cd889f02f2 0x60c39887ec93b7 0x215435689d9118a)) (q (w 0x26b414f887b0552 0x144027835706b2 0x227c4ed835b009a 0x21ea4ecc83b0336) (w 0x26b414f89db8d5a 0xe4c1c8878a93c3 0x24dc324478b872a 0xe4c1fb87730f7e))) (q (q (w 0x26b414f887b072a 0x277445f85570c6a 0x23344f088c50c86 0x66c44f88b71286) (w 0xfbc25d843e93fb 0x12ec24449199232 0x2b542c68679186a 0xef4311891905f6)) (q (w 0x1e2c45980a513fa 0x190c45f86350aae 0xe4c1c888b713ba 0x1a3c4a789d91002) (w 0x278446286570bba 0x66c44f8943119a 0x253e35784ae8f17 0x26b414f887b0f16)))))) (q (q (q (q (q (w 0x231432b85dd0d1e 0x1e2e4a188cd13c2 0x105c4d6c4af0fd1 0x1774347878b0852) (w 0x233432b89e1118a 0x1340cd889f1286 0xd641ab8051009e 0xdfc3cf419b86b6)) (q (w 0x191c1ca87730f26 0x22cc052891886ff 0xe4c3cf8ba5077a 0x66c45b8647072a) (w 0x20940d2883a8853 0xe5c05d85270c1e 0x1d1c19e87bf0c8e 0x152c20b839306fe))) (q (q (w 0x20920d2c3910336 0x10a43088801018e 0x191c1ca879f07fa 0xce417d833d0f7e) (w 0x105c1c9837f0e8e 0xe440cd854b116e 0x25042d788ee818f 0x1c740d2437f853e)) (q (w 0x12cc45b80c70eee 0x69632b837e818f 0x1fb40d2893710f5 0x13432480bb09c2) (w 0xd641ab8051009e 0x20ea1bfc19b06b6 0x22fa214c19b0a9a 0x242c33c83e91766)))) (q (q (q (w 0xef4311843d0912 0x1d345d283f71166 0xdfc3ca879b135e 0x66c32383950726) (w 0x23cc400478b8cae 0x1034208841b1166 0xe541c984009233 0x184415f44018c8e)) (q (w 0x10043df878b0c1e 0x31c44f84291232 0x22dc32383950726 0xf3425f40c78336) (w 0xf3215fc47d098e 0xafc33e81470252 0x51e063829f04b2 0x23340a3869f10f5))) (q (q (w 0x16d43f640c7818e 0x23344628635138a 0x1efc34f86ad104a 0x20042a582550802) (w 0x103421e843f113e 0xd5c028804f009a 0x12240cd835b06b2 0xafe2f9868e828f)) (q (w 0x233406c88c5138a 0x122426a869f0d5a 0x122415f84d4879b 0x51e0a383cc8f17) (w 0xdfc1e6c69f1199 0x1dcc38e87bf0852 0xefc20883f70eee 0xe4c0a388b30c6e))))) (q (q (q (q (w 0x51e0cd8647072a 0x2e321bfc4b71075 0x18dc208812d14da 0x122403e88b300be) (w 0xe4c22d803308ca 0xbc40f98647072a 0x97c14f816305d6 0x1f60cd814710f6)) (q (w 0x6944ca87eb1199 0x18dc1df87ed0516 0x10fc44f88b30d6a 0xe5403e840d0886) (w 0xd5c028804f009a 0xa7c323835b06b2 0x1f60a3887b0336 0xdac34d85bb1189))) (q (q (w 0x1a0432c865b01b2 0x10a614f8489141a 0x233427081a50fd9 0x1342a2869b0176) (w 0xd641ab8051009e 0x1fb20d2c19b06b6 0x16629e853f00b2 0x6944628995146a)) (q (w 0x1ddc3b9871d0f7e 0x106c21488b3174a 0x21ec14f807d1002 0xe541c980c7028e) (w 0xd5c028804f009a 0x22dc323835b06b2 0x13402c407d8336 0xd641ab8051009e)))) (q (q (q (w 0x1fb202cc19b06b6 0x1a7427080d919ae 0x13414f80590176 0xd641ab8051009e) (w 0x2e943bb871d06b6 0x22dc323807d082a 0x1661c983950336 0x270205dc6af00f9)) (q (w 0x1f405d887b00b2 0x343c630896080b3 0x1a7446680d91282 0x164459807d053e) (w 0x164357887a80b3 0x93c5f3405980fa 0x22d445f8543044a 0x2f2c66b88550b1a))) (q (q (w 0x233406c89ab1282 0x229c35588c50d3a 0x1640cd887b053e 0x1a3a03ec6af1076) (w 0x250425788ef0af6 0xa7c02c88cd01b2 0x13e447740bb80fa 0x1a02063c07d053e)) (q (w 0x196447f4147891a 0x1fac03e829f018e 0x31e4ed80bb8176 0x1f40d2c48d11d5) (w 0x10e421882a48853 0x2ec43d807d00b2 0x1fb434f8b7a854b 0x13445984230d6a))))))))) (q (q (q (q (q (q (q (q (w 0xd641ab8051009e 0x190405d887b06b6 0x13541d8889f0336 0x1f406388c5054a) (w 0xfb4052816688b7 0x49422d83c513ce 0x1ec1d8832d0812 0x1640cd84d709aa)) (q (w 0x31c46282a50176 0x16ac33c419b80fa 0xf32152c84309b6 0x1f402c819b095e) (w 0x2ce20cdc0bb10f6 0x1a7c46683cd895e 0x31c462819b0852 0x2ec43d807d00b2))) (q (q (w 0x1f6243814480b3 0x1ee26b807b09a9 0x27da05dc2571075 0x26f2063c56709da) (w 0x294540419b887a 0xbec693442982c6 0x1c841fb8339077a 0xfde3df87c90ee6)) (q (w 0x1c8419e80231075 0x1a8c462445b8f92 0x1ad602c88c9096f 0x25243f5c6971199) (w 0x190c1bf80591192 0x18cc05d83dc86ff 0x116c32180591192 0xcac1bf88bf0aae)))) (q (q (q (w 0x10f445b8801113e 0xe442068431087e 0xfda22dc6b50726 0x105c1ca83930722) (w 0xeac24384d487ef 0x210e13788cc8fdb 0x11ec1b548a79672 0xf1c23d8144916b)) (q (w 0x100620087be91ff 0x229e35a8059114d 0xdaa48cc2571475 0x116c3f688a711fe) (w 0xdfc400445b8d6a 0x10c421f83ff116e 0x23321bfc331081a 0x13431f8643135a))) (q (q (w 0xd641ab8051009e 0x95c3cc48a786b6 0x18cc1c983910f33 0x9ba4a1c0591192) (w 0x1004324496180b2 0x22dc19584171292 0x18cc4b088cd095e 0xcc445380591192)) (q (w 0x21ec0b18cba8803 0x294200824f126e 0x20ec2b189431002 0xdfe22d88a706fe) (w 0x1006228845907d1 0xdac24389911481 0xc4c2b58a250802 0xdfc44f4401887a))))) (q (q (q (q (w 0x20ea1bfc45b0802 0x1a8c46444019286 0xdfc35a493780b2 0x11ec4618a5086ff) (w 0x58c07184dd025e 0x1ad61d880a504be 0x9bc0548b211199 0xe541c9877307fa)) (q (w 0x19224c8c41b00b2 0x106c4c887bf0176 0x18e42b486b51002 0x164464837f117e) (w 0x24dc462845b114e 0x2a41278b1e8177 0xe4c20d83fd0c92 0xac46549ad872a))) (q (q (w 0x97c0b180e905de 0x230c4d68801014a 0x1efc13788cd0966 0x14843cd87930e9a) (w 0xe5c1c980bb09c2 0x23241bf88bf0c72 0x231422d88a700b2 0x1a9c43d40bb926e)) (q (w 0x2ee02c88c90176 0x20024d6c16301c5 0x1dcc4c883fd0852 0x20021fec3950726) (w 0x11941f980a50802 0x1f4419c866f05f6 0x168432783fd0e8e 0xa6c147885510d2)))) (q (q (q (w 0x93c43d899504f2 0x105c1fb86490d4e 0xe4c1c880bb113e 0x23241bf88bf0c72) (w 0x231422d88a700b2 0x227a05dc8b7126e 0x10fc21e88010802 0x2ee22d88a70176)) (q (w 0x2ec1fbc4af0fd5 0x2ee22d80591192 0xca44c7830f0699 0xff61d8843d0952) (w 0xdfc45f88f10175 0x2ee02c88c90d4a 0xdfe02c86a51191 0x10060b1865314d5))) (q (q (w 0x1a9c351887b118a 0x232435280591192 0x10a602c826f119a 0x89410e81bf06d5) (w 0x27a448b81190b52 0x231446683b10bba 0x23241bf86a30d2e 0x2004006887b00b2)) (q (w 0x10a605d88b30852 0x1faa22dc0bb0f9d 0xde4329c6010bba 0x1644648513062e) (w 0x23142b2845b0176 0x10a621484ed126e 0x18c433089611199 0x14542db836b079e)))))) (q (q (q (q (q (w 0x23142b28429144a 0xd32214c4ed126e 0x116e19484370762 0x1f4619484370699) (w 0xb243f5c4b30d29 0x21ec2ee89171186 0x232413786a7119a 0x21561bf83b100b2)) (q (w 0x104420f845b0fd1 0xd5c028804f009a 0x2ec459835b06b2 0x1b9462a445b8ad2) (w 0x26741b588cf0752 0x1774194898f1912 0x18fc32188cd0fd2 0xd5c028804f009a))) (q (q (w 0x1b962b4835b06b2 0x135242ac855113d 0xe0c3294869922a 0x2ec18e80591192) (w 0x12bc26a46538852 0x194c2b4831a918b 0x21ea18dc4290176 0x1a9c40088cd0f72)) (q (w 0x22cc4a1812304de 0x48e02c88c90176 0x177426c8bdf0c09 0xf5c466858d08ca) (w 0x186431f88a715aa 0x1dcc49181230c2e 0xce41bf87470e92 0x15a444f883b05fe)))) (q (q (q (w 0x18ec1c983910a7a 0x16446480bb1166 0x2b52329c429117e 0x17742ab82ff1416) (w 0x18fc37288cd113e 0x18ec1c983910c2e 0x16446480bb1166 0x194c18d8429117e)) (q (w 0x1dcc091883a8637 0x155c17f83390e8e 0x2ec45983930722 0x215418d8429117e) (w 0x232435283b08247 0x98218dc12300b2 0x2ba2130c4af1912 0x22cc1ca88b70c86))) (q (q (w 0x177413046538176 0x194c091837f0756 0xe4c19c87470ee6 0x155c05d88b305fe) (w 0x10a445f831b113e 0x48e02c88430722 0x180430484b10ea5 0xe041c184d509ba)) (q (w 0x15a41d8845b063a 0x107c21187e9113e 0x134091840d0822 0xd641ab8051009e) (w 0x10a405d88b306b6 0x13602c88c9096e 0x13e02c86a71191 0x1461d981650065))))) (q (q (q (q (w 0x2a42091c43719cd 0x20ec4a188010872 0x1904091889f065a 0x16446483f7009a) (w 0x9860a9805e8247 0x20ec2a68b250a4d 0x9bc466804f10f6 0x10445d287770e3a)) (q (w 0xe5c1c98123116e 0x2ec4598059072a 0x1361bf804d0c82 0x13e3fc800d10a1) (w 0x16622f84610c61 0x92a05dc4591079 0x33c05480690856 0x1c5c368801f0196))) (q (q (w 0xbc4161821880d3 0x9be150812385d6 0x2992150c3b3069d 0x8c4484431b8712) (w 0x5d451a423195ee 0x30720bac09104ae 0x281a1abc65b0cb2 0x196418a8bc90926)) (q (w 0x1ff21acc65b0c5a 0x95c11b829f012e 0x1a021adc24f04a6 0x1a7c43f437f845e) (w 0x1da415a86e68713 0x246458780cb022e 0xefc39386d1001e 0x1efc3e587c10c4e)))) (q (q (q (w 0x108c0118a350876 0x1f8443b88670ffa 0x13c34f8af910f2 0x8dc4e4829f0712) (w 0x19741ad809706fe 0xbec339863f06b2 0x14f428d83810622 0x18ac5e485c10a2e)) (q (w 0x20d208bc04d011a 0xa7c08b86730d3e 0x146c1c0837f046e 0x45e5e4862b0b82) (w 0x64415a85d10dd1 0x4dc36381b3040a 0x244067833f161e 0x1c8412d87fd0046))) (q (q (w 0x1f2c3e489690da2 0x18dc21187311552 0x1f8443388511112 0x20d457c887f10f2) (w 0x197434f869d0d36 0xdb4339863f06b2 0x145c29e831105f6 0x146c11e829f19a2)) (q (w 0x93c5e4862b0b82 0x45e02681170476 0xdaa11bc18d0341 0x196431585151306) (w 0xd6e14f83570cb6 0x23641b6c2310ac9 0xd6414f86730d36 0x242457b437f822e))))))) (q (q (q (q (q (q (w 0xd6a1c0c56704b2 0x964484437f86fe 0x83c652824a8723 0xe442b388530102) (w 0x18fc29e825915ee 0xe4631b842704ae 0xe461c883810ffd 0x5e41c883811159)) (q (w 0x19cc1b68bed0312 0x159a1c0c29f022e 0x45c1c088390462 0xe061bf835b053e) (w 0x5e412b89710359 0xdb44074391822e 0x14f414f81170722 0xdb6107829f17da))) (q (q (w 0x45c2b2829f0461 0xe4e5f6880e8723 0xe5614f80230722 0xba417881651155) (w 0x1f1c324824f0d3a 0x83c1ca836d0d9a 0x18fc29e829f0406 0xdb621186370ce6)) (q (w 0xe4e1c8869b0725 0xe5614f867306b6 0x95c51a8acb0f95 0x18fc1ad853d072a) (w 0xdfc1c084230ce6 0x8c1c9439584b2 0x19cc1ad829f072a 0xe041ad836d0702)))) (q (q (q (w 0x1f0c0d6436d86fe 0x8c51a87cb0e2e 0xdb45f687f904ae 0xa7c08b818902f2) (w 0x19cc31f835b0a7a 0x21221b6c37f0702 0xd6c1b683910d36 0x157441c435b8ce6)) (q (w 0xdfe1d584dc86db 0x136426e8439097d 0x1f621c0c055075a 0x13435f4391809a) (w 0xe5602687568727 0x1aea029c04d00a5 0x1343624397809a 0xfde026875c875b))) (q (q (w 0xd72214c04d0e9d 0x134008435d809a 0x10ae026858e8023 0x2eb222dc04d1301) (w 0x13417c445f809a 0x118602686e685f3 0x345a09dc04d0275 0x13467f44b7809a)) (q (w 0x149e02686c68a2f 0x1d7a2c7c04d123d 0x13442e4653809a 0x13ae02684ea8d77) (w 0x5ea23cc04d08f1 0x1a7c339404d809a 0x15c2f5860482f7 0x14441c6804500de))))) (q (q (q (q (w 0x1a041d582ab1366 0x1a7434d848d1112 0x19cc1b583570cae 0x6241ad86590cb6) (w 0x14da35fc17b022e 0x6342b2896714a6 0x8c34d81ad1112 0x1c5c08b81790c56)) (q (w 0x19243e487210f96 0x21e42b1863f0846 0x196c339836b126a 0x21fc31b83570cb2) (w 0x258c19546c586b2 0x25145f146c78a6e 0x259c1bc86c7031a 0x108c0bc862b0aca))) (q (q (w 0x24d443c85630c7e 0x196432d867306d6 0xd6443f863706ae 0x1b1e08b86c50ffa) (w 0x854372cbb517c5 0x1b143fe86c71112 0x18fc08b81790312 0xd6443f84230c6e)) (q (w 0x24d443c88350ac6 0x196c339836b0d7e 0x5ec1ad83570cb2 0x92465080f6822f) (w 0x2c41b380970116 0x24d408b824f0532 0xd5c32e862d0d7e 0x196432d835b06d6)))) (q (q (q (w 0x465878010822f 0x28321abc92b0725 0x1cec1ca43598cae 0x59411282ec86b7) (w 0x11ec2d48c2c872b 0x23f2339c48713ee 0x115c04546bf8bae 0x1b2437946c588a6)) (q (w 0x23a44df80a90192 0x2b3c04888b10e5a 0x121423e882f0282 0x15642a1845308a2) (w 0x16ac47d8c2d0306 0x3184232858d0b6a 0x95c14f8a0d0cf6 0x2234213863701a2))) (q (q (w 0xa8c4d546c7801a 0x34444686c710ca 0x18c2363c905001a 0x16d448e46c989be) (w 0x8744e346e7822e 0x16a42b28603190a 0x175c474825911f6 0x19043218a9702da)) (q (w 0x5b63198aa90c2e 0x1ba62a689f50c91 0x19244c7864311d1 0x66c47d8559152e) (w 0x18cc0b688b10dd2 0x15a41fe416d84ae 0xff61e2832911c6 0x1a5c3c288e9120a)))))) (q (q (q (q (q (w 0x1a8c20d842d017e 0x1d3e34b88dc8e63 0x193c43a828f0aa9 0x16b4432828d07a6) (w 0x230c02f85db0c0a 0x11ec0a9882f185a 0x1fb401984650916 0x15561d8805109aa)) (q (w 0x193c43a828f1225 0x219414683d28eaf 0x131c4178757008e 0x51454b84650916) (w 0x2a5c4748555078a 0x1e1447d888d008f 0x1d3c39886970d4e 0x109c216840d017e))) (q (q (w 0x11ec61647318836 0x21f45128757890e 0x23a42b5875d8626 0x2fc34b8a970f0a) (w 0x1cc6398841b085a 0x1d7e1e3847b1215 0x1d3a28cc6d90a31 0x24fa36cc4270e62)) (q (w 0x11543184731886e 0x1f0e276876988a6 0x1f660b281531129 0x11443f4ca411859) (w 0x20061d8803309ba 0x1f0e27687c30fd1 0x159c35f84ed0fd1 0x1f643e184d90176)))) (q (q (q (w 0x3444683b10d7e 0x159c276869711ba 0x18cc12b86d90dd2 0x16344a28aca8f87) (w 0x2441ed86f50ee2 0x9e414e882f08ea 0x223412c87d91226 0x6640d046f5801a)) (q (w 0xedc45589c70fd3 0x23a412c86f51077 0x2aa430a86190c86 0x1f0c45880230ac6) (w 0x1a5c46e800d111a 0x1b643748a970aca 0x1bd6352863304ae 0x1f4426e8a670639))) (q (q (w 0x15a421b83290fb2 0x574489431d8762 0x4d45af47c3853a 0x60c3688865147a) (w 0x2441eb8a570ee2 0xbfc3e1882f08ea 0x23a412c831d1162 0x28d430c86430d4a)) (q (w 0x223437a88fb0ab2 0x18cc37488dd001a 0x2a5c12b86d90d2e 0x17c45587e88deb) (w 0x20f6374816502a6 0xec4276867309b9 0x156445888fb087a 0x1ba43248aa90a7a))))) (q (q (q (q (w 0x121c0b68c2c8ce7 0xcc26e84a908ca 0x190c47484310c2a 0x2d7c432891304f2) (w 0x223441e867304b2 0x18cc54b86f50d4e 0x20ec12b86d90d2e 0x19cc32188e904b2)) (q (w 0x1ba4353888d107a 0x95c36c86970c66 0x5b635286f5152e 0x15a427686bf1001) (w 0x2945be46738762 0x9e432783d28db3 0x29412f80e28dd3 0x23740528cbc8deb))) (q (q (w 0x22c420b842311d2 0x2006206816d1026 0x294074802b1241 0x1a9c446825d02c6) (w 0x1034352816d1026 0x2d425f483b9002 0x11c05283f501c6 0x137423d855504ba)) (q (w 0x22340b18a970762 0x5b4409883b0d4e 0x23ec400840d0d4a 0xac4558a42808f) (w 0x2dc12e816301ce 0x104466088e88aab 0x204c206804711ba 0x10e4660404782da)))) (q (q (q (w 0x20f632188e91077 0x110c46e85531161 0x1dc0194843887e 0xf1c05a84bf005e) (w 0x1b6465a80e301d2 0x22c42a988dd014a 0x23ec421816304ba 0xf4c02a89208aa7)) (q (w 0xcc2328451097e 0x154c2aa83b109ba 0x21d4417864f1086 0xa6c147829d10ca) (w 0x58c54b831b04f2 0x156402386a7111a 0x1a940b6881311f6 0x32dc5338818808f))) (q (q (w 0xec419784dd0066 0x110c339856b0aaa 0x154e44681630cd2 0x12fa2b0c0550ac1) (w 0x13740198451197e 0x230c17788ab076e 0x19ce0b1825d0ac2 0xbc19087b501c1)) (q (w 0x12fc02a80b51242 0x3823dac25d0942 0x230c05a81330106 0x974455802f05de) (w 0x18242f585648107 0x246c24f8387151e 0x15c1db822509b2 0x20e0b187b50106)))))))) (q (q (q (q (q (q (w 0x136406a80db0d89 0x58c1db822500fe 0x230c05a8c3c893f 0x127c45582ef0d8b) (w 0xd84024816304ba 0x127e18d829b053a 0x1fc06a80db0115 0x12b446182ef1156)) (q (w 0x127c264845908ba 0x11d404183610092 0x10fc21c88dd11d2 0x20bc2a988b10ce6) (w 0x2a5c18d829b053a 0x223412e8163107a 0x204c31986690d4e 0x11e02386a502da))) (q (q (w 0x104446e80a51975 0x9740b1855511d2 0x1034352816d1026 0x231a023c0471002) (w 0x2232041c25b016e 0xca023c6a7008e 0x11f458c408b9506 0x1176246836a81ab)) (q (w 0x2c6224fc41b11a1 0x1a4a2a9c5a90b6e 0x16fc58c4673895e 0x12ac2668a710c0a) (w 0x54c02f85e10f1a 0x16b458c47b58442 0x2ce458c48018b7e 0xedc2698a749033)))) (q (q (q (w 0x21561db80329087 0x35242ec6591631 0x21ee32b867d18c2 0x19f463085ab01a9) (w 0x21fa06ac8d90cf6 0x94c41f487d8d4e 0x227e2dd8cd2912b 0x1352453c117162d)) (q (w 0x3644cc48b38952 0x22fe35188d8916f 0x23260a9816500bd 0x233660f84370659) (w 0x9de13b85890c61 0x9ba2c4c43709a9 0x270a137c2a704b2 0x2374330887d0536))) (q (q (w 0x2312400c8010d2e 0x200445f48c58cce 0x18d436484fc9003 0x238e355847c8d93) (w 0x236458c865b0cfa 0xaa42de85c70b66 0x12322e3c80111b6 0x196432d8b190d3a)) (q (w 0x171c33d80d90d02 0x2b7c45545c78552 0x20061b182e90582 0x236a462c40d1189) (w 0x23f62e388f18d46 0x88417683950f69 0x1a9434b88dd058a 0x236c14d88fd11b2))))) (q (q (q (q (w 0x171c46d887d0b8e 0x171e154897a872b 0x1a4a201c4af0805 0xb423dac2cf0966) (w 0x2c6247ec5df0bba 0xec53d86610cbe 0x59201dc5dd0ad2 0x1fa40a549098d4a)) (q (w 0x26e20a5c599058a 0x26c446d47e98af6 0x245635588d89217 0x236448bc6ad10fd) (w 0x25043f4887a923f 0x236c34d88dd01b2 0x3b42c747e98d46 0x24543f4891e926f))) (q (q (w 0xa7c47847e991b2 0x1fa646c87e9122e 0x140239ec73d0f5d 0x236a181c1870606) (w 0xe5448548f18d2e 0x245e1c4890b8d2e 0x1f2c011871719c5 0x96c412883f100a)) (q (w 0x56248fc635049e 0x9a4133811d036e 0x1840f486270c3e 0x148413d8b3707f6) (w 0x21ac05482af119e 0x91c39387730f26 0x6343df80630496 0x18d43f380c5104a)))) (q (q (q (w 0xcc429f84e10c82 0x18e46e8321082e 0x18a062c48d0cf1 0xe5442c891f112a) (w 0x245c46a87e90bda 0x5fc2bc845e80c7 0x168443586fb09f6 0x1a5446d86630b9a)) (q (w 0x12841e189ed0d26 0x26bc3a68b3707f6 0x304c3ca879b0f2e 0x2a40d0818d038e) (w 0x21fc12c8b1f058a 0xc8448b88dd00c6 0xe5442c87e7082e 0x14fc27086410c6a))) (q (q (w 0x271a031c33111aa 0x1a9425781650f1a 0x2f9c55b829f11b6 0x47658f80bd1186) (w 0x4740acc90b11b9 0x47603188d10fd2 0x253c60f427b8712 0xcc4196827b11ba)) (q (w 0x47443f806311a2 0xf743658ce280c7 0x21fc41f88050046 0x18c127825904b6) (w 0x235431a839510b2 0xdec01940638c82 0x51c58c411d89ae 0x35432c865b113e)))))) (q (q (q (q (w 0xbc4374886a84f7 0x97c1ca88590f12 0x230c259874e8787 0xcc41f84650786) (w 0x110c1d8816309ba 0x23543f480631146 0x123442e80d48787 0x11441e188db053e)) (q (w 0x17b40b184dd0066 0x18c45183b10886 0x2dcc0d843c38fd2 0x1f2c3e08717135e) (w 0x187e0f986f88af3 0x181430f8abd0fa9 0x227c06c8b190bb2 0x137422888db091a))) (q (q (w 0xcc257832f0966 0x18c45183b10886 0x21fc34f88dd0fd2 0xf0c43f86a70786) (w 0x36446786908c4f 0x17c2f086a711b6 0x2374313815102c2 0x1fa41e1887f0d3e)) (q (w 0x230c14f89a68787 0x236c357887f04be 0x21fa313c3c30fd2 0x1a9431346e98d5e) (w 0x96c4e646278786 0x1a741e146278c4e 0x161a1e1c62711ba 0x236c118c29f0462)))) (q (q (q (w 0xe5442c85430b42 0x201441f825711aa 0x98401946278786 0xec425780510f1a) (w 0x54c258803284c3 0x234413081588963 0x189c206841b0cce 0x201403188a30fd2)) (q (w 0x123458c41598786 0x2ce435388db08fa 0xec421b84af09aa 0x11f424688188c4f) (w 0x15e446d89c50986 0x150c324858d0b42 0x189c468832f0836 0x1fa41d8869f11ba))) (q (w 0x14fc27086410c6a 0x23540c180631146 0x82c1e1880504ae 0x216441f815910fe) (w 0x56443f86af072a 0xc7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979736741036036),(6,5704785945),(7,126033652970105136648265733),(8,2084403467049405538270549240869736170755609450394121609236),(11,13208400238713586335751),(13,1139541012483276844),(16,693273021061321329719944314897),(18,54503702640835042062978554688285376516),(19,9740205143287027277828),(20,9335119974268909715500),(25,999917878492004448),(26,139105000063133),(29,77077913394042211673096276),(31,1148557009375502556),(33,72846414752968926645887181),(35,1693493106324774953),(38,262470491963644308956066914310),(39,864785696656367660),(40,8191327256760424734816),(41,1823983139865886726),(44,15168397467),(46,1540249),(47,11678236816),(49,125358553489492),(50,49183829455608642626948272235716313105),(52,8782738951750948502671774907006993),(61,999920078052008032),(62,972894631594926176),(65,118208305766544),(69,70730314881228268754960480),(76,118211795435673),(86,777510369516953323218047008791),(87,12544348967910376710169),(89,72845197015620544632070284),(93,15168430299),(96,107598567373788947568500777),(97,1022571720197425513278413840422),(98,1139548160517578848),(99,1062975420436652134),(104,139105066270805),(106,76473782417528632688509012),(108,16980598910),(110,9261256434031359631513),(114,972878684850667668),(126,1144036915261628577),(131,17114505373),(133,116552594948121),(136,128657156366540),(137,1026926279699988517),(139,16980599013),(140,1085498367449604297),(142,999917878290677856),(143,12618104419557713666070),(145,869298094524965024),(156,103367511472574634396368969),(157,14610114065644726198278),(161,1540314091997552725),(162,120960776315090),(163,1139540461855670368),(164,9335133460322874892329),(165,1148524020469309542),(166,88521357631584),(168,88521357598816),(169,106113677910112),(171,88521223381088),(173,88521223315552),(174,106113677893728),(176,88520954880096),(177,106113677860960),(178,106113677795424),(180,5940563246247708852321),(181,5132068635410553624694055472922644),(182,1693493106256977945),(183,3449113),(184,89464347826477860678557704),(186,292185284921710921637641297945),(187,124825206662251983023669283),(189,139105067114561),(192,138551350796352),(194,107598235323386772274356229),(202,1324083581899038754),(203,1324114368627269666),(204,11745419366),(205,125908377215072),(208,12953567398),(210,139103926198368),(211,31435650370190558779121689),(220,8597182655677521379431),(223,1148538314456154256),(224,128655344099495),(226,3514649),(227,13208332681419566948390),(228,94905362591999278646140963),(234,140204511576208),(237,59154459341241429000934858529748852834),(238,10957852425724612870180),(239,113643380997850724399775769),(241,108203214755541699262816303),(242,32644834507274263938359332),(243,886400735498763035597200678959),(246,130870278536229392593797158),(251,89464680070537568997154854),(252,75566645439072129009574063),(253,18777536190788711387962550160942465049),(259,1135037413527871660),(262,16980123801),(264,131945757810733),(266,864785694038827049),(268,106114751766686),(269,132503030833310),(273,16106659880),(280,16980123751),(283,12953567271),(288,10201079865),(296,2048704128861886609078791503609881),(304,77077913303971868393873504),(305,12885925928),(310,3088665),(311,12953428125),(312,105016045437099),(313,10884146518071693852718),(314,1126006022466928827),(315,75566276387071223366107239),(317,76473450376135305916579924),(319,16980345019),(324,1135009365041324077),(325,35062649221489629466271800),(328,1139543209829302374),(329,103916399198252),(332,12886147129),(336,65289410742128094764662880),(338,626470505776583494769785249888),(349,106115691405456),(350,138554572243041),(351,9408965510005771714769),(362,138551351042112),(364,2393611566755329507406056668708884),(371,3346889773514483057635307064467494),(380,3726688208735562678276),(382,14295769245),(385,881448370657337264749163159557),(388,11953868503918762827780),(389,441055131074998500295708946842028263940121),(390,11953940565911115702276),(391,1053962173867958469),(394,1053968221517553861),(397,132504104698009),(398,596756015640326151694317305952),(401,59485062437015105915108400262820184068),(402,3813588059175486950821527250374838786812067844),(403,179227241136199),(404,118210990497894),(405,14362935495),(406,13423403111),(407,14362927207),(409,76473450488750592482312220),(411,138550008356908),(417,8117526774615044055188),(418,13208400242012121243718),(419,206718655463452),(420,1135012671697289277),(427,19948973277235043740205060),(428,140204712886465),(429,1463728159052103746),(430,1824016129241743426),(431,732891939128536610253557800968),(434,125908377100461),(435,16979828889),(437,15705260236),(438,109958746939432),(440,102762974708232082422341652),(442,7221280614359363798183568682098724),(447,8892321554207039815776),(448,628940038920755726285538467936),(450,125358554259597),(452,116561118486612),(453,117110606332057),(455,138551351410732),(456,3800475185030400884740),(457,1783450743219552262),(458,14228496468),(459,1765436344710070278),(460,11007107220),(461,16980287681),(462,160632553081960117511931400151276110512169),(463,12953428121),(465,14462679743887837822992),(466,12396716473473078755344),(467,114912724066400),(469,132505178579040),(470,1841997538375368710),(472,132505178546272),(473,114912455172192),(475,132505178087520),(476,941364485729419361),(477,1080978823225868432),(486,1148550411902967904),(489,309521885859327508242703425577),(490,107598235323379625314517013),(492,12544200349672429617172),(494,113643380997849624888147993),(495,102762974757775526815367188),(496,292185284921710918889868861460),(497,1139532216323973222),(498,8449599696438547857613),(501,9335178528762594173030),(507,1837526928123854914),(510,8892299034559366611040),(511,122610110759111),(512,1148550409083887712),(513,9408812373322977820768),(515,13208332683068834390054),(519,12544240881519320178708),(526,2352999700083914394583731783573529),(528,777463219196383572383053897757),(532,1769972933713297474),(533,7971868421699069449160649796501540),(536,119311441764448),(538,120960709206169),(539,119311441666144),(540,119311441272928),(541,292185284589669533260483854356),(542,119311307448416),(543,119311307055200),(545,119310501748832),(546,977398781112287329),(548,977398780306587745),(551,8377477000597060416286307802914836),(557,262470491963644309505084358662),(558,1139539363418030176),(559,32040260867454665727688710),(560,387334858734755856),(563,102762974748767778006278164),(572,307041169819187842248815951900),(573,121510733455456),(574,139103053766752),(575,121510732996704),(577,1053963823134769180),(579,121510330736736),(580,139103053717600),(581,121510330343520),(582,139103053652064),(583,121509793472608),(584,139103053258848),(586,1067479014090604588),(589,8154442781860312612961),(590,104465954095207),(591,963886874463207449),(593,120960574849172),(594,139104395952301),(595,8032096675049588280127517135863814),(596,122610245099616),(597,140202699612256),(598,122610244640864),(599,140202699579488),(600,7969961828124573556832),(601,140202699120736),(603,387334858533429264),(605,1004422578033639521),(606,107598567364772951415431209),(607,1144036915530088606),(608,1139532208202743836),(609,122610379333728),(610,122610379268192),(611,122610378874976),(612,122610110832736),(613,122610110439520),(614,122609573568608),(615,121510599204960),(616,121510061940832),(617,119311038685280),(618,999920078052524128),(619,999920078052130912),(620,999920077515260000),(621,1139548708729856096),(622,990910679237263456),(628,124825391170226766032961571),(629,318055458698229378802318810305425890917779585531691012),(630,15369789542),(632,15772442726),(633,128658163130471),(635,14765719765),(636,1139548160853369020),(639,13134568226422339960868),(641,113643380997851275766202393),(646,9408902456309232009318),(651,59152998829464836807049202854514442244),(652,72846340952480183121256612),(655,1144045712696664167),(659,277327586008310771481005129734),(660,128108339716198),(661,131407277252710),(662,77078356178966320552591580),(663,124807925784678),(664,131404995551334),(665,1071984269831225446),(666,1071984269830963302),(667,1044959371652808806),(668,1071984267951915110),(669,1071980969417031782),(673,32644797613786116519206953),(676,140200283406489),(681,8892398122548403535956),(682,7969961824276282810464),(688,7969894260933808873625),(690,132506789388390),(691,128108474212454),(692,132506789159014),(694,128108407095399),(696,13134581738870489555012),(698,1603340847884836900),(700,34439041093239171465292842389228192041439504703524),(704,63145226128568818185899969870798749716),(705,137454994415826),(707,16980123812),(708,8191345278856522702944),(711,32039854976030798694629380),(712,126941380505638513257439277),(716,140200686092448),(718,1080989263283986477),(728,129207985799341),(737,245465779434654195702475704961862841287154245935767560),(739,140204713017517),(743,35667296630261778424987684),(745,13503584177088541573166),(746,13503584176538450182190),(747,132507192090726),(750,140203907735654),(751,132507191599206),(753,140203773485158),(755,140203772993638),(756,1080995317913337959),(757,1144045712696524903),(760,1148555360107741286),(773,1139543212245393510),(783,140203504574639),(788,1032478869355459469938767912995),(809,15053106174029839482925),(810,8892402627796157202577),(818,9261296970277437530260),(824,120960574849181),(825,1148555358362910816),(826,139105066459262),(856,76473450488743443911147548),(857,1193490187418648580),(858,4888635186063865384951494271508576),(859,1769950939722072068),(860,732891635790277062173288349721),(861,32522202727454805609121757346289518554658002485252),(862,125906699264148),(863,8892389116999154401382),(864,12544308438262711230531),(865,1842008533760000004),(866,1085473625820504217),(867,76776124165545381031387161),(868,107603622263554153680511012),(869,3088681),(870,3481897),(871,3449129),(872,3547417),(873,14429913254),(876,8412688192243150422169),(877,3318025),(878,2760969),(879,139104999932061),(880,1139541012483276900),(881,139650862661745),(882,3103500858270663012547940049035300),(883,139104396026049),(884,116561118240852),(885,564565342529717118843216199725),(886,3252503),(887,562205623273948927328412147479558953918485),(890,7969952812676766965910),(892,140203504681135),(895,732891937394506636878170759173),(896,3547421),(897,15827869416879370706970),(898,3481929),(899,2435177405305369935876),(900,3252519),(902,3006759),(904,13134568225872584286281),(905,70427898945374174793859209),(906,2793769),(907,3547433),(908,3186987),(909,3547437),(910,3481959),(911,3481969),(912,3514697),(914,122105640140007374858846224),(915,3383611),(918,3837337146331765342228),(920,118210989703264),(922,3547457),(923,3187055),(924,25390246441303525124259844),(925,3252549),(926,3006789),(928,140204511191207),(929,3252551),(930,841874792916708181866770505748),(933,3449161),(934,3514711),(935,139652204830804),(937,131403519107230),(938,455593068023513685355125088276),(939,9371999953267587006560),(940,12953551012),(941,17114341563),(942,5152328796552606955800385675051104),(943,8449595192838920413280),(946,1139543211641512124),(948,15168413915),(949,3449173),(951,3514709),(953,3383639),(956,130306423800013),(958,137454725931218),(959,12953354388),(960,139100904849436),(961,117661167190105),(962,1144024266716463193),(965,5172640922157810484558671432556640),(966,1148550411030372527),(969,3383655),(972,35667591683584768331816985),(975,103366958029716727928602697),(979,12953567385),(982,17114341529),(984,125357748199527),(986,140204511060064),(987,1130524467246309524),(988,140202162528409),(989,12349350047),(990,1032479775680835256241600561188),(993,132504104444000),(994,732891031327367254858969456648),(998,101165808427144),(999,8560320698774942449828),(1000,70125630574459423805980768),(1001,3416445),(1004,72846340857886445178503264),(1005,12544348967910376710164),(1010,117110941909145),(1012,16107864148),(1013,1148548759615168608),(1014,8892330561406831796320),(1024,584369663112244730946353758381),(1025,1139536613565079654),(1028,9335137998015416631398),(1030,13872483023715849142297),(1039,1053962173263609884),(1042,13872474017617045692472),(1044,113643380930293430313361433),(1053,14429659232),(1054,1143998426448322656),(1057,72845787460067835063435360),(1059,13422633063),(1066,8892330561403274535008),(1067,881448370989410184924271812644),(1076,66498890009090488085520480),(1079,8117504251668567629920),(1085,77078356106892780575129684),(1086,116561118470228),(1089,8892375593002575716454),(1091,8458074324795401573762395369873428),(1096,534980375342545728000057058022040392638470),(1097,732894659248524229666949767173),(1098,116553870221369),(1099,102765963355508643472253010),(1103,9335137999113988767828),(1104,596757224750631225307387707488),(1107,139104396026076),(1109,12953575568),(1113,8117553799512282759264),(1114,1053963823135424608),(1115,139103590260862),(1116,9224218816399864447120),(1117,1139548158973935712),(1118,8892199941622730260640),(1119,131955623436372),(1120,7933005276386017091720),(1121,132504104607902),(1122,77077138536215524167319641),(1123,101165875511440),(1124,106114550341728),(1125,140200686117008),(1126,999918428717113440),(1127,17114325136),(1129,1139527817203515488),(1131,1139548160450371757),(1135,1148555359906619488),(1137,139103053766769),(1141,1139539363417915488),(1142,9408924951217289035934),(1143,1139548160383221856),(1144,138552693219412),(1145,1139529467275976800),(1146,102763306875729497698246676),(1150,72846599040244785240850534),(1151,120411020501088),(1152,1031442525658071142),(1156,106113677795453),(1158,137454323122278),(1159,71939646556238516089069670),(1160,12819243169),(1161,132504104698016),(1162,131955623206996),(1164,84628054328766330044620820),(1165,1135036313546424476),(1166,139105000063169),(1168,106113140916326),(1169,3416405),(1170,32521712264889335735895055099602797807645413941284),(1171,999919528229519510),(1172,3481957),(1173,1787965338231554052),(1174,9408924974860010389606),(1175,9408979020804519182438),(1176,9408924965512081317990),(1177,12349390997),(1178,1062975419899781222),(1179,2150123604822501335320604474130436),(1180,14429913191),(1181,12349391001),(1182,1360025),(1184,140204713017537),(1187,132506520494182),(1188,1148550411500175462),(1189,9408979020802237669478),(1190,1135024762164011111),(1192,49186324496560925470323257069090971686),(1193,124826092412252981700476978),(1194,120960776315028),(1195,120960776315033),(1196,89467041551042968243478536),(1197,999917878962200774),(1198,7379562389336584855597),(1199,812119194395164532798566768648),(1202,16779067605),(1204,3449209),(1205,846808417636565098480897024082),(1206,139102516682905),(1207,12752191641),(1209,869298094524989584),(1210,1148557009375182950),(1211,14295728312),(1212,9408924973208125767857),(1214,1139548158973935773),(1215,1085473625686343776),(1218,16779067541),(1219,12349374617),(1220,1253479),(1221,1085496718383169638),(1222,101715093749800),(1223,1085496717242605670),(1225,113945538557683450266665028),(1227,125907034898605),(1229,15348222557861031116856),(1231,12617973913),(1232,14295449750),(1233,102762974703728481855021076),(1234,1531271707766587412),(1236,990912329042010260),(1238,65289115531148881464295520),(1239,3416421),(1241,76775681939150651088568423),(1242,1085496716101468262),(1243,255046176864330879080394727460),(1244,140204511707329),(1245,1603338098971279396),(1250,140204713017564),(1251,968380035106193552),(1253,16911966248),(1254,140200081875097),(1255,1148555360107765862),(1256,119311441764417),(1257,1062977070777794662),(1258,106115221536912),(1259,106115422945430),(1262,9408979020804116889702),(1263,1139548708125474840),(1265,140200283406486),(1266,107602773289986198843457572),(1268,9408924974858399981670),(1269,140203504705638),(1270,140204712902849),(1271,140203504681062),(1272,693303849223123828823946371080),(1273,1053962173263904832),(1276,999917878961684563),(1277,12617719956),(1279,17114710203),(1280,963853891127795736),(1281,99135754527523827993837585),(1282,103367511432038939215175702),(1283,120960574963908),(1284,999917878962176153),(1286,139104999932097),(1287,1148519070318067814),(1288,1148555359906439343),(1289,1148555909393907752),(1290,118209849376921),(1291,139103993217126),(1292,76473450452709699896279142),(1293,76473782548155568582361190),(1294,138548934877212),(1295,130307430572135),(1296,9335106465120168443968),(1298,1085496718383685828),(1300,1085496718383431782),(1301,9408924972660584398950),(1303,139648446636060),(1304,1693410090444988472),(1306,13872483025365921890329),(1307,9408979020804519690448),(1308,9335119974268373672000),(1310,693272114366956623696335413268),(1312,1085493419445952713),(1314,103367511405016791560798230),(1315,58337681405931764204232855),(1316,8376927351593282970459234346778646),(1317,7221379649562506678158901750562836),(1318,9335043398780787884076),(1319,855785095411523737),(1320,8892375600152220139696),(1323,257522056795314166894040481812),(1324,1053962173263740972),(1326,1148555358832697488),(1328,1148557008972849372),(1329,139654083887169),(1331,8560284664479895593158),(1335,102762974726247580644352020),(1337,9298154428528259072029),(1338,869295894964732048),(1340,1085498365838729361),(1341,9408965510005838938344),(1342,742796666782169733297973993489),(1345,128657827537100),(1347,8560307181378184986726),(1348,9335137998565373460582),(1350,1085495068914647213),(1351,1085498366912733360),(1352,999917878962077849),(1354,139654083879024),(1355,17047617661),(1357,140202565394622),(1358,118210252177567),(1359,117657945448533),(1360,120406859235476),(1361,1148555360108003430),(1363,25423838436420480801290834456969814052),(1364,113643380997842478062567465),(1365,14429962424),(1368,131956697014313),(1369,139103523242137),(1371,1148524020201029792),(1372,16779067607),(1373,11678310503),(1374,905319193217540233),(1375,139103590351021),(1380,693292062196459156729611100180),(1381,8782738951750948502675624271486984),(1382,881448370804924729788666847273),(1383,250093207523047756379608817689),(1384,1080992568060772464),(1386,19275996696640531701773554442528407620),(1387,19275915559573569796012425065751937032),(1389,103364361879589),(1395,12953518237),(1397,128657491853352),(1398,140203706269889),(1401,89467041551042968243478564),(1402,107598678076773038303813667),(1403,12953550996),(1404,139100905013276),(1405,732891938021731961982089986073),(1407,16980123796),(1410,102762974726249779869425684),(1412,1540282755446382614),(1413,886422497639318679062586384482),(1414,1139541013222342768),(1415,693273020434064475570141560849),(1417,9335119974268373172288),(1418,732891937394493123879929782280),(1419,1139548160853319900),(1420,1053962173800874068),(1421,12617810077),(1422,1135035763589218428),(1423,140200686059670),(1425,17114341542),(1426,17114341415),(1427,1139543211641413672),(1429,106115556016156),(1430,116561655046169),(1432,628911625031406149845175746576),(1434,1032473428561955796012945801221),(1436,140203907703006),(1438,107598678076774687773073476),(1439,693273020434028447872634224648),(1440,89464606297072073175277604),(1441,8892393622246639665327),(1442,107598678072269438676475945),(1444,628946385854892998704788848712),(1445,72846562344937562421387461),(1446,6937215492203931453302013296164921),(1447,846808417636565098480897024085),(1448,16779067611),(1449,703177749821822150881258446868),(1450,19275915537287626663686616996913905672),(1453,59157542118928731860879056489618776132),(1454,107599010100150317097525289),(1455,1085473625417818272),(1456,3992279881050162409759403015751275290189701128),(1458,1130525566757953734),(1459,1022435876964696212),(1460,94905178111039494720577559),(1461,11141324950),(1462,693273020434064477219677478917),(1463,9335137999664684048585),(1467,72846488485888830138253452),(1468,7859258841836089974932),(1469,1139543212245614718),(1470,8412688192243150422164),(1471,89765988985562362099712008),(1474,137454121836757),(1475,1144036915530088609),(1476,19275996696640531701791573239889805380),(1480,16980123669),(1481,131954817966121),(1482,139102919499964),(1483,886400735498763035597200875593),(1485,113945612425733335698653254),(1486,1139531116745236628),(1488,990910679707459780),(1490,103367511432038939215175750),(1491,16979959961),(1492,71335183677961896250147016),(1493,125359158362309),(1496,12953428005),(1502,14295769276),(1503,14295769261),(1504,126034796753829742013726788),(1508,16980598988),(1509,1148555360107765935),(1510,31435465902749821683605529),(1511,1148555360108110017),(1512,13171506757163304026168),(1513,2393611567964845834538164414775332),(1521,2393611566755329507414853835604004),(1522,4381456082568430915963916080717860),(1523,1148524020469530800),(1524,1126021967399051413),(1525,777463219196379063835288641562),(1526,12953551001),(1527,9371783744745506840637),(1529,65289373785569761890058384),(1532,12752191647),(1533,574473094970082798742581878982),(1535,72846340916446986914766993),(1537,869298094726381744),(1539,12953297044),(1540,586853704731478073889575714952),(1543,12752191637),(1544,120960574849175),(1546,12348334101),(1548,2535603290470288584192343247396889),(1552,126035128930346452313145404),(1553,68916889244808478203642004),(1555,1139548160450666684),(1556,106115422945446),(1558,1144042962843959422),(1561,906210194052786854044901949485),(1562,1139540462795399294),(1563,1144036915731415198),(1564,140200081891487),(1565,1085497816955330684),(1566,106115624018070),(1568,1085497817693896828),(1569,20771662145633012960815346511126167597),(1570,140202968072382),(1571,125357748199465),(1574,881516070650823149021578207252),(1575,9408924974310053511344),(1578,1085498367650930864),(1582,139104127590618),(1583,1032473428561955796012945842181),(1584,139104999809212),(1585,3800484189480675639332),(1586,125358553505876),(1588,107603142224867673034735684),(1591,1148557006153941176),(1597,15385071002865149583433),(1598,9224403481030506987717),(1601,8892402629997261103249),(1602,1085498367919587473),(1604,140203706245335),(1605,99139628415845147576139784),(1606,106114550341785),(1607,8892393620597372362897),(1609,9408924951217289175193),(1611,138554572243009),(1612,16913399873),(1614,90716420538408),(1615,11678236689),(1616,7379557918178389729428),(1618,3387454592721786398483201567039524),(1621,12618104422856315822087),(1622,76776124651994073097543806),(1625,16913301621),(1626,972895729361297556),(1627,72846230213461798211363014),(1628,13134644787066249257001),(1631,118761685713049),(1633,103370942634526338850676806),(1634,9224444023324234522794),(1635,972878685320454294),(1636,15302557813),(1638,113945095817803035383988232),(1639,13134545706773861965860),(1642,1139543212782469160),(1644,9298154421375527026716),(1645,68916889258322026468835528),(1646,139104396091610),(1650,89463204128345290686365721),(1651,14899937495),(1653,1531274456680013844),(1654,107598678076772488548032553),(1655,12618036868861838139465),(1656,841834289289466077568756719645),(1658,115459392512148),(1659,1139548159980765381),(1661,15237474508084322050083),(1662,1139548708125507612),(1664,1139543212782600410),(1666,103368729025234195102474310),(1668,999907979128651800),(1669,118209178165392),(1670,125357748953229),(1671,140204712886460),(1672,534852968530387177594783252633),(1676,1134990127547465752),(1677,881451091183166767883663024196),(1679,76473819441638766588133400),(1680,693273021577830163784214454280),(1681,71637267518373420261245076),(1685,14429962393),(1687,139104396026043),(1690,17114816716),(1693,8892402629995650195614)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478301 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec09f82511145 0xa5c44f882110d6 0x35415784ab0556 0x237406c89751546) (w 0x216416986af0712 0x18c3f485ed072a 0x9ea0acc8d511b6 0x1a7446e42518bda)) (q (w 0x94444f894104f7 0x236c0ac887f053e 0x2a8c13d43c38fd2 0xf0c32d8a0d08a2) (w 0x21fc14f825100c6 0x5663f488db02b2 0x2a8c33d8451113d 0x20fa128c6571a1e))) (q (q (w 0xa7c0a3415982b2 0x1a7c44f8b1910fe 0x1fa406c86590cb6 0xf0e65289b484f7) (w 0x228c1958b19082e 0x190c4e2803b091a 0x234444f81830416 0x12bc255883f18ca)) (q (w 0x21fc34f88dd1546 0x216413d80d5053e 0x18d43f485ed072a 0xee46d806311aa) (w 0x1fa4128829f0dd1 0xee01d88db00c6 0x35643f829f0635 0x1fa401d88dd0d3e)))) (q (q (q (w 0xee0ac880511b6 0x1fa401d889501a9 0x95c41f40d591b6 0xec06a880502b3) (w 0x57c55b874e8077 0x201406ac921044a 0x18c3f4824f02b2 0x3543f441598076)) (q (w 0x35612f803b00c6 0x94646182e10fd5 0x172c1db88cb13dd 0x9ee2ee8c550c0e) (w 0x189e0c684df0a75 0x1c5c4d781ad16ba 0x1f2c3e081830046 0x192441f88a30656))) (q (q (w 0x177431a853d0ad2 0x199e468841b0c86 0x136213dc27b1259 0x22ac1d78a8f02ca) (w 0x322459c86951632 0x1a9413d8667095e 0x201433488d510b2 0x1a94259427b8bba)) (q (w 0x9ec46182c90d2a 0x18c3f483950bba 0x1d3c06a81590076 0xee01d887d0076) (w 0x274a031c09b180d 0x17744a485651696 0x16a44988b1881ab 0xec2768a4101aa))))) (q (q (q (q (w 0x87412c89c682b3 0x32242a9892d190a 0x25242ee81590656 0x1594353887f0e9e) (w 0xe2446e41598076 0x182c08b8a1b01aa 0xec0ac88db0b6a 0x9ee2558aa282b3)) (q (w 0x16d41d7c6a711b5 0x22ac05c82448c17 0x87411288c31576 0x300c3dd88c28173) (w 0x199e12c828f1226 0x1362374c6a502c5 0x1b9c47846fb88ca 0x2aea1c4c03b0712))) (q (q (w 0x6840ac874f843a 0x5661c488dd058a 0x1ba430281690755 0x2f2c33085531632) (w 0x236c02f85e10df2 0xbbc61c803b0dce 0x5645f3829d058a 0x24241c488dd04b2)) (q (w 0x964162815905de 0x1b9c46d838911ba 0x31144a841598076 0x10dc13045538d2a) (w 0x14541bc860084c3 0x56443e88da8dd3 0x1be61c488dd0cae 0x17642c582710d21)))) (q (q (q (w 0x11f458c878989de 0xe2446e867b0d5e 0x56443f803b0df2 0x56443f83af072a) (w 0xe54357848c872b 0xec35388db007e 0x56443f838911ba 0x56443f803b0c16)) (q (w 0xe2624286de82b3 0x23621cac1591229 0x21ea1d7c1590d36 0x56445f460b8b5e) (w 0xa7c30589408df3 0x1be446d86ad10fe 0x236401d83af11ba 0x17a01dc39502b2))) (q (q (w 0x12cc69d439582b6 0x2e6a1d7c5d91672 0x182e2a588250642 0x1be634883b7119d) (w 0x286461683b11011 0x15941f5848908fa 0x19e21f5c0d916f6 0xfac47d47978912)) (q (w 0x2d6a1f5c54d0ab2 0x163a3ddc923135e 0x2541ea87d582fe 0x26bc1eb83d90782) (w 0xfda3f3c63d1246 0xf5c361846b08e6 0x2cf431184e50012 0x18f427d8c4d09fe)))))) (q (q (q (q (q (w 0x26211855705fe 0xfde2d185950fa9 0xc623eac48b105d 0x27c0a283f1087a) (w 0x1fae2428cac8fd3 0x1b7e3f580d90dbd 0x36436f85ab0069 0x13ce2798630806b)) (q (w 0x25418383df0309 0x1c4035835087bf 0x1c62ea85ee80d7 0x219a2eac16305dd) (w 0x1fda36fc297053e 0x330c1a14819931a 0xec43004343863e 0x21ae21f88f290bb))) (q (q (w 0x12fa43dc7d909b1 0xd841d584d90262 0x21fe1d884dc90fb 0x12fc26c4895887a) (w 0x135c1d88446913f 0xecc01948bf89b2 0x11f456843b382c2 0x1ec46748f3891a)) (q (w 0x342484c4390ce6 0x54402f490b8d3e 0xf14201491582c2 0x1a7448249178862) (w 0x114425d491f8d56 0x58c21f80e8925b 0x175442a88aa9263 0xb0c527493f82c6)))) (q (q (q (w 0x25161db84dc9287 0x253e25f84511156 0x39a4a8c3b700fd 0x1884135496182c2) (w 0x3ac22d426584ca 0x15446340eb81da 0x116e357844284d7 0x9ac07080e3005e)) (q (w 0x96c05a8055012e 0x39612d80e484d7 0x96c4c346218162 0x640b080e0918f) (w 0x6340cc81ad00be 0x1f2c38b80b10496 0x96c357883d1552 0x295c0468c630c6e))) (q (q (w 0x5e42ac82530846 0x25c07240e185fe 0x116c4b3c0b112c7 0x213413580e11162) (w 0x17c55e896081c3 0x341222dc24303fa 0x58415080e7063e 0x231a150c05f157a)) (q (w 0x10e465a40e181c2 0x158c372496184b6 0x104431084431162 0x25c105896111d2) (w 0x94c0bc818910ca 0x1abc4c3883d0c6e 0x213412d80e111f6 0x1b96357886a81c3))))) (q (q (q (q (w 0x38446e86a7120e 0x20f6052862081c3 0x41c16985490559 0x1b940e1825b0716) (w 0x15a4195853a8dcb 0x20b24b8ca2b0bba 0x115c61149758f02 0x39407b844106c2)) (q (w 0x41c05889a10792 0x9ac3728293014a 0x2432083c25b0716 0x218c4c483c902f6) (w 0x8ec37281070312 0x2182083c25b014a 0x13b455c89dd0d5a 0x2164485818b1312))) (q (q (w 0x13620bdc10710c6 0x1232149c4ab08fa 0x14341b58803088a 0xf241e78c5d138a) (w 0x13b407286311572 0x27ec15489890162 0x16423143cf8cae 0x4ae09584628dcb)) (q (w 0x104e20985a11831 0x12ea231c8c905dd 0xb144dc86950cc2 0x232c346885492f7) (w 0x21562f088c908c6 0x17524c0c43f1359 0x1a7c43246c58d8a 0x143633b850c9307)))) (q (q (q (w 0x124c2408a1714b1 0x15544294481828a 0x104421187f910b6 0x2646463804e931b) (w 0x21944c886a702f5 0x13e02788510d3e 0x41c43286a110d5 0x1abc24441078cd2)) (q (w 0x10f20bdc3c9028a 0x21641c7817b0d5e 0x13da0bdc851009e 0x2744240438f887a) (w 0x190c42d83c50d43 0x10c4201486b8c82 0x100e350832d0d5e 0x27c50f850907e1))) (q (q (w 0x142631884890f2e 0xfbc5ce8c7d16f9 0x2fc2848449013e 0x41c3fc46a18806) (w 0x26bc63446a18d42 0x9541ee87c10f2e 0xbec08387f90892 0x217c1f886350aae)) (q (w 0x1204486809f07c6 0x18c426f84030d42 0x5ec4c1885310d6 0xf24027885910a2) (w 0x260a027c04f10b2 0xcdc428804f0cae 0x7a40ca404f90a2 0x2e82083c5210a4a))))))) (q (q (q (q (q (q (w 0x197c5e7417b8862 0x12cc4618604832b 0x232426c43378d12 0x244a1f1c78d07bb) (w 0x23244308863053e 0xb0434e869b0d2e 0x100e02782c510ca 0x25dc14f86a310c5)) (q (w 0x1126027885904b2 0x13c240c09f0efd 0x2fe4461468990b2 0x13c12c844910c2) (w 0x119461044498806 0x19240a2864f0f82 0x15341e4884f0b1a 0x66433386050c82))) (q (q (w 0x118c21e83b103fe 0x100c42c804f04b2 0x18cc41882570892 0x2ef402746a18d4a) (w 0x1a8c430485190b2 0xa7c43182790d42 0x2602350c04f10a2 0x21ae352885f8162)) (q (w 0x96435087f9014a 0x214414f886310b2 0x96443546a1809e 0x13c14f886310b2) (w 0x664231486b8466 0x1f1c32486a50c82 0x95c01181ad0d9a 0x9640bc886b0ff2)))) (q (q (q (w 0x18cc0c684490806 0x13c428829f10c6 0x20c435088530ac6 0x112602788590902) (w 0x106c20a885f0ff1 0x1a241198aab10b6 0x13c12c88510892 0x100c0d0840310b2)) (q (w 0x1a5c4314449809e 0x1a2602785870903 0x20c412b854d05b1 0x1a244328ab7026a) (w 0x18dc59586410122 0x216a16cc04f0892 0x95c2a686898e5a 0xb644618831153a))) (q (q (w 0x218c23a86a310c2 0x13c59580910b0e 0x4bc34a42d98892 0x118a350c5dd1186) (w 0x1a8c43086a10d4a 0x91c0cc869710ca 0x161c43180a905b2 0x175216cc249009e)) (q (w 0x219443088519926 0x1fe434b86a30d4a 0x13c2c3886305b2 0x21660a988c285b3) (w 0xba2092c12500bd 0x303c11a486b948e 0x1204432423585b2 0x161c0278235058a))))) (q (q (q (q (w 0x230c1784235809e 0x1a6c34e88611192 0x109c20f898c85b3 0x107e224804f081a) (w 0x1a8c05a88c310c1 0xa7c119886301c6 0x8d402788ab05de 0x8cc0744913883e)) (q (w 0x107c11a89130056 0x8d6027844302c6 0xb0416182d910c9 0x13c17582d9858a) (w 0xa8444b80e8883f 0xefc22180570056 0x58c11a841e8543 0x21641744235809e))) (q (q (w 0x57440b441f85d6 0x31bc43182eb015e 0x219240bc449009e 0x107c43088170d36) (w 0x248c42d87f9009e 0xb6611a804f05b2 0x2cac14f80af10c5 0x248c40bc449009e)) (q (w 0x216c11a87f905b2 0x218c637886485b3 0x107c43086a30d36 0x2aea42cc403009e) (w 0x27a458484a10f1a 0x2c7c59183b10152 0x1a8c432858d10c2 0x11d432786970cde)))) (q (q (q (w 0x1dac431884f0fae 0x2cac40b829f051e 0x112442d8637009e 0xb6442c82790eea) (w 0x100c55582350ff2 0xb6655e88c0846b 0x13c162869d10c9 0x45c486476b846a)) (q (w 0x2bfc35288628faf 0x8d402788178102 0x2bea11ac76b0492 0x13a3b5c56304ae) (w 0xa7c637484f8f5a 0x219440b8b1e90b3 0x214240bc04f0d3a 0x95c3444851858a))) (q (q (w 0x2444188aab0ac6 0x218c23a823510a6 0x21ac5958449053e 0x13c1628b1f0342) (w 0x8d442787f8846b 0x107c34d8860846b 0x8d44328817009e 0x13c14f84808893)) (q (w 0x100c224823510ca 0x100e08b867c846b 0x13e02782590469 0x8d61d884430065) (w 0x11263118d1b0d75 0x12061de84a10f3d 0x26ea344c4a10515 0xca3fcc53f17a2)))))) (q (q (q (q (q (w 0x2941f948179222 0x1d7e21e875e9063 0x213e1e2843107d9 0xa7c24486590cf9) (w 0x110c0b180e890a7 0x19cc02888ca90b7 0x163a430c437095e 0x128426c446788ce)) (q (w 0x219632c8c2690c7 0x225e38b89af1249 0x196432d830f07e1 0x320c1dc48c18c5a) (w 0xe560a683948773 0x168c0e689370205 0x333c388818702fe 0x1dc43b687011252))) (q (q (w 0x40e17f842307b2 0x1c461e0846b07ad 0x1f9a3b8c5dd14f5 0x18d42ab82ff0d82) (w 0x1b062d185951246 0x41c01286db0e15 0x79e0f581e68db7 0xc8429081e90e0d)) (q (w 0x155c18141eb8c82 0x10c44ad43038c6a 0x1f9e14b88ba8e0f 0x1fe2489cbc90f2d) (w 0x105c320863505ba 0x14c090879e85bb 0x7ac38582f7023e 0x7a400b8417020e)))) (q (q (q (w 0x60c19086410a42 0x101c2ab84e102fe 0x174c3868106823f 0x26bc2b886ad0d3e) (w 0x7a408f8a030e92 0x19042ab84070a42 0x60c190841709c2 0x1b74012411f82fe)) (q (w 0x1ab42d18255074a 0x13ec19c8a03104a 0x1e4c4d787210f7e 0x18d42ab87950f36) (w 0xc8420b86af09c2 0x209412a86da83d7 0x1ddc3b987050f7e 0x60c0bf81eb023e))) (q (q (w 0x138432086350aae 0x30ca08fc321082e 0x1a7c16d81d10e6e 0x1ab40b986d50326) (w 0x1b6c01284070a42 0x9543c9871b0e42 0x1e1c3c8878f04a6 0x47c16e85010ff2)) (q (w 0x138432086350aae 0x174a012c321082e 0x1eac0e781d30ae6 0x1c240f4869f05b6) (w 0x41c20385210d5a 0x7400287930e36 0x2b5c3fc87870f22 0x40c3830305ba))))) (q (q (q (q (w 0x190431a8557004a 0x6190841709c2 0x1f42002c2a3009d 0x297200ec3b10ad2) (w 0x233c123402580a2 0x1be42d683ae80a3 0x88402741078bb2 0x5ce0978b1e823f)) (q (w 0x11220c9c44907ad 0x1d2449189af18be 0x109417f8b55067e 0x64a0e7c0230ab6) (w 0xbfc49189af18be 0x13520c9c55b084a 0x12bc4ad81eb8682 0xa92151c4891742))) (q (q (w 0x6ea16dc3b11166 0x245401941bb83c2 0xb76273859083c3 0xbde58e8491103d) (w 0xbde17b848d19b1 0xc0e42486a31095 0xd06403800d11a1 0x921d7c00d1015)) (q (w 0x230a012c6610956 0x1f6430484d9095a 0x11261d8886e880f 0x139e0488ae71055) (w 0xdaa27dc47f05ed 0xf1436c455b890e 0x124c4e245718872 0x164625789088ae7)))) (q (q (q (w 0xd120f0c3b103c1 0x16e402743458c82 0x1b56154804e8b73 0x13a2d8c5b1009d) (w 0x1aac25744a5894a 0x1b7635687fc8db7 0x1a4c32b86a31021 0x1b7237cc63f1026)) (q (w 0x18fc40986f9058a 0x6260c4804e8df3 0x18fc40986db0df1 0x12ba36dc643100e) (w 0x204c32188070d4a 0x1a9c3fe46f98c7e 0x1be4384caed0e0b 0x190436d880f0bba))) (q (q (w 0x2a8a37cc63f1026 0x273c382470b895e 0x1cde53c804e8e1b 0x201c385c6af0e15) (w 0x204c32b86410c86 0x195c4dc87fd0c7e 0x203c2ee86f91022 0x18fc32088130db6)) (q (w 0x1be632b870a8db7 0xdac0c184590d91 0x16f42d585bb009e 0x143422e470b8b1a) (w 0x19ec4e285c70956 0x1f044d7870b0d5e 0x155c3fb82990c92 0x1e0c4ee880b0c6a)))))))) (q (q (q (q (q (q (q (w 0x26e455187fd0df2 0x177419886db0cae 0x1174386881088bb 0x1ba62db86e88df3) (w 0x964231470b8aca 0x230c3cac1990e1b 0x1c1425784b312e2 0x18ac384868b0d4a)) (q (w 0x177422e88110df2 0x182c127846288bb 0x315237cc5cd0bc2 0x13d427086f90ada) (w 0xa2a384c2c50662 0x1be42318623049e 0x16dc19b86051796 0x230c1d587091016))) (q (q (w 0x12ac259880706d6 0x117436d84a1095e 0x23b2145c195058a 0x111c20580bd04b2) (w 0xeac1f18033090e 0x18b433088c906d6 0x65414586930f1a 0x1a9c35287fd058a)) (q (w 0xcc422e832d0c66 0xa2e2dd8940817b 0xa2c1b58a9b06b1 0xdaa145c2c5032a) (w 0x11f4246867b0f12 0x1a0c01f85b5116e 0xf3440343598cae 0x11f4246800106d6)))) (q (q (q (w 0xf8e2e389c5009e 0xdac00084ab1a11 0x16f42d585bb009e 0xcc422e832d07c6) (w 0x1ff435783591016 0xf8e05e88110516 0x16ac2dd81110a11 0xf8c17f88050f2e)) (q (w 0x1ff435783591016 0x2f440886570516 0x10dc40b40bd88ba 0x2dea088c4af0ce6) (w 0x192429f880b034a 0x28dc3048111153e 0xec44f486370cae 0x2aa43fb41119026))) (q (q (w 0x692145c6370846 0x192454f88c5079a 0x1ffc1d881110a7a 0x201431b88130516) (w 0x130c0c185788223 0x4440838b39009e 0x1fdc32b86830482 0x16ac1d886050406)) (q (w 0x201431b81a50bb2 0x26e43fe41078912 0xcbc40584e1020e 0x195c2b4856b1402) (w 0x6941e685d90a7a 0x41c05e87fe820f 0xdac2dd89c4820f 0x41c29681070956))))) (q (q (q (q (w 0x16ac4e241118cae 0x41e08381110483 0xdac2558657057d 0x3022088c5bb0b56) (w 0x10f421b8073065e 0x2f434987ff119e 0x195c5518b17020e 0x12ac08884d50526)) (q (w 0x27142dd85ab06d6 0x28dc2628b38817b 0x2f608380bd034a 0x6944ef85ab1239) (w 0x204c34f87fd091a 0xa7c68f4107817a 0x15a43ec4111941a 0x41c088428b8762))) (q (q (w 0x2f4409869f0ffa 0x100c43281a4817b 0x44603d81d4820f 0x54c0b2821912e5) (w 0x161c12c818b0246 0x41e14f81070247 0x1b7210cc69f0ffa 0x19f40d2857b1372)) (q (w 0x204c05e880f0cf6 0x1b72149c21901b2 0x2f44078293053e 0xa4e255836a817b) (w 0x31ba15fc6af0179 0x277c33d435984b2 0xa4411085bd1002 0x1ff411882590cce)))) (q (q (q (w 0x88615f87fd053e 0x88440786ab0179 0xae432e82748443 0xf8e12c8abe84eb) (w 0xcda22ec69f0ff9 0x23245e5878d099a 0x12241e282da8a5b 0xf6c0488af885b7)) (q (w 0x28d401d4673801a 0x1b7602987248db7 0x21dc44c86e71135 0x53c3a98a108df3) (w 0x97c17582e9191a 0x313a0a7c657053e 0x9c40f78695098a 0x162c69788b7037a))) (q (q (w 0x9c627780d90bb2 0x12fa384c5b50f2d 0x225426a8b9d02a2 0xec42218489014a) (w 0x1e2648a837e8e4b 0x1e6e1d8856b0c11 0x97c3cfcb5f009d 0x11f451c47ab82c6)) (q (w 0x171e15485c70cfa 0x1f46073808101d1 0x6923ecca971205 0x1b7c13f865d09f2) (w 0x1a5c44488671116 0x213a27cc69b0d3e 0x10fc37a4801814a 0x8042f4480782c6)))))) (q (q (q (q (q (w 0x1a0432c88f2902f 0x2d9443048258cf6 0x218625784370652 0x23640068bb11111) (w 0x6a45a0821690df 0x1c8c0c7852300ca 0x19042a684290b1e 0x244137882a80cb)) (q (w 0x167c0328469160a 0x317c43785750b26 0x13c4cb88f709c2 0x109c31b88990fde) (w 0x1e4c006888904b2 0x248c3e587170f7e 0x153451a87c1135e 0x212412b88d90c82))) (q (q (w 0x20458f87d880cb 0x222412c86690472 0x79c0614217801a 0x1e4c5a082050322) (w 0x169402686230022 0x221c5a983db0b2e 0xa3c415887108ea 0x23d410b8279053a)) (q (w 0x1c5c491806509ce 0x1f2c3e086d10e02 0x15343208a350f7e 0x109c31b88990fde) (w 0x222412c884904ae 0x2a5a008c8d9001a 0x34444829d0296 0x274c295869480cb)))) (q (q (q (w 0xbec16284af1646 0x1a9454b858d0b3a 0x2bc44383d911ca 0x18dc032882b08ea) (w 0x248c0068889084e 0x34d2061c7c100cb 0x2ac42c68693126a 0xfe43968c190942)) (q (w 0x21844728643077e 0x18c41584750282 0x32c0648023115a 0xa0c03287750de6) (w 0x2a43ad88710c9e 0x30c0b682c5163e 0x9644248257084e 0x2412032c00d1112))) (q (q (w 0x1a9434b815d0b32 0x194048882b053a 0x13a032c00d1112 0x2224008806504de) (w 0x2182061c8d9001a 0x23944568a950d4a 0x20ac23a80af0326 0x1fbc3e089230186)) (q (w 0x265c47b86371132 0x9640088065009e 0x212446c800d1112 0x2c7c4358b228187) (w 0xa6c061816d058a 0x9640088065009e 0x236400688891092 0x14a4297806a8023))))) (q (q (q (q (w 0x104568865b16a2 0x22b417c821f03b6 0xc1422788ab0382 0x248c4d782fb05fe) (w 0x20ac1258249142e 0x1efc3e08b3514ae 0x21c404d8081010a 0xf8c13a8a3511ee)) (q (w 0x109c31b87ef0292 0x161c0bc884904ae 0x241431f8aff011a 0x222412c829f18de) (w 0x2143eb4041801a 0x161c57f80410316 0x2c52020c00d1112 0x10446c401f803e))) (q (q (w 0x240a020c0111206 0x3444480110462 0x2d42008c8d90082 0x262440740418a16) (w 0x128455340658022 0x8440c188e500d7 0x6c55888df0d1e 0x11f42d7857b0dc2)) (q (w 0x18dc412867d11e6 0x83444482531216 0x60c035401b9092 0x15ec3708ab10d1e) (w 0x242c31b836914c2 0x1ae108884904a6 0x2162768b511619 0x60c1be8863154d)))) (q (q (q (w 0x21447b8ab10b92 0x1ac12d8a0f02c2 0x18dc33b859111ca 0x84442482531216) (w 0x222400d82a9009e 0x1434479406b841a 0x6c154806b138a 0x6c34f89048037)) (q (w 0x203c46c820d1112 0x203a00dc0650022 0x2222032c01100ba 0x6c032829f0d5e) (w 0x32643d6888880cb 0x1944078903152e 0xa3c43540118022 0x19615c8c2913ae))) (q (q (w 0x13a035c29b009d 0x75c0274085854e 0x5260ec804e8187 0x13a0a5c5bd009d) (w 0x16b4027415d8b7e 0x75e0e182ac8383 0x6f20ecc5c5009d 0x70c11441bd8386)) (q (w 0x79e0e1822683b7 0x62a022c1c30089 0x70c2e5418b8386 0x85e2d9804e8423) (w 0x13a024c1c30091 0x86c027403d807a 0x8560e182148437 0x13a10fc997009d))))))) (q (q (q (q (q (q (w 0x30ec0274227951a 0x8c635e804e8453 0x13a11ccba7009d 0x70c089426f86ca) (w 0x9d60e183488227 0x13a103c1c3040d 0x235c027429b928e 0x70e0e18290854f)) (q (w 0x13a148cbbf009d 0x171c02742a99a76 0x13e1cf804e855b 0xfa21a4c18b130d) (w 0x19ea1b2c383070e 0x29340d28659042e 0xa9a1bec6d5042f 0x1ac47782a78cb2))) (q (q (w 0xebe1d78884873f 0xf8e18380931495 0x1aea1d7c3af11a9 0x11a62ac82ff0846) (w 0x2712273c47d13e5 0x14a62e0850d891a 0xb144bd81730d29 0x1e5c47f8cdc82e7)) (q (w 0x16462558aea8a5f 0x228a06bc0d709b9 0x2e5a2c9c7ff001a 0x3446d454f8a9e) (w 0x15cc1b545999022 0xc6a2b9c683186a 0x253c49f459d851e 0x58c2b088c30baa)))) (q (q (q (w 0x3d607a810c8b5b 0x2472086c18b0efd 0x210c30445b38cb2 0xaec0b288bc8b7b) (w 0x1fb45c384dc8577 0xfa418c83610756 0xcbc2db89348b7f 0x1d7c3ae8a25185a)) (q (w 0xec42b58313196e 0x19b407f45c5887a 0x6440cf84b70aea 0x15ac18f88fb0a4a) (w 0x741aa834f0a9a 0x188c17d84370762 0x23a445880190c32 0x33c06483db07b2))) (q (q (w 0x11d43ed8a3d161e 0x109c31b82570122 0x1c0436887bf0f26 0x1f044d789230f96) (w 0x17b4363890702da 0x1f0c417401d909a 0x34446801d096f 0x1a9c446401d91ba)) (q (w 0xd448382fd0aeb 0xa442ba45c7803a 0x1b5445d45c9803a 0x172448385cb81b2) (w 0x6dc21445c9803a 0xacc15883970072 0xb7c53e81d303a2 0xe610587350e36))))) (q (q (q (q (w 0xf1c01c87910d91 0x22340c18c2d0896 0x16342dd85ab04f2 0x22ec43a8a0d11f6) (w 0xfac24487090f2e 0x22743f980d90fce 0x20bc00e884d04ae 0xbe201cc5c90b8e)) (q (w 0x5ec474841b16da 0x60c56684ff05f6 0xfae12b87f30ab2 0x2341f885130efd) (w 0x1e146168919078e 0x17142db85a91162 0x11dc23683eb11f6 0x2fc2c6866f08ca))) (q (q (w 0x20bc1468633003a 0x1f4c4d786d10b8e 0x1f2c353888d0f82 0xe448385c902da) (w 0x14442de466d909a 0x51467283f10406 0x9643bf81790792 0x1714458884d04ae)) (q (w 0x2da41028b308cef 0x1342c7801f19ca 0x158c12b889d0fe6 0x72c0e68ce4809b) (w 0x169402680ed0202 0x11943ab866f0ade 0x2db4066808d0cee 0x22c43c280231232)))) (q (q (q (w 0x7412b80bf0b8a 0x171c417828d0c66 0x1c0436887bf0e4e 0x22343e087d30e2e) (w 0x17240b687cb0d4e 0x241c327866d109a 0x11b41f5404d8072 0x1684337846508ee)) (q (w 0x74327804d11f6 0x171c417828d0c66 0x26bc3e586d10b92 0x241c0b687c10fa6) (w 0x21d200ec84d0072 0x1a9c446801d0cce 0x223200ec039120e 0x1b1c46e86af0736))) (q (q (w 0x742f686a5120e 0x1a94483401d909a 0x13604f82308073 0x2234076c4891419) (w 0x20bc0a0813f01b2 0x213201ac01d006a 0x17b401a88dd0d8e 0x4fc3ea88dc806b)) (q (w 0xbec2e141cd801a 0x95c28c8a2502f2 0x158c01184ef0b52 0xe6e03f88aa8463) (w 0x9641f782ef099e 0x12401883c9013e 0x122c05f81890a22 0xf9c3bf43eb890e)))))) (q (q (q (q (q (w 0x4d41f583e78a36 0x1e1411884ef0b52 0x1d5c2e288b1017e 0x1c5c3e4872108f6) (w 0xd4483816d0f96 0x740e6888d109a 0x6c40bc83e68463 0x8c2b182310406)) (q (w 0x1d5c45885a909de 0x1f2c38b82570b8a 0x734446884d02da 0x8c601a8907003a) (w 0xf9e42682591595 0x1f2c12b80230ac6 0xd4483884d02da 0x80c11888dd084e))) (q (q (w 0xfae00e81cd111a 0x2bc47484370961 0x22c41d887c3105e 0x1f0449188c307d6) (w 0x734446884d02da 0x237401a8907003a 0x24444343eb8462 0x1e6c417858d0b72)) (q (w 0x1f0431988b10f86 0x734446884d02da 0x109c01a8907003a 0xfae1f5823111ba) (w 0x8c065820508c1 0x78c36e45198da2 0x186431185190536 0x2bc04883e707b6)))) (q (q (q (w 0x1fcc2f68137027a 0x1f2c12b888d003a 0x248c31987bf0f26 0xd4483816d0f82) (w 0x21342b18023084e 0x23741f584b70537 0x11940e6888d0462 0x1f0c44641cd803a)) (q (w 0x111a1f5c00d0463 0x12de26e84d90952 0x21321f5c3eb105d 0x2bc49187c1008e) (w 0x241c00e81351692 0xa6c1f581cd006a 0x241c00683eb08ea 0x27407a429b806a))) (q (q (w 0x137417d8c8a813b 0xf207ac43102f6 0x17c04e81af0416 0xf2467a8315031a) (w 0x14cc51485370bbe 0x23a4190856509da 0x17144588563109e 0xbec19d80a7063e)) (q (w 0x19c42e288b10ac6 0x1f2c3e487170e42 0x20bc426816d0046 0x7409a8255027e) (w 0x22c40e68035120e 0xa6c46e85c50f0a 0x18c446409d817e 0x2cc21f5c09d00c7))))) (q (q (q (q (w 0x3ec23b8265036e 0x12fc22586530cde 0x22ac32783b709b2 0x199c17788750586) (w 0xeb439582b704b2 0x1fcc101820500a6 0x22343198135113a 0x1e7c1f380fb851a)) (q (w 0x1f4c3df872704b2 0x20bc09e81370f82 0x1f2439080f507d6 0x73404e888d0ac6) (w 0x5b43e5801d026a 0x22c40118035120e 0x23742e2878504ae 0x27642680bf0536))) (q (q (w 0xd448386a70461 0x2bc0c98b48839b 0x4d444e87f308ea 0x1f0449188fb0c66) (w 0x241c04e884d02da 0x1f12118c01d006a 0x4d412c879f01f6 0x1e1401180f5111a)) (q (w 0x8c446e88951162 0x7344178137027a 0x156412b8135017e 0x1c5c3df872711f6) (w 0x1c843e087d30f96 0x2134353816d0f92 0x7401a8907013a 0x60c2d087bc81eb)))) (q (q (q (w 0x964333879f17de 0xa343de40fb8ab2 0x3ea0e6c1830b42 0x4d407a84650f86) (w 0x22340b687c111f6 0x241c04e884d0d4e 0xe200ec01d006a 0x69200ec01d006a)) (q (w 0x196406c84a50d3a 0xd60a586d50cf6 0x28ba07ac2011229 0x26bc060800506b2) (w 0x109c12b86490f82 0x209c29f86410c6e 0x1a6c42c882e800b 0x205400287f504ba))) (q (q (w 0x169c1ae87a4800b 0x292c1b984e909d6 0x8ac0c7817d0782 0x1f1c31486ef15ea) (w 0x61449187bf0f26 0x30627087c1135e 0xd40a5c18b0b0d 0x16002882b02db)) (q (w 0x318441588e3103d 0x2be4373840310ca 0x140c2c11705a6 0x1a8c200882a800b) (w 0x2052118c005105a 0x12ac40f426584ae 0x14b43c685b70537 0x154a15bc2ef08c6))))))))) (q (q (q (q (q (q (q (q (w 0x209c15b88c30966 0x63440a854d1972 0x9640ca82c51646 0x1f2c38b8005105a) (w 0x9941a387c1135e 0x1a8c41582310fea 0x107a118c005105a 0x8c459582c504b2)) (q (w 0x1441686a31056 0x14416882f0d4a 0x99625888c28463 0x1441686970461) (w 0x8c61298814800b 0x206c00689890fe9 0x1541504005800a 0x1dcc150805e86b3))) (q (q (w 0xd763e089230f7e 0x1a4c12284a10285 0xa841ae88cf0e82 0x248c3df87730c6e) (w 0x50e20887b50f82 0x1f32150c20906bd 0x1743fa435f84b6 0x11444f6405d801a)) (q (w 0xbda1b9c3d10936 0x19a41b9847d13d6 0x195c33e8c61000a 0x45c4c28af686e7) (w 0xdcc51743ad89da 0x5b21b9c05d1036 0xdcc4158005075a 0x261a02ec05d1036)))) (q (q (q (w 0xf3a0b6c25b02f2 0x2a8c4154373812e 0x208c58486ad0942 0x6345b58a150152) (w 0xdcc41385590352 0x19a44ba820b02da 0x1434f882f1216 0x1f2c38b87bf0ee6)) (q (w 0x343fa825b068e 0x8c440a805d15f2 0x163a02ec05d15f2 0x34ac195416d8b46) (w 0x174353882c8463 0x5741d582a887cf 0x1a54330881f0966 0xfae2ee85f113de))) (q (q (w 0x31521f3c3e71035 0x207c461881d0ad2 0x198425986170b9e 0x1a545ae81830b42) (w 0xb141f585f113de 0x1a9434b882f0bba 0x17441680050ab2 0xd1c3e089af1056)) (q (w 0x198440f43eb87ce 0x1c2c16285f113de 0x20b434b882f0bba 0x209c00284ed00ba) (w 0xf9e41583e707d6 0x2adc1f5c697105d 0x1fd4490822502be 0x93c12982571036))))) (q (q (q (q (w 0x174416800507ce 0x20b435188151056 0xa6c551400580ba 0x1e5c41785bb0b56) (w 0x20b4357869f01b2 0x20ac00288210d4e 0x2dea02ec81b0d5a 0x1a7c416882b0982)) (q (w 0x1435386af0d5a 0x27c410429b9036 0x16ac19943e7800a 0xa8c1964333938a) (w 0x1a3a200c9170862 0x207412a860b0b9a 0x1e2c21f843d0fea 0x100419988230956))) (q (q (w 0x20ac2608657138a 0x208435386ad105a 0x1384320881b000a 0xa6c413863500ba) (w 0x20ba02ec81b0d5e 0x17640d805d0d3e 0x201a12acb2b12ed 0x208412b87f50162)) (q (w 0xa6e40a805d000a 0x1fd40528aff1439 0x174002882104ae 0x2de214dc29b102a) (w 0xcce18980a50792 0x2bda201c043103d 0x107a1f3c05d07ce 0x61402e42bb8576)))) (q (q (q (w 0x20bc0ca805c830b 0x20b4351882b0d2e 0x98419644c1830a 0x96415b4261922e) (w 0x20bc35282c50982 0x20b4351882b0d2e 0x100a15bc05d030a 0x12cc0df8979188a)) (q (w 0x894461821d05ca 0x13041f382c5056e 0x1a5c351882f1056 0x20840c2882d0d4a) (w 0x17720c2c05d000a 0x27b434a882d1972 0x47c46188150966 0xa6c1a387c1135e))) (q (q (w 0x1741628185104e 0xb143c6870c837f 0x1c3215bc1bf00ba 0x6fe02e81bf058a) (w 0x574676819912e1 0x2f2c31583370b1a 0xd1c3e089af037e 0x61441386350536)) (q (w 0x12ac40f83ab095e 0x205402e8195056e 0x6fc32b8a1c837f 0x19045928522837f) (w 0x17c434884e10b9a 0xa6c1a387bf0f26 0x209c40a855900ba 0x17416281bf030a)))))) (q (q (q (q (q (w 0xade5958bbc837f 0x1d920dfc1bf07d5 0x208432c8cfd0906 0x120a172c82d000a) (w 0xb9433d867d0b56 0x2be441680051042 0x17416981bf105a 0x1740c58758837f)) (q (w 0x1a6441642e5830a 0x20ac02e82e5053e 0x208402e82b7037e 0x7dc12a42b7800a) (w 0x208412c8b23031a 0x1f2c38b805d000a 0x614413829b068e 0xadc41781bf1056))) (q (q (w 0x45c6304005902a 0x2bd4139819680bb 0x26bc0fb8b41168a 0x60c3e587c10e2e) (w 0x25b444641858b36 0x246c431419781c2 0x18142b2851f19de 0x8941db82490b7a)) (q (w 0x38c22188b1005e 0x25841af80b111d2 0x1f0c12c83d1012e 0x23ec00e881302c6) (w 0x11d433780fb0b1a 0x204c002864f02c6 0x743e1887517de 0x1f4c54b86a50cce)))) (q (q (q (w 0x11c3df87c10ee6 0x1207dc9070c76 0x7453141bf980e 0x23720fbc0e11026) (w 0x95642680fb0522 0x2bfc33a891f073d 0x9540278813003a 0x7dc0314255911a)) (q (w 0x21340a580fa80c7 0x9ce0fb8255111a 0x23740fb87e51119 0x7448f429b84e6) (w 0xa7c469829b1026 0x9cc46e81f7111a 0x10f4145887e8537 0x1a9465c8465056f))) (q (q (w 0x1f044d787bd152e 0x241c2d08047051a 0x1413988dd0536 0x223412a818300c6) (w 0x213447d855903ee 0x15c421f85ac808f 0x7440986a504be 0x18e4838a97008e)) (q (w 0x213403180fb11b9 0x22ea031c9070aea 0x7448f825581b2 0x18c0fb888d053e) (w 0x9cc0cb881284e7 0xf620cbc06311ba 0x13fc3c7876f1722 0x19f433d84650b1a))))) (q (q (q (q (w 0x7dc446829f0ab2 0x11c458842305fe 0x60c031819701a2 0x11f2139c84d11f6) (w 0x1fac6168005159e 0x95c153867d18c2 0x344139804f1026 0x7dc446829f032e)) (q (w 0x23ec02388b100c6 0x247c23e4047909a 0x283402e8865185a 0x740238117053e) (w 0x204c00e89050dc6 0x223202ec20d008f 0x11e023805d01c2 0x29442f40398072))) (q (q (w 0x97c07d88dd00bb 0xe601c8047109a 0xe4409801d152d 0x241c2ba8047120e) (w 0x122c002401d808e 0x11e05180048073 0x18e26e8c370065 0x1edc06e837901ad)) (q (w 0x28e24487971226 0x1642068c1570009 0x70c01a40d78b76 0x38634f883501bb) (w 0x252c07dc6af1069 0x38641c80e1003a 0x2a8c40485bb0525 0x38400e83b10ee2)))) (q (q (q (w 0x38641a88390d3e 0x2ddc304806f0089 0xc3c2dd84930752 0x242c32d815915d6) (w 0x20e401a80e10cb2 0x23044be4045906a 0x340ac80a7092e 0x1141558367057e)) (q (w 0x72022c8351072 0x20d434f80e184f6 0x1120abc47d164e 0x155c29f853d05a6) (w 0x1164e585511092 0xa62031c5dd00c5 0x1d520acc2d312ce 0x1abc21c41978822))) (q (q (w 0x21144a488488387 0x20e42ab88470aba 0x15240eb8c9c83ef 0x25c1e7823b13f6) (w 0xfdc11c420d89ea 0x11cc23a85171096 0x241eb8711012a 0x1f7c41b82ff081e)) (q (w 0x8344224273877e 0x1f0449189af04e6 0x11f459c8aea841b 0x745bd85290986) (w 0x130c66a89c484f7 0xbfc0008aa302ae 0x195c11c827b108a 0x2124221884b1072))))))) (q (q (q (q (q (q (w 0x7435686af0d4e 0x56416982990d3e 0x1abc21f40019082 0xb4c14c815902af) (w 0x72000c001107e 0x70c000427b93c6 0x60ac82d30532 0x56600283671395)) (q (w 0x1922149c6970039 0x20e419581f7041a 0xfd432186af0886 0x18dc206800105a6) (w 0x3e400e8157107e 0x55c0e1884082af 0x220abc69f02b2 0x1a9442540098d82))) (q (q (w 0x212c14f80fa82b3 0x1a8c42441c38d4a 0xbbc2fd8250841b 0xc0a128c3b71196) (w 0x175214dc29f10a2 0xa6c14942a79186 0x1fdc41a829f1096 0xcac0fb429b9032)) (q (w 0x212c352829a83ef 0x83214dc835053e 0x7fc4e38463044a 0x9641628b230d2a) (w 0x1a941498841095e 0xb9655d8b22857f 0x3563cd80d5043a 0x252451a83211699)))) (q (q (q (w 0x35441c832b03ee 0x1a943b987c1013a 0x248c2c688450d2e 0x306420983030ece) (w 0xafc1fa86430fb6 0x193c14d84270122 0xa3c42580051066 0x20d414f806b053a)) (q (w 0x356353809d84f2 0x14a423e827115d5 0x1a7c00e85b5007e 0x9cc3fb403f813a) (w 0x26bc4918839001a 0x740fb86490f82 0x190c00083f50d3e 0x2112138c6370822))) (q (q (w 0x343fb827106e6 0x1404e869f003a 0x9c606a884b0556 0x24540b0874100a1) (w 0x1924321825b0286 0x212401f8845008a 0x431b82710d5a 0x1044321800d0fee)) (q (w 0x27434f801d1216 0xd3201fc0d51096 0x1abc01f405199ee 0x55c65f403f813a) (w 0x50e42080d584b6 0x210400680d50fed 0x212a01fc09d007e 0x1a7c00e409d84c6))))) (q (q (q (q (w 0x1fdc21788390546 0x1a9c4258489086a 0x35601f883f081a 0xc3c3cb85ab0445) (w 0x136c0528b9d07e6 0x105c20d88390fee 0x20fc24480d51082 0x1a9c425840d007e)) (q (w 0x10b40a187f681ab 0x35a06ac0d5082a 0x3643cb8aa30b56 0x1a3a06bc69f003a) (w 0x173406c85090902 0x1384305869f003a 0x19243df877301ae 0x229c42280450c6a))) (q (q (w 0x272c24480d50002 0x2104321843d1072 0x1abc01f883f0862 0x136c29740458446) (w 0x21041de868881ab 0x100428487970f16 0x20e434f801d01b2 0x211431a800101aa)) (q (w 0x1141118489114e 0xfc41f86af1396 0x1abc4e5822301ae 0x118a022c03f107e) (w 0x2c7c06ac1990d42 0x1a5c00e82c51646 0x70c12c829f1096 0x2ada06bc045106a)))) (q (q (q (w 0xb9410e878d0996 0x212c06b829304b2 0x11441a81c3053e 0xa7c42586a31092) (w 0x292206bc045106a 0x2a406a81438642 0xb145918b1f031a 0xfd420b81f704b2)) (q (w 0x212c34b801d0d4a 0xcc40228835053e 0x1fb450940d58f7e 0x12bc1e682611546) (w 0xbbc1b2852c82af 0x18b432f868b15d6 0x230c42a89b90956 0x35c01f883f0966))) (q (q (w 0x212c34b801d0d4a 0x93c0228835053e 0x232412880328387 0x35c12781c30f1a) (w 0x212c34b801d0d4a 0x70e0228835053e 0x105c0e180d50c91 0x190c319833103ee)) (q (w 0x1a5c00e81571082 0x35c14f884b0d4a 0xfc41f8045106a 0x121c1e483e881ab) (w 0x654012830f15d6 0x1a9400e80d51072 0x212c01f883f0d2e 0x35c0228835053e)))))) (q (q (q (q (q (w 0xa7c425820d004b 0x1201fc045106a 0x29c00240459636 0x82c10a8888814f) (w 0x35e07c84fa81ab 0x27120abc3411101 0x6f20cac5ab098a 0x181430f82a913fe)) (q (w 0x12cc2ec85ab032a 0x15b45d5834e8387 0x24bc2c5832f09de 0x1d412084c30386) (w 0x28dc302861f00be 0x17641e684b3032a 0x65632b85ab0f2e 0x1a3a0e1c59310f1))) (q (q (w 0x65632b85d9032a 0x195c58b852909cd 0x12344f941f7832a 0xf1c284420d88fa) (w 0x16ec1b586570076 0x85632b8aa3032a 0x65410a85730075 0x5840d284d8842b)) (q (w 0x65410a800d017a 0x23343754215919e 0x83415689c50b1a 0x195c55181f7032a) (w 0x85410684d902c2 0x195c3498195119e 0x18f417f8ad483ef 0x75210ac4e10a82)))) (q (q (q (w 0x75632b81f7076e 0x34040ea84c31389 0x7560ca81d50956 0x7de320863517a5) (w 0xdac255847d0221 0x4460ea81950cae 0x14fc0fb41d58b76 0x42e08588348447)) (q (w 0x4460ea850d0221 0x65447541d59282 0x44450681d50b76 0x51c1b541118cae) (w 0x3aa0a3cd01053e 0x3ae1338beb0366 0x13f20cac091089d 0x20220eac4e30b2a))) (q (q (w 0x2d0a120c3b10ad2 0x7e2128c8c909a2 0x24453741f98bb6 0x9c60c18c6284c3) (w 0x150c1f180c102d9 0x28d43e089af1246 0x51c2d585b282db 0x14fc2a68844828f)) (q (w 0xa4e34f888484e7 0x23414dc9611101 0x2be44db8103077e 0x44c23282790dbe) (w 0x15bc01a86790cf6 0x1f8443b82930cb2 0x44400e869f0846 0xa6413841038b56))))) (q (q (q (q (w 0x21e441a80350206 0x44400e82930d3e 0xd8c2d589130076 0xeac2b689b28207) (w 0x51c081836b0b76 0x136c3cb41038222 0x61e0c383f68547 0xd4156c25b0691)) (q (w 0x248c0ca42bf817a 0x28d40b687bf0f82 0x109c01281130532 0x2be432882bf017e) (w 0x15bc32c867b0dbe 0xd431f86690bda 0x21dc149853f0c6a 0x7401d869f0fc2))) (q (q (w 0x6540b640258222 0x1efc3e085951246 0x109c12b8a3503ee 0x12fa0b6c53f0c6a) (w 0x13540a881610106 0x5b405e844306fe 0x2be4325803f0226 0x69434086790dbe)) (q (w 0x1f84589802506d6 0xa4c01d869f10ee 0x51c31f86690bda 0x40c1d88111003a) (w 0xb6c07e4025806a 0x225421e82a509aa 0x40c1d880250912 0xa645e640258222)))) (q (q (q (w 0x124400284650432 0x19ca07ec54d1312 0x1f044918631077a 0x86414c8427146a) (w 0x153407e88811076 0xec01f86370d3e 0x13bc24484650c7e 0x44400e88a7034a)) (q (w 0x16d408b867b028e 0x9045d44025804a 0x15942468489034a 0x9445385b509da) (w 0x248c4d7800881fb 0x1f4414c40098846 0xcfc3248019049e 0x133c00487490f82))) (q (q (w 0x7bc30283a109a2 0x18fc01a8297037a 0x21dc2eb8a890c6a 0x108c17f85570fc2) (w 0x74012824110f2 0x124400284650222 0xa4c0a386590cf6 0x51c07e803b0d3e)) (q (w 0x196433c8111003a 0xeac434837e8207 0x15403c889e82a3 0x177c0a8843703ce) (w 0x4442b486010c12 0x51c01a83ab004a 0x44c14c8a5682a3 0x21e42ab82ff02db)))))))) (q (q (q (q (q (w 0x2fc213809102a2 0x140a3803501fa 0x79a0a8c6810556 0x8c20f7c9150702) (w 0x7c4300853b0ad2 0x940f785df03e6 0x19e431580350756 0xec34f8151017a)) (q (w 0xa4c081836b034a 0x44400e814701fa 0x17c0978b6a83df 0x177c48a84d90702) (w 0x7bc30486050a56 0xec34f8151017a 0x40c1b581a50756 0x51c07e8293004a))) (q (q (w 0x1e22081c111003a 0x4bc1264151887e 0x1364218887d097e 0x1824302852b09ba) (w 0x122401289130756 0x6960888cdd0206 0x332093c12711f9 0x18d40118aa904da)) (q (w 0x1e0c34f888510f2 0x91c054822f109e 0x4d4093863f049a 0xa8c07e803f034a) (w 0x14ac34087970cba 0x177c0a882990432 0xeac30484890c0a 0x51c66e81031226)))) (q (q (q (w 0x3f60128111003a 0x16c02a81e70949 0x137426c8431097e 0x40c24489130756) (w 0x3f4088814719ba 0x79c02d8166824f 0x54603c80350556 0x91c12481990249)) (q (w 0x54406f80a2824b 0x12243408025024a 0x24440a38cdd0206 0x9607e812700f2) (w 0x1e606980df0489 0x21e429c82ff0739 0x28e44083bf0656 0x1dd4069c9af0d91))) (q (q (w 0x28c028831f174a 0x15640c188810822 0xa4c34f803b0c6a 0x2944d440518c7e) (w 0x128422c84a900a2 0x7c401f807909aa 0x44400e88a7122a 0x17d42c680351222)) (q (w 0x11f433c85fd0bfe 0x19f40a880250cb6 0x146012847d0cb6 0xefc3b986290649) (w 0x19443df87c1060e 0x5b443b87e11102 0x24427c8331146a 0x18d42ac85430d3e))))) (q (q (q (q (w 0x18fc149803b096e 0x12a425084dd081a 0x1e612b80bf09b2 0x44c31a8ca50a71) (w 0x311c34f88850dd6 0x95c03c889507fe 0x7431f88a7017e 0x1401a82030222)) (q (w 0x17f42fa858d0712 0xfc25484dd081a 0x14433c85ff09b2 0x9423e865b0cfa) (w 0x1e1c3b98b4e80f3 0x7c427f824f05a2 0x21e405182ff0b9e 0x311c31a81831102))) (q (q (w 0x110c149869f0076 0xfc03c80bd087e 0x103425084ad0952 0x17fc2fe84dd09b2) (w 0x19e433e858d0bea 0x196c028803504fe 0x18fc012847d114e 0xd22028c111003a)) (q (w 0x11f401a88a7049e 0x15a44414079804a 0x12a444084110a86 0x110c26e84d5122a) (w 0x1e42e788790762 0x18fc453803f0226 0xd40288111003a 0x11f433c858d0cfa)))) (q (q (q (w 0x1a7c01d80250cb6 0x44400e88a70526 0x14605e802508fa 0x10fc40087250b7d) (w 0x44405e8051078e 0x146012847d114e 0x229c1b083c70fd1 0x1f0203cc02508fa)) (q (w 0x7944a940a381a6 0xc1418387bf05f2 0x44c2ac8a57146a 0xd431f844b007e) (w 0xa4c31a86790b1a 0xe240028091084e 0x22041df86510fc2 0x1a7c32d867d0dbe))) (q (q (w 0x229c088801d0076 0x14403c802508fa 0x1e602880bf0532 0x10dc43c829902d5) (w 0x339c34f84270122 0x18fc3f482930076 0x12a41e580bf000a 0xd841c4805100f2)) (w 0x9423e88a70cb6 0x28c111003a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4362543144),(1,1805979736741036036),(2,1277980),(4,8458014896419112340029594753277958),(6,5704785945),(7,126033652970105136648265733),(8,16107864176),(11,13208400238713586335751),(13,1139542661348065376),(14,2080894),(15,732891937394493123879929847825),(16,693273021061321329719944314897),(18,139104395935840),(19,9740205143287027277828),(20,9335119974268909715500),(25,999917878492004448),(26,16980516908),(28,121510329843740),(29,1736788),(30,86321394720812),(31,1548328),(32,1126030214340239525),(33,72846414752968926645887181),(34,12617809948),(35,117108257234972),(36,112160656171053),(38,125908377108524),(39,12953264172),(40,139104395722848),(41,1823983139865886726),(44,15168397467),(46,959372835851280480),(47,11678236816),(49,4888652515108721386432906490855520),(50,12953542840),(52,8782738951750948502671774907006993),(53,12953559084),(56,500956458844291995273170048441107347800110),(61,999920078052008032),(62,972894631594926176),(65,118208305766544),(66,12684861484),(69,70730314881228268754960480),(76,118211795435673),(78,16913006632),(81,113950482816530956847718436),(83,14295408668),(86,777510369516953323218047008791),(87,12544348967910376710169),(89,72845197015620544632070284),(92,1085473625417850983),(93,15168430299),(94,139098422247448),(96,18932499043016516807011007229426516155024125405158929898692614),(97,103915728445484),(98,1139548160517578848),(99,1062975420436652134),(104,88520954478620),(106,1080969466973888553),(107,1053963819376672864),(108,16980598910),(110,139104395731046),(112,9224457524769951891552),(114,118757524684948),(117,28683330122368432716989370272080975888405676294150),(118,1139548158973976672),(122,1076465325107781728),(125,12885696552),(131,16980123744),(133,116561117773849),(134,125357278789677),(137,1026926272452075557),(139,16980599013),(140,1085498367449604297),(142,999917878290677856),(143,132504104607788),(145,1139536063003852896),(146,855785095075856486),(149,75566055071195379098968215),(156,103367511472574634396368969),(157,14610114065644726198278),(161,8376927351593282970459234548105238),(162,120960776315090),(164,130304812818476),(165,139103523315757),(166,88521357631584),(167,1148557006153957529),(169,106113677910112),(171,963886881375977558),(172,16912228392),(173,88521223315552),(174,132507057627180),(176,88520954880096),(177,106113677860960),(178,106113677795424),(180,5940563246247708852321),(183,3449113),(184,89464347826477860678557704),(185,9408911451963883192417),(186,292185284921710921637641297945),(187,124825206662251983023669283),(189,990910129817288800),(192,138551350796352),(194,513166747010748137351768284584296501846057),(195,32946955232161787707432966),(196,15369281580),(197,15302172717),(201,567611759564569102087382509602978104811526),(202,8377477000597060416286307802914841),(203,55614388186463523029196820),(204,11745419366),(205,125908377215072),(208,12953567398),(211,31435650370190558779121689),(220,8597182655677521379431),(221,10994736876432382058530),(222,102266259726381),(223,12953223196),(224,132507057872940),(225,954873085051469896),(226,3514649),(227,13208332681419566948390),(228,94905362591999278646140963),(230,1032479775533247787902085439517),(231,170160459315159289640517106369234913665030),(234,107598678072269438676475940),(235,9298023808194401501229),(236,130307497500716),(237,1080961229026099245),(238,10957852425724612870180),(239,113643380997850724399775769),(240,72845971959038166925779040),(241,108203214755541699262816303),(243,864788446912315437),(245,67103500528892385185800288),(246,130870278536229392593797158),(252,75566756119536571266883759),(253,18777536190788711387962550160942465049),(259,1135037413527871533),(262,9335106465118758371392),(264,9298226494919463764013),(266,267426182052135882470611034182),(267,9334917295786024239148),(269,132503030710316),(271,125907034898476),(272,16979787800),(273,3984960646214125551652),(275,1085495068914647084),(276,1085497816954929196),(282,8892330553156937392224),(283,12953567271),(284,16979796012),(296,596758434229875671898508238944),(298,1139527816330592352),(304,102762974726247580644384793),(305,12885925928),(306,72845750593609532349751392),(309,10671562817),(311,125908377100332),(312,31133566480225694837481513),(313,15301681255),(314,1135012671696379949),(315,75566276387071223366107239),(317,102816686456958),(324,1135009365041324077),(325,8892235973166782791776),(328,14295769132),(332,12886147129),(333,7084238856417759117376),(336,732891939128577147048250646536),(339,72844901930778954537574496),(340,8892402629995650072620),(342,15302074413),(347,72845898158551074480111712),(349,8892199941622730260576),(350,138554572243041),(362,138551351042112),(364,64987179224161949066707097),(366,15495773987504701005869),(371,3346889773514483057635307064467494),(379,8634071641868808749084),(380,3726688208735562678276),(382,14295769245),(388,11953868503918762827780),(389,441055131074998500295708946842028263940121),(390,11953940565911115702276),(391,1053962173867958469),(394,1053968221517553861),(397,132504104698009),(398,596756015640326151694317305952),(401,59485062437015105915108400262820184068),(402,3813588059175486950821527250374838786812067844),(403,179227241136199),(404,118210990497894),(405,14362935495),(406,13423403111),(407,14362927207),(409,125908377215129),(417,56828959477341169534609391404070928471),(418,1612349146651205702),(427,19948973277235043740205060),(428,31243388898249398576439792125250381001851279171669),(429,1463728159052103746),(430,34438873804978588346095851122291191014045717815381),(431,10738671752),(434,1067471873238515917),(437,15705260236),(438,109958746939432),(440,102762974708232082422341652),(442,7221280614359363798183568682098724),(446,1139516265283977260),(447,8892321554207039815776),(450,125358554259597),(453,117110606332057),(455,120960574890080),(456,3800475185030400884740),(457,1783450743219552262),(458,95668317429856),(459,1765436344710070278),(460,11007107220),(461,62871263923457465561219208),(465,14462679743887837822992),(466,12396716473473078755344),(467,114912724066400),(469,132505178579040),(470,1139536612759666790),(471,1026937276159164516),(472,132505178546272),(473,8191327256757740380256),(475,132505178087520),(476,596759038729728515754388160609),(477,1080978823225868432),(481,2687559694748632277954133324514706669823139876),(489,309521885859327508242703425577),(490,107598235323379625314517013),(492,12544200349672429617172),(494,8191345275007225151584),(495,59157542118927522824338441170095153157),(496,292185284921710918889868861460),(498,8449599696438547857613),(510,8892299034559366611040),(515,4888645092304410363104644838506592),(519,12544240881519320178708),(526,2352999700083914394583731783573529),(527,8892199942722308997216),(528,777463219196383572383053897757),(532,1769972933713297474),(533,7971868421699069449160649796501540),(536,119311441764448),(539,119311441666144),(540,119311441272928),(541,292185284589669533260483854356),(542,119311307448416),(543,119311307055200),(545,119310501748832),(546,977398781112287329),(548,8892321545959897243744),(551,8377477000597060416286307802914836),(557,534850852541204904180760911968),(558,105563317854232),(559,32040260867454665727688710),(560,387334858734755856),(561,7121298997547969658976),(563,3791284592382695805292948032270730953062662148),(564,484618585220788520933316203300969129230340),(572,307041169819187842248815951900),(573,121510733455456),(574,139103053766752),(575,121510732996704),(579,121510330736736),(580,139103053717600),(583,121509793472608),(584,139103053258848),(586,1067479014090604588),(589,8154442781860312612961),(590,104465954095207),(591,963886874463207449),(593,120960574849172),(595,8032096675049588280127517135863814),(596,122610245099616),(597,140202699612256),(599,140202699579488),(600,7969961828124573556832),(601,140202699120736),(605,1004422578033639521),(606,107598567364772951415431209),(607,1144036915530088606),(609,122610379333728),(610,122610379268192),(611,122610378874976),(612,122610110832736),(613,122610110439520),(614,122609573568608),(615,121510599204960),(616,121510061940832),(617,119311038685280),(618,999920078052524128),(619,999920078052130912),(620,999920077515260000),(622,990910679237263456),(630,15369789542),(632,15772442726),(633,1126028565005615207),(635,14765719765),(639,13134568226422339960868),(641,113643380997851275766202393),(651,59152998829464836807049202854514442244),(659,277327586008310771481005129734),(661,131407277252710),(664,131404995551334),(665,1071984269831225446),(666,1071984269830963302),(669,1071980969417031782),(673,32644797613786116519206953),(679,886400735498758529248056123433),(682,7969961824276282810464),(685,1053963823471042656),(688,7969894260933808873625),(690,132506789388390),(691,128108474212454),(692,132506789159014),(694,128108407095399),(696,8412683688642851577952),(700,34439041093239171465292842389228192041439504703524),(704,63145226128568818185899969870798749716),(705,137454994415826),(708,8191345278856522702944),(711,32039854976030798694629380),(716,1135023664531472449),(718,132504104689817),(728,129207985799212),(732,132507057823788),(741,1139527812169596972),(743,35667296630261778424987684),(745,13503584177088541573166),(746,7121298997547969486944),(747,132507192090726),(750,140203907735654),(751,132507191599206),(753,140203773485158),(755,140203772993638),(756,1080995317913337959),(757,1144045712696524903),(773,292188912178866189981889142840),(784,14496768148),(787,1071965569811243047),(810,8892402627796157202577),(818,9261296970277437530260),(819,16174817467),(856,76473450488743443911147548),(857,1193490187418648580),(858,4888635186063865384951494271508576),(859,1769950939722072068),(860,732891635790277062173288349721),(863,8892389116999154401382),(865,1842008533760000004),(866,8892199942722040307808),(869,3088681),(870,3481897),(871,3449129),(872,3547417),(873,14429913254),(874,16980090924),(876,8412688192243150422169),(877,13872906371428751179801),(879,139100905013306),(880,1139541012483276900),(882,9224389972431117967570),(883,139104396026049),(884,8892402627798036660429),(885,564565342529717118843216199725),(886,3252503),(890,7969952812676766965910),(892,1031392491905507392),(893,999913477223743581),(895,732891937394506636878170759173),(896,3547421),(897,15827869416879370706970),(898,105563317837848),(899,999917329072046176),(901,8892402626148567720038),(904,102762974721744530773147677),(905,70427898945374174793859209),(906,2793769),(907,3547433),(908,3186987),(909,3547437),(910,3481959),(911,3481969),(912,3514697),(915,3383611),(918,3837337146331765342228),(920,118210989703264),(922,3547457),(923,1085498365838499884),(924,25390246441303525124259844),(925,3252549),(926,3006789),(929,3252551),(930,841874792916708181866770505748),(933,3449161),(934,3514711),(935,1085473624948007015),(937,131403519107230),(943,1031444725486919776),(948,15168413915),(949,10920801276951391404057),(951,3514709),(953,3383639),(956,130306423800013),(958,137454725931218),(959,12953354388),(960,139100904849436),(961,117661167190105),(969,3383655),(970,7121298993149318578272),(971,1139548160517644384),(972,35667591683584768331816985),(973,8892393618947635019872),(975,1085473625417711660),(979,12953567385),(981,1085473623336812588),(984,125357748199527),(987,1130524467246309524),(988,140202162528409),(989,8458052039456695282286245492465732),(990,1032479775680835256241600561188),(993,132504104444000),(994,732891031327367254858969456648),(999,8560320698774942449828),(1001,3416445),(1003,139103590563942),(1011,1139548158973927520),(1014,8892330561406831796320),(1020,292188911920602760251867332644),(1025,1139536613565079654),(1030,13872483023715849142297),(1035,1080995317913477223),(1044,113643380930293430313361433),(1048,990910679573102745),(1053,14429659232),(1054,14497259673),(1057,72845787460067835063435360),(1059,13422633063),(1063,990910129816895584),(1065,1139539912636768352),(1067,881448370989410184924271812644),(1069,60755643707594021924831328),(1070,8892402629997261037664),(1074,139103993372860),(1077,7121298999747529728151),(1085,596757224824436216000735395936),(1087,8892321554206771380320),(1091,8458074324795401573762395369873428),(1096,534980375342545728000057058022040392638470),(1097,732894659248524229666949767173),(1098,8892321552557503938656),(1099,39556538089628817132450351268005405065610701119524),(1104,596757224750631225307387707488),(1107,139104396026076),(1109,12953575568),(1114,1053963823135424608),(1116,9224218816399864447120),(1117,1139548158973935712),(1119,596754202436073183732005273696),(1121,132504104607902),(1123,1343641),(1124,106114550341728),(1144,138552693219412),(1146,102763306875729497698246676),(1152,1031442525658071142),(1158,137454323122278),(1159,71939646556238516089069670),(1160,12819243169),(1162,95668317397088),(1163,1148536116775272544),(1164,84628054328766330044620820),(1168,106113140916326),(1169,3416405),(1171,999919528229519510),(1172,3481957),(1173,1787965338231554052),(1174,1004424227301081185),(1176,64382421166437909448949856),(1177,12349390997),(1179,2150123604822501335320604474130436),(1180,14429913191),(1181,12349391001),(1182,1360025),(1185,869295894293635225),(1186,8892321554204019794016),(1190,1135024762164011111),(1192,72844274606351017906864224),(1194,120960776315028),(1195,120960776315033),(1196,89467041551042968243478536),(1198,7379562389336584855597),(1199,812119194395164532798566768648),(1200,118207768854624),(1201,14496768150),(1202,16779067605),(1203,1769625),(1204,3449209),(1205,846808417636565098480897024082),(1207,12752191641),(1211,14295728312),(1215,1085473625686343776),(1220,1253479),(1221,1085496718383169638),(1223,1085496717242605670),(1225,113945538557683450266665028),(1229,15348222557861031116856),(1231,12617973913),(1233,102762974703728481855021076),(1234,1531271707766587412),(1236,990912329042010260),(1239,3416421),(1242,1085496716101468262),(1243,255046176864330879080394727460),(1253,16911966248),(1254,140200081875097),(1258,106115221536912),(1266,107602773289986198843457572),(1272,693303849223123828823946371080),(1273,1053962173263904832),(1276,999917878961684563),(1277,12617719956),(1282,103367511432038939215175702),(1283,120960574963908),(1284,999917878962176153),(1286,139104999932097),(1290,118209849376921),(1296,9335106465120168443968),(1298,1085496718383685828),(1304,1693410090444988472),(1306,13872483025365921890329),(1310,693272114366956623696335413268),(1312,1085493419445952713),(1314,103367511405016791560798230),(1320,8892375600152220139696),(1323,257522056795314166894040481812),(1331,8560284664479895593158),(1337,9298154428528259072029),(1338,869295894964732048),(1342,742796666782169733297973993489),(1345,128657827537100),(1347,8560307181378184986726),(1351,1085498366912733360),(1352,999917878962077849),(1360,120406859235476),(1364,113643380997842478062567465),(1365,14429962424),(1368,131956697014313),(1369,139103523242137),(1372,16779067607),(1373,11678310503),(1374,905319193217540233),(1380,693292062196459156729611100180),(1381,8782738951750948502675624271486984),(1382,881448370804924729788666847273),(1383,250093207523047756379608817689),(1384,1080992568060772464),(1387,19275915559573569796012425065751937032),(1389,103364361879589),(1401,89467041551042968243478564),(1402,107598678076773038303813667),(1404,139100905013276),(1410,102762974726249779869425684),(1412,1540282755446382614),(1413,886422497639318679062586384482),(1415,693273020434064475570141560849),(1417,9335119974268373172288),(1422,1135035763589218428),(1425,17114341542),(1430,116561655046169),(1439,693273020434028447872634224648),(1442,107598678072269438676475945),(1448,16779067611),(1454,107599010100150317097525289),(1456,3992279881050162409759403015751275290189701128),(1459,1022435876964696212),(1462,693273020434064477219677478917),(1463,9335137999664684048585),(1471,89765988985562362099712008),(1474,137454121836757),(1476,19275996696640531701791573239889805380),(1481,131954817966121),(1482,139102919499964),(1504,126034796753829742013726788),(1510,31435465902749821683605529),(1521,2393611566755329507414853835604004),(1522,4381456082568430915963916080717860),(1524,1126021967399051413),(1526,12953551001),(1529,65289373785569761890058384),(1533,574473094970082798742581878982),(1535,72846340916446986914766993),(1544,120960574849175),(1546,12348334101),(1552,126035128930346452313145404),(1566,106115624018070),(1568,1085497817693896828),(1569,20771662145633012960815346511126167597),(1571,125357748199465),(1578,1085498367650930864),(1582,139104127590618),(1583,1032473428561955796012945842181),(1584,139104999809212),(1585,3800484189480675639332),(1597,15385071002865149583433),(1598,9224403481030506987717),(1606,106114550341785),(1607,8892393620597372362897),(1611,138554572243009),(1612,16913399873),(1615,11678236689),(1616,7379557918178389729428),(1621,12618104422856315822087),(1625,16913301621),(1626,972895729361297556),(1631,118761685713049),(1634,9224444023324234522794),(1635,972878685320454294),(1636,15302557813),(1638,113945095817803035383988232),(1639,13134545706773861965860),(1645,68916889258322026468835528),(1650,89463204128345290686365721),(1653,1531274456680013844),(1655,12618036868861838139465),(1656,841834289289466077568756719645),(1661,15237474508084322050083),(1669,118209178165392),(1670,125357748953229),(1672,534852968530387177594783252633),(1676,1134990127547465752),(1680,693273021577830163784214454280),(1681,71637267518373420261245076),(1685,14429962393)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478301 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e632d847d1419 0x127a012c051004a 0x12a42c440d3884e 0x18142b685de81bf) (w 0x166444540fd8c12 0x13541d3836a8207 0x49e23d855a8223 0x1f20a3c48707c9)) (q (w 0x1e0c2068b2d078a 0x2fa20a8c42d017e 0xfa408b8c7d0952 0x10342448cdb109e) (w 0x1e0c59683c5085a 0x5120b5c151017e 0x1e0c59683c5081a 0x1a5c457416d817e))) (q (q (w 0x13c4318416b82d6 0x7448b865f065a 0x2fc3c183c502d6 0x5b40a8847b06d6) (w 0xaea0a8c42d165a 0x94457416b851e 0x6962b18b9302db 0xfc206bc0d70009)) (q (w 0xf2404f863108aa 0x7be242800483cb 0xdaa0fbc7c30009 0xbf400242198b52) (w 0x1b846208902845f 0x9061da8c8e8463 0xca136c25912fd 0x2a8213fc4370952)))) (q (q (q (w 0xedc304405980b2 0x3a2147c8ab05c2 0x12015c02b02c2 0x110c0154115822a) (w 0x5861dc86008057 0x2bd40bb81a303a1 0x60c27281b50456 0x230c35488f682ef)) (q (w 0x5cc0ff8c8d05de 0x1ee44e6814f11f2 0x7412f82c51646 0x5ce257801c829f) (w 0xdac021862f028d 0x10f4189856b144a 0xb2c00e41478ebe 0x8ae35680108347))) (q (q (w 0x12149c2ab0009 0xd8c0214295852a 0x7760ee81a88087 0x9640d0886b0491) (w 0x41401b89368547 0x14447b40ff81fe 0x1a9c35686af11f2 0x12ac00e405185a6)) (q (w 0x82415882de820b 0xa9615984208413 0x6a155c3950009 0x10fc418401b804a) (w 0xace2d78cc48563 0xce43a4866b1781 0x104417f8321042a 0x221443c83bf0f62))))) (q (q (q (q (w 0x210ac88b1102 0x10bc0a8400184a6 0xaee12e894282a3 0xaca118c4f50461) (w 0x18ec47a42b38cb2 0xb2e2b286be857f 0x155216dc4430765 0x19743f342e58886)) (q (w 0x19612c806485fb 0x20a2181c25719c9 0x19040ef433784ae 0x4e6321813883bf) (w 0x78219cc42f1231 0x13b438541e18886 0xd1e31e8cf08683 0x153a1a4c29f0759))) (q (q (w 0xff418e434d8c8e 0xa9613e82a4863b 0x221a0bac56302e9 0x191c30543618c76) (w 0x8fe11f845a86cf 0x50a1b9c6350ff1 0x18ec2c041438c8e 0xe0631e83de86f3)) (q (w 0x18a1c4c63d1711 0x110435a40638bee 0x64e31c8192872b 0x22420e7c63d039d) (w 0x32ac192439d8c7a 0xd7648a835c864b 0x72075c28101d5 0x197c00e439f8cc6)))) (q (q (q (w 0xeb6330801c874f 0x721d9c68d0039 0x176400e43b58bba 0xf362f0801c8773) (w 0x72162c2c50039 0x12e400e43cf8bce 0xf8e25a801c87bf 0x72167c2cf0039)) (q (w 0xb1c00e42cd859a 0xb26164801c858f 0x721f2c5e50039 0x12cc00e43e78bc6) (w 0xfae34a801c87d3 0x721fbc6910039 0x1a3c00e43fd8d26 0xffe34184be803b))) (q (q (w 0xb42200c6830bd5 0x3cc00242d18d06 0x3c6078800481e7 0x12201c4990009) (w 0x26c00240a18142 0xa7614e80048137 0x12209c4970009 0x424002415582aa)) (q (w 0xf601e80048213 0x1220ac47f0009 0x12440024421891e 0x56e0ad8004885f) (w 0x120a6c14d0009 0x43c0024085810a 0x3de07c80f6800b 0x59a024c0f90091)))))) (q (q (q (q (q (w 0x3e424d410f81f2 0x5a607c816882cf 0xed207cc0f903ad 0xf3402f41d78ada) (w 0xed42708366886b 0x75c30444418b9a 0x75e21e84c90c0a 0x1362225c1c10551)) (q (w 0x27ca22cc15b082a 0x33bc440445b8842 0x27ca239c4a102e6 0x205c1fe41ef83de) (w 0x12841fe447f803a 0x8c59f8a3c8903 0x100c0f74425884a 0x100e250801c83df))) (q (q (w 0xd9466d44838b9a 0xeb44f94485878a 0x11c01c83f28917 0x12360d183f6808f) (w 0x26a2247c10508fd 0x106419d449188f6 0x7f44da433b8642 0xeac195805f13e6)) (q (w 0x21720fec3b1076e 0x22241da84938ad2 0x101224bc6a30d2e 0x10161e2843102e6) (w 0x126644480251115 0x4aa24dc5690ca9 0x60c52b412b825e 0xb141fb449f85fe)))) (q (q (q (w 0x12a638781a8894b 0x12ae1d683a706d5 0x23e447385590e59 0x3282256c6971096) (w 0x12be09881e10142 0x95c259c03f04d9 0xec42b48354896b 0x15f42bf896486ab)) (q (w 0x29cc0fb8298896f 0xe1c012836b096e 0x12fe16283fc8973 0x92428580810efd) (w 0x100430344c18c62 0x22ac16082e1076e 0x130427685050583 0x1ac10384bf0c62))) (q (q (w 0x93c012829904da 0x114c22a845106d2 0x12d414c44b98972 0x87425788c2896b) (w 0x58c14e841f05e2 0xfdc0d180f885e3 0x11544c480e0895f 0xac62188788983)) (q (w 0x9d4433805f0c9e 0x7409881a3059a 0x156434b888b07ee 0x70444088850822) (w 0x25842d4857f0af6 0xe405089f30076 0x222c1c38465082a 0x12bc4bb402b804a))))) (q (q (q (q (w 0x27cc539857f0af6 0x12be1c380250982 0xac012888b0d2e 0x93c25c8001106a) (w 0x1a5c27980e08057 0x115422980251116 0x16e40e084db93e6 0x600083870056)) (q (w 0xae0b18133054d 0x143c01980db0efd 0xb8416083b700fe 0x1fe18d81631156) (w 0x1fc15380b50055 0x81c2608049121a 0x29cc1b4845508ae 0xe1c01287ab05e2))) (q (q (w 0xa9c1ff82c48057 0x424071812f016e 0xac22884c314e6 0xc6c0b18387004a) (w 0xcc04c83fe80ff 0xb0c15c83b701ee 0x10fc0b182c51156 0xa9c05a86f48133)) (q (w 0x11ec01c843f0132 0xca03fc16300fe 0x29cc21f83c507fe 0x22ac16183b705e2) (w 0x1fc22986c5058a 0x1fe0b18387004a 0x32d4084809914e5 0xedc019845107fe)))) (q (q (q (w 0x9416288ab0586 0x29ca04cc31b02c6 0xcc228812f0dea 0x93c03f40db82c6) (w 0x27ca07bc4b90002 0x4260e082290d4e 0x131c099c3cd07d5 0xae616282ef08c6)) (q (w 0x38625580e106d5 0x12e616482c700bd 0x3082273c6a70b31 0x219c3e082850c9e) (w 0x190429f81a3146a 0x222c34b83b507fa 0xec1d784e70ffa 0x114422a847b082a))) (q (q (w 0xe1c2c6846506d6 0x94659857b01ee 0x15ec1c384da8347 0x103404543af8b72) (w 0x136e20a836a8117 0x1f04273cc7b115d 0x14fc228864903c2 0x22c35388f90452)) (q (w 0xf341da89150c82 0xe1c2c6803b0d3e 0x32cc2f9857b01ee 0xebc2dc81a3004a) (w 0xe2c0a48398875f 0x16e40d183af014a 0x68e035826c8293 0x1a7c44541498292))))))) (q (q (q (q (q (q (w 0x13041d7c6970717 0xf441c3802514e6 0x1fc1c3857b09b6 0x1fc45a803a80ff) (w 0x22d203fc57b070e 0x13a62bd84c1870e 0x912275c5f50571 0x2434200820103fe)) (q (w 0x84411d808109d6 0xdac22984550292 0x10401283870af6 0xdac22a81490422) (w 0x10601283870af6 0x8ee22e800d05a9 0x1f0451a854d1069 0x34048836105ab))) (q (q (w 0x1c141da86410b1a 0x1c1222ec0250476 0x10540a4845d084e 0x1041c3857b06d6) (w 0x3dc03f84e90076 0x1fc27480410206 0x1f4c1bc4041804a 0x19042c682d51246)) (q (w 0xec3fe84270206 0x16e413b886680ff 0x1fc13c828d050a 0x40c35387fd0122) (w 0x105401d823b076a 0x115422b845308f6 0xe1c232802506d6 0x22a03fc57b01ee)))) (q (q (q (w 0x96c03f408b922a 0x10602082590082 0x175203fc38706d5 0xe54016414984be) (w 0x10f45ff803306a6 0x1302016c47b0762 0xedc53a4277896e 0x29ca142c5ff09a2)) (q (w 0x9426d84ed0ed2 0xb5613b85a9070e 0x81c1bcca7303ed 0x181c08f82d5072b) (w 0x1041c38025050a 0x108c3ff411f84ee 0x96408f4285965a 0x9410881a2823f))) (q (q (w 0x47e08f8565070e 0x9dc08f836906f1 0x23e208fc387004a 0x192434b87c109ce) (w 0x191407b858d004a 0xf446648285023e 0x22ba16ac11f0f62 0x47c01286970a96)) (q (w 0x9640f18aca86f3 0x109458780cb08c2 0xf6c311884b0046 0x248c20a80910e5a) (w 0x8c445787930da2 0x1efc3e587c11022 0x119431b86490d2e 0xa1416a83790c8a))))) (q (q (q (q (w 0x3dc01285ed07a2 0x5442a141e3823e 0x204411888f90452 0x212c2c685ed0d2e) (w 0x47c0f1803b08f6 0x78e34b802501ee 0x15c42a1841711cd 0x1a5c11888f9115e)) (q (w 0x163401285ed14e6 0x1eac08f80f7070e 0x78c12f82f10966 0x114c23d802a85ab) (w 0x78c12f82d508a2 0x29438989308057 0x230c5398a51078a 0xcc06d845107fe))) (q (q (w 0x97c0b1844305e2 0xe6a0f1c3b1004a 0x230c17783ef0696 0x27c21e83b10962) (w 0xec425888c30c0e 0x17f423142d5887a 0xffc016805b0262 0x1e7c02482d5065e)) (q (w 0xe1c020811f098e 0x239a16ac02b08f6 0x23e42a1841b170a 0xfac01f86971022) (w 0x15f44558025083e 0x163401282110afe 0xd2c0e0836a8697 0xe1c263816302ca)))) (q (q (q (w 0x11ec020811f01ee 0xf141ff4165828e 0xae401c847b05aa 0x59401982ef0262) (w 0x59621e83b10bfa 0x2324258832f0059 0xec4303821d1186 0x106c2a1402d887a)) (q (w 0xb5640888f911ce 0x47c016825902c9 0x29cc14e402d8082 0x941ca81a282cb) (w 0xde6016834b870e 0x15ac30382e104d9 0xde61d8804106f2 0x2044473854d1799))) (q (q (w 0x96420f8697007e 0x114413f81e107d6 0x87446484db14e6 0xb42b5803b0c0e) (w 0xe1c23280250762 0x47c02085a901ee 0xac54183ea872b 0x16a41c38041072a)) (q (w 0x131c09988c8872b 0xde41ca834a8267 0x5cc00e434b805a 0xe6e0b98706872b) (w 0x19221f7c0251095 0x107e32183bf1326 0x192430b86190711 0x108c17f87bb0f82)))))) (q (q (q (q (q (w 0x22bc47c88db0aae 0xbfc1c444579966 0x117630b86190076 0x163423287bb0075) (w 0x118417f803a88c3 0x119422e86490f82 0xea230c0f70b1a 0x9dc65984610846)) (q (w 0xf340454461804a 0x22941ca857b0be6 0x12ac4518411050a 0x114400e408b870e) (w 0x12ce255804106d6 0xa0c07744b7870e 0x1c0c37e866f0236 0xfe42c780030c9a))) (q (q (w 0x223c0bf801d0942 0xe5445283bf0fc6 0xe3b983050016 0x88c3de811f12b9) (w 0x1cb42c684570006 0x1efc23288a3083e 0x19243e087d30f92 0x1041ca88a50c86)) (q (w 0x3dc230808b0956 0x29cc0e0856f1966 0x9dc1c384b706d2 0x311c41c4003804a) (w 0x2112001c0030aae 0x2212005c003188e 0x33ba045c6a7023e 0x1efc3b9808b0806)))) (q (q (q (w 0xe5447086430c92 0x108c0128cb301ee 0x163407b84570016 0x2354454802508ca) (w 0xe1c00184ab04ee 0x16a425940038082 0x72001c3870006 0x862005c45108aa)) (q (w 0x594176408b870e 0x941bc802d0266 0x4ca016c003070e 0xe2077c8c9058e) (w 0x2cc68883850092 0x3bc1d884b9058e 0x17f4016411b8886 0x59616683f68267))) (q (q (w 0xfa420f82fb1a22 0x34401d80330822 0xec407b84650072 0x5fe0018443065e) (w 0xfa402f80490165 0x5fc00e8165098e 0x940458cb3070e 0x14f403f81c10afe)) (q (w 0x2ce00185690bfa 0x1bac4e586a705a9 0x16342b481330166 0x94045800301ee) (w 0x272059c07f0382 0x1ef4254409d804a 0x4ce35388850226 0x1194099848d04e9))))) (q (q (q (q (w 0x15fc01280f70b1a 0x60c0ee41338382 0x1634012813311f2 0x2212099c1c101ee) (w 0x4cc2ac88f90d4e 0x17c03a835505f6 0x6340f884c307d2 0x15fc0128535003a)) (q (w 0xec430382030afa 0x96c25741338006 0x163435386eb02fe 0x5fe2a680251966) (w 0x5941a983e91579 0x5fc16a8443003a 0x163404e8133065e 0x7042bf802501ee))) (q (q (w 0xfaa04ec0030762 0x89446184b907d2 0x1fc0598607013a 0x1fe04580030762) (w 0x22e1f583e91185 0xb60018379005a 0x239c01686a71101 0x2e005802500fe)) (q (w 0xe1c00584ab0729 0x3401d400b8082 0xf6c0cf8322805b 0x317c0be8135019e) (w 0x9fc3c986d11246 0x1efc3e587c10446 0x15ac32488f9095a 0xcc431f853d0ad2)))) (q (q (q (w 0x212c3f886370762 0x1fe2138697004a 0x239c396854d023d 0x181c10e88c904fe) (w 0x1a5c020884b00fe 0x163423280250122 0xec420a800b01ee 0x10434b88108083)) (q (w 0xec00580250476 0xac11d404188f6 0x2c012804111e2 0xac445404188f6) (w 0x1a5c00580250d3e 0x1a5c005407f8016 0x1fc0b18234813b 0x1a7c22880251116))) (q (q (w 0x10604e80410016 0x1fa059c57111cd 0x2c04e838b0696 0x96c074407f804a) (w 0x26d42b8832a81d3 0x6a40c683031022 0x942ac88af09ea 0x1b6440840f78306)) (q (w 0xc7c1958799078a 0x47e457863509ea 0x4ce12e88ab0ba9 0xe84267811f0a75) (w 0x1dac101818d0c0a 0x20343e5871701ee 0x124c457818309e2 0x2c7431f807f0bae)))))))) (q (q (q (q (q (q (q (w 0x47e012848708f6 0x80c30283b70265 0x175c249871701ee 0x4ce132860481ef) (w 0x1f2c32484170165 0x13d408f881101ee 0x1a7c445863f0c6a 0x175c24988af0aae)) (q (w 0x1fc243847b163a 0x2ce012884b004a 0x162c0fc848d0379 0x13c405983a707ee) (w 0x121c23d8b1d0bae 0x2042059c07f004a 0x212c21c81830606 0x80c488870f0066))) (q (q (w 0xbdc1bd8a8f0012 0xfac1d683a706d6 0x107c4738173072a 0x22bc2ab842305fe) (w 0x1fc403f84650926 0x2cc46d86351136 0x61c1ea40f7804a 0x26bc1eb83d90782)) (q (w 0xbfc32487c11246 0x22bc22b85570846 0x119407b863f0926 0x13d444d87f100fe) (w 0x9405988db0c6a 0x108c004899a81ef 0x216a004c6350aae 0x204412f81b10032)))) (q (q (q (w 0x1f2c04680910e2e 0x15640c186490e5a 0x239c42582030822 0xec42b4831d0c12) (w 0x222c06b8009115e 0xed42eb863f0d3e 0x119405988db01ee 0x13d444d87f100fe)) (q (w 0x682004c0250c6a 0x222c20081ff0402 0x65443940b38d3e 0xaec333858f1022) (w 0x230c5f1818d031e 0x248c05986050406 0x168c18387bf0f82 0x150c1b986490b2a))) (q (q (w 0x190431a889b0fe2 0x60c34f888b0a7e 0xb9447340b39096 0x2cc21384111022) (w 0x9403f869f1116 0x2ce06b83b10012 0xf3430281f307d5 0x2044473817303c2)) (q (w 0xec401284270822 0x110c18f857881ef 0x2442e98811068a 0x163c35b8b050f52) (w 0x2f8c2d1818f0322 0x60c2a18381168a 0x17b430282031096 0xec4270889b0fe2))))) (q (q (q (q (w 0x248c4d787bf0f26 0x190429f86490f82 0x9431a80d70012 0x119403f80b301ee) (w 0x5f65338bfa823f 0x10dc408826111cd 0x96415c417f8886 0x60c2bc820b1116)) (q (w 0x5fc0be85f91096 0x47c2e68345063e 0x1efc3e087931246 0x35c05980f70c92) (w 0x18d427a807f08ca 0x1384012853f0c82 0x2ce1e883b10012 0x192208fc1f71115))) (q (q (w 0x1a7c10580f70af2 0x47c0c183b10c6a 0x212c270853f0c82 0x5cc01940f7804a) (w 0x222c081869f01a2 0x9407b832f03ee 0x2403f83d10762 0x2cc1b1836914e6)) (q (w 0x40a07bc02507a2 0x29cc07b844303ee 0xf44059836306d2 0xb0c17740b3804a) (w 0xee401983ff04b2 0x15e4101860504a2 0x18d403f841b0c92 0xec4270853f0c82)))) (q (q (q (w 0x121c23d8b1d087a 0x212c0c180b311b6 0x24197802511ce 0x230c08d85d481ef) (w 0x940f180db04be 0xcbc07b88110762 0x10f401c800909ea 0x22bc05988db090e)) (q (w 0x10f409940db804a 0x12d403f83b101ee 0xbba08dc0251022 0x9b412c8251051e) (w 0x1c5c58e81b10406 0x236c3e5848708f6 0x5441388aa90046 0x13d403f88af0ada))) (q (q (w 0x212c0c185590c6a 0x204425a80090c82 0x16142c1411f804a 0x121c23d811b163a) (w 0x2cc07b88db078a 0x9440884b5023e 0xcc417280da81ef 0x158415340db81ee)) (q (w 0x10fc18d825d051e 0x22bc2b6827111b6 0x13d403f800901b6 0x3dc0b180251096) (w 0x14ac50a806281b7 0x2641478a8f0ada 0x1fc2b088c3054e 0x168c075406382c6)))))) (q (q (q (q (q (w 0x13fc15786510c4a 0xa9c15c8501168a 0x15411287271252 0x24843b3876d00c2) (w 0xbfc1df89b707ae 0x10fc21c88db11ce 0x11944578063081a 0x18d427a889b0fe2)) (q (w 0xbc413681830ab2 0x36c2ce8873049e 0x18601280f71096 0x114446183ff0571) (w 0x6ac38a8cea80c7 0x80c46d808d0032 0x1bd407180e7031a 0x4c409782bb0292))) (q (q (w 0xb9401988e700c6 0x93c03083b10886 0x60c07b816301b6 0x94232884b0ab2) (w 0x11441ff83b280c3 0x18e03f80330c0a 0x45204cc0f30009 0xcbc2bc40db9a1a)) (q (w 0xe44aa40e789c2 0x27c43b540eb814e 0x157c42540f78046 0x47e16287a68237) (w 0x1a6c40882c512dd 0x1924445824f04ae 0x4be31b811b0d5a 0xbba099c69b023d)))) (q (q (q (w 0xed41fb4149858a 0x5fe11282ee82fb 0x95c40686cb0f89 0xe5419541878046) (w 0x5cc1fe418f8a66 0x6ae1da801c833f 0x127a0eec43309ed 0x12ac0be41e38ac6)) (q (w 0x8140f641f38972 0x6cc0c882b50ba2 0x7e60b1803283db 0x1a5c445869d0049) (w 0x8d615783f68433 0x181a11dc0a113f5 0x311c13983b1076a 0x86c07e42618a7a))) (q (q (w 0xee422540fd80be 0x496166812484cb 0x2af20aac15500be 0x96c49d835f0332) (w 0x9d6221862084e7 0x20f20c5c18b0731 0x1a8c47b4277887e 0xa8e16282a284ff)) (q (w 0x153413083b50115 0x230c13f408b9562 0x986028888507d2 0x9841f583b504fd) (w 0x6840cc88c90292 0xad60288885058a 0x6841f581ff0939 0xae60288885058a))))) (q (q (q (q (w 0x132c263814511a9 0x23840a48b090112 0xae4250817304c2 0x190432487bf0ee6) (w 0x18cc12b808b056a 0xb1412480a90d4a 0x1a5c4228051110a 0x221434b82c48113)) (q (w 0x106c4708aab00a2 0xedc0f940898112 0x22e1da860718aa 0xe4251843d01b5) (w 0x22206dc0a701d6 0x226028888504b2 0x9861f583e9054d 0xad602882c51109))) (q (q (w 0x144442825f0d89 0x53c44242b5856a 0x22440582b500a2 0x18c26e40898d2e) (w 0x226044827e80c7 0x2214044814b11f1 0xa7c151414b80a2 0xd435588f6829f)) (q (w 0x52e04488f90296 0x144442829f0245 0x14604488f90296 0xff2044c105097d) (w 0x2dc20241238972 0x52e1f481e0816f 0x15a4249809d1141 0x31540f9409d8762)))) (q (q (q (w 0xba13fc5690936 0x11941af8115007a 0x108c4b08881083e 0x18e4068887905fe) (w 0x21405088350ab2 0x21406d803b04ea 0x9d606880510142 0xa6a15ac6a31111)) (q (w 0x16842e786430142 0x10442a184928537 0x5cc4f988810772 0xcc20a842100fe) (w 0x21e422183b109ba 0x168406882b50536 0xdfc18c429b80a2 0x34435188890573))) (q (q (w 0xb0e21f80470072 0xb0c35188951111 0x44c14d803b0072 0x44e068883504ea) (w 0xed413ac39f0919 0xb0e21f80ea8537 0x19f2089c6a70225 0xb5621782c78526)) (q (w 0x1e0410b42e581b2 0x1e0433e42179116 0x8aa176c0d9085e 0x85e089821707a2) (w 0x239a115c7811175 0x35c20f83a7072a 0x6ec05642f188ca 0x6a458486ed0e32))))))) (q (q (q (q (q (q (w 0x63422687a30f42 0x139429d84790b4e 0x137c312861d09c6 0x1dcc38b89af0a02) (w 0x1efc3e587c10e4e 0x107c55485cf06ee 0x10e4473832b0c86 0x45401e802f01d2)) (q (w 0xed414d887305e2 0x18d406880bf18c6 0x28444d85ed0ab2 0x22bc21182ff010a) (w 0x2840288adb004a 0xfa4132402f810a 0xec426e803301ae 0xec10b802f0886))) (q (q (w 0xbe08980d10586 0x44c01782ed1095 0x44c64c888a805f 0x190c1e140ad85ca) (w 0x414473832b163a 0x9426b837f02e6 0x26bc4f2853a81af 0x2aa45f187c1031a)) (q (w 0x10e4473832b0c86 0x108c00483b501ae 0x18d4457827105fe 0x2601281830ab2) (w 0x110c1d880b309b9 0x225415c40098012 0xec01c843f008e 0x94445820b0012)))) (q (q (q (w 0x44c0688051015a 0xb944254009805e 0x3f2004c1130012 0x134c0a6815b1a46) (w 0xaa40ae89f2805f 0x414023c3cd0896 0x56c26a805f015b 0x22541d8843d029a)) (q (w 0xb3c1f540b38072 0x21e41d882a907d2 0xe54440841f05fe 0x1fc1b583a70772) (w 0x18d423284150842 0x93206bc7fd084e 0x21c02f82cd0332 0x454002803d01e2))) (q (q (w 0xb341f54005810a 0x190c4408173007b 0x248c4d78468810f 0x28d42e787c10b3e) (w 0x5340ad805f010e 0xed40468093000a 0x1f8417f8c6314ae 0x35c3fe842710ee)) (q (w 0x2bd419240058ab2 0x190c2ac86350446 0xecc2708b0a8127 0x163415484970b9a) (w 0x317c58480a90126 0x1f043b98793135e 0x190c1df8a350f7e 0x10dc25083e91102))))) (q (q (q (q (w 0x109c43b84dd09b2 0xec42ac80d70ffa 0x15a206bc00510f2 0xaa4303858d0446) (w 0x56c10d805f079a 0x21e41d880d7029a 0x163fe8427000a 0x5e4022c0850089)) (q (w 0xf240174005800a 0x29c4aa80b301b6 0x214002803b0072 0x24028888b056a) (w 0x1a9c081400585ca 0xbe1e8800d017a 0x2042059c6a70009 0x36411540d7817a))) (q (q (w 0x3a40598c9681d3 0x24002802f0076 0x348c21a82a88167 0x10f4269814d02b6) (w 0x29c4aa80db0792 0xec0598039010a 0x160048005005e 0xcfc3a187630749)) (q (w 0x1c5c3908327003e 0x1e443c78ad708e2 0x13fc30b864308ba 0x60c01182ff0b9e) (w 0x109c2a185590c6a 0x225c3e0402f8b42 0x5cc48740b38f96 0x28d43218881086e)))) (q (q (q (w 0x15a430382030166 0xed401788790762 0x60c01d84270a86 0x17b42d085590c6a) (w 0x1dac3138acc805f 0x1f2c3e08717135e 0x22041958643101a 0x150c1da80a7109e)) (q (w 0x18d40c1887902a2 0xbc01c85a10ab2 0x2ca06dc7fd056a 0x15a432486070406) (w 0x21c44086eb0836 0x135402f8173079a 0x225421e814d02b6 0xbc01c80db0762))) (q (q (w 0x140c185a1056a 0x1ff402885590c6a 0xb94445402f8012 0x190c472402f805e) (w 0x21e10586ad030e 0x36406dc2931175 0x29c4278087115e 0x3a6006803b0072)) (q (w 0x29c3db80db1931 0xec01c80e9087a 0x1435380d7001a 0x36e017800900a2) (w 0x12841b983431369 0xfcc26a82fb061e 0x10f41d887730922 0x2f8c45787bf031a)))))) (q (q (q (q (q (w 0x190c20d81870c92 0x94053884f11ce 0x3401d803901b6 0xbc10586a701ae) (w 0x140c186350ab2 0x212a002c00900a2 0x42c01f86a704aa 0x2400288350fee)) (q (w 0xa64042823a800b 0x110c43f4009800a 0x2840c58008805f 0x592002c0050532) (w 0x3d41fe400987ca 0x3640b9839509ae 0x3a602d814a81b7 0xf341da832f1a21))) (q (q (w 0x1fc1d880e90552 0x21e422186a31112 0x1f0417d82ff039a 0x190c2088649083e) (w 0x156431a883b1102 0x1401d847500a2 0x135c03d808281e3 0x2452041c1730872)) (q (w 0xbc07484d5015a 0x1a8c22188890762 0x1f0417f81cd10f2 0x190c2088649083e) (w 0x18d407880831102 0xec23a80510ab2 0x131c0314083800a 0x3e405a80c3098a)))) (q (q (q (w 0xe6400e827507ee 0x22241dc89fb01ca 0x121c45a83a70d46 0x2dc052843f0cd2) (w 0x10fc4ab80050106 0x4d419c40838106 0x64c1d086f30066 0x2a44fc40ad839e)) (q (w 0x1b4449180c907b6 0x125a061c7cb0f82 0x4d40618a350c82 0x2b443c83b10066) (w 0x220431a88770fc2 0x109c35188890e5a 0x18b41ca40ad8ab2 0x2a418f83b50816))) (q (q (w 0x1f04065895f03be 0x8c0c986f30e92 0x3960b984270c6a 0x10dc26a807f0159) (w 0x1f8407288790762 0x1cb4440817310ee 0x2442ac86a31112 0x131422540ad88ea)) (q (w 0xee400e83b907d2 0x121c23d836b074e 0x3c60ae836a81cb 0x70407840f58552) (w 0xfa4082821b03ae 0xe9c16780f481e3 0x3d600e83eb075a 0xdaa07ec6350881))))) (q (q (q (q (w 0x3d41d683a70756 0x13dc07880fd003a 0xad444080e510f2 0x20c3fe80ad0076) (w 0xdaa089c00500a2 0xd3a08ac44b0e6e 0xee41da830f065e 0x4140878073022a)) (q (w 0xec444a84d50252 0x7340728113087a 0x190c20d86490f82 0xec2ac86351102) (w 0x1404187fd015a 0xe52039c2b500a2 0x43a072c3a70772 0x4ac0a5c4d700f6))) (q (q (w 0x3941b583ad08f6 0x10141e284310fda 0x2bd422f40e582e6 0x60c2d08b4509fe) (w 0x11b43f088790226 0x19243e089af00e6 0x394440841b0c86 0x14056803b056a)) (q (w 0x18d42ac80830ffa 0x5741c6411380a2 0x4541dc836b061e 0x4a4087810500da) (w 0x1352036c8950762 0xbe45ae806d087a 0xec444a813516da 0x1f0436889af0226)))) (q (q (q (w 0x11dc23686490f96 0x1cc321841b08ca 0x1f8415a80e51102 0x2b401d85590c6a) (w 0x14400280830ffa 0x12c033807080e7 0x1adc36b87a9004e 0x2d1427f8af5000e)) (q (w 0x1c5c4d7871f0362 0x150c3e587c10f8e 0x190c20886490b9e 0x166c0c185590c6a) (w 0x96c16782d8800f 0xf9c48a827110f2 0x36c1fe820d0402 0x22040b98439072a))) (q (q (w 0x21dc3f080bf000e 0x22241be80d501b2 0xe8c2f74007804a 0x1c7c0c28b0f0856) (w 0x1f043e386d1135e 0x1cb451a846b0f96 0x150c0fd86350c86 0x24452b83050b36)) (q (w 0x12e21381830ab2 0x1024106812d0295 0xca421b83fd07ce 0x12c4408173072a) (w 0x109c0fd854310f2 0x36443b8007017a 0xdf42cd80d50306 0x9a003c0251112))))))))) (q (q (q (q (q (q (q (q (w 0xdc0da84170d66 0x74c0e881b10c92 0x1c6c38b87c114fa 0x190c27f8791135e) (w 0x2dc158888105f6 0x18d443b87e1017e 0x166c06a81830ab2 0x1224012888906fa)) (q (w 0xec45d86df04f2 0x129a013c0d9000e 0x188c18483250e76 0x13fc1ba8af50366) (w 0x7444498acd168a 0x1c6c38b89af14fa 0x1efc3e587c10ee6 0x190c20d81870c92))) (q (q (w 0x21dc3f088810dd6 0x166c0c185590c6a 0x7ac242403780a2 0x5cc1cd843102f6) (w 0x1b7c01380bd006e 0x1e5c24488bb04f2 0xdf406a80070076 0x222c06c80251112)) (q (w 0x1e028800500e6 0x18c1e6849d0769 0x1314263821b0552 0x7f4154402787d2) (w 0x741f583ad059e 0x30545f24037876a 0xf34154404b832e 0x18e1d880e903c2)))) (q (q (q (w 0xdc031804b10f1 0x22043518889004e 0x30544db40278076 0x130c43c8037032e) (w 0xa6400080270886 0x1a8c4448411077e 0x93c01d84751102 0x281405489628003)) (q (w 0xbfc1eb87670ee6 0x10441df86430c6a 0x2452013c4a11102 0x21e41d8802f008e) (w 0xbe1f48105004e 0xec448a82150249 0x135426b807b0742 0x22240288635005e))) (q (q (w 0xaa40ae8108805f 0x4142648473076a 0x574245404787d2 0xed401b801d0382) (w 0x26dc0ce8524806f 0x11c01b84e10642 0xf5c3b387730f26 0xbc221887905fe)) (q (w 0x19a414c86350002 0x222420883bf0c86 0xec23a88810d46 0x15640028007049e) (w 0x8fc125400180a2 0x281443c80a90492 0x190c25083e9004e 0xe22013c8810822))))) (q (q (q (q (w 0x168417f8c430c3a 0xde1e6803c805f 0x110c013403d83c2 0x1dd40178879007a) (w 0x2224000828d039a 0x22041df84110d46 0xa6412780510ab2 0x1401d8475000e)) (q (w 0x9e21c8cbe8003 0x9c0008ab31115 0x9dc003824f0532 0x842000c0070532) (w 0xd544c584930706 0x2003c3b50ad2 0x11f401440278d4e 0x36436a867b0cfa))) (q (q (w 0x5e41cc4029915e 0x1c4404680950a2e 0x26bc3f882ff081e 0x19243e08923068e) (w 0x10441df863d0c86 0x41426a402f8ab2 0xd72005c00b0452 0x104432183cd04b6)) (q (w 0x2e00582a8807b 0x1e00c80e7000d 0x82c5f181b1031a 0x3a401e800b0306) (w 0xbc45784430762 0x104432487cb0e2e 0x156431e88e70c86 0x784196400b80a2)))) (q (q (q (w 0x5cc1e683b51522 0x18b4504402f8872 0x5cc21c802f072a 0x1ab400d80110016) (w 0xec0008005004e 0x35a005c00104a6 0x34005802f8d4e 0x9dc005c0010076)) (q (w 0xf62b48534801b 0x174a023c5cd04e9 0x27c435c404b8aee 0x1b2031c0230832) (w 0x3d2033c1050ab6 0x17c1db8115020a 0x1352036c2cd059e 0xec403387ed116a))) (q (q (w 0x1cdc0874067887a 0xfa4078848706fe 0x141fb83eb0956 0x240c036800d0016) (w 0x2c00085cb0d5a 0x19c014406d804e 0x239c03683b901fa 0x172c356890301ca)) (q (w 0x40058253000a 0xa6028800d004e 0xec438b80070361 0x22bc3e5818d087a) (w 0x106c0c3864917c6 0x240c07288e70c86 0x60c2ac863501ae 0x5dc39c400780a2)))))) (q (q (q (q (q (w 0x26bc5b6837509fe 0x1f2c3e086d10e36 0x190c20d86490f7e 0x18d409f88e5010e) (w 0xa1c10581830ab2 0x77424240678fde 0x21c42c680670862 0x9424482fd0f2e)) (q (w 0x1ab4105800701b2 0x1441e8825301ae 0x2c00680270052 0x98c000c0050002) (w 0x21243568834800b 0x4002884b004a 0x161b282108003 0xa8a003c3b50139))) (q (q (w 0x1ac151400b853a 0xdfa013c001001b 0xf9c1fb4029890e 0x2aec15d4067874e) (w 0x1b6162800080d7 0x1d400880a51261 0x7c405a805f054e 0x97417781a1187a)) (q (w 0x40b1806d0d46 0xfa42fd84d880db 0x1e0a038c2a704c2 0x137426b83b102e6) (w 0x1bec1e94073881a 0xfa41f583b50bf6 0x201203ac2ef1186 0xf4c2658475028a)))) (q (q (q (w 0x5940cc83eb0c5a 0x1d446480ef079a 0xa7413c87fb0c9e 0x96415180650342) (w 0x1fdc16286a3101e 0x9c000805100da 0x240c030807080db 0xb1412e82ef0266)) (q (w 0x9c03680d702c6 0x2b42036c00100a2 0x25aa038c37b0762 0x26bc5ae862304b2) (w 0x19243df87c10ee6 0x18d4472841b0c86 0x203ac2570ab2 0xe9c00240838cce))) (q (q (w 0xf3425286050792 0xf4c23280731192 0xec4141864f000e 0x106c0a880d310da) (w 0x20c1f488c3081a 0x1a8c250817300ea 0x9c0288001058a 0x14ea002c06d017e)) (q (w 0x15a4315832b0f2a 0x150c04583b502fa 0x5cc03a88c3000a 0x95c2d084a107d2) (w 0x14400082c50d46 0xbba002c06d004e 0x9640d0871715e6 0x19241e787cb1192))))) (q (q (q (q (w 0x18d420d86430a86 0x1e12b81830ab2 0x54446c84870221 0x1d6568840d084e) (w 0x440d085310735 0x1c47280750a86 0xfac35182570b42 0x12fc1d383ad058a)) (q (w 0x5440388032800f 0x23242a18073081a 0xe9c00383cd076a 0x141f584bf075a) (w 0x412b86a3058a 0x9c2d0806d017e 0xfc151400580a2 0x115a002c001000a))) (q (q (w 0x136421b843108ca 0x1e2f783a10066 0xfe206811102a1 0x61c42b86230125) (w 0x60c107859b1126 0x1f2c38b87bf0ee6 0x106c32487c1135e 0x18d4321855904ae)) (q (w 0x281427b88da80e3 0x92417780a90996 0x240c03088c304b2 0x1efc3b982c500e2) (w 0x239c20d86430c92 0x425083e902e6 0x1442ac889b0c6a 0x1b4002884b04ae)))) (q (q (q (w 0x121c46d4071804e 0xfe58e8427007e 0x22bc46d89af0979 0x1c21b84310f66) (w 0x1442cd820f0ab2 0x190c11b8be2800f 0x232408e800711ce 0x83c2cd8223079e)) (q (w 0x60c12b85590c6a 0xb141f585cd1096 0xeb41d3803f163a 0x1c40288027097e) (w 0x1e000806d000a 0x1841e683ab07b9 0xe9c58e80071206 0xb1425f83eb075a))) (q (q (w 0x144002802700e2 0x54c3a940058002 0x2003c2eb05d2 0x1c1fb402784b2) (w 0x1400082c501b2 0x14000829f004e 0x2002c1810003 0x19ea002c0050d5e)) (q (w 0x36444482c70d62 0x8e4002400795f2 0xc1c49b40278ffa 0xf5c1a381b5036e) (w 0x185430c826704d2 0x1c9c3b787c10c92 0x18d43c3878f135e 0xed411a403f8502))))))) (q (q (q (q (q (q (w 0x192430d8641007e 0xfe31a89af0f82 0x9e3fe82ad004d 0x740988b851259) (w 0x1b606c806709e2 0x1c61da856916dd 0x9e00086af004d 0x2222039c6ab0001)) (q (w 0x403986af006a 0x11440d54073800a 0x19f42c68b130a86 0x1d644480d90cf6) (w 0x1f2c67d870101fd 0x50432085030f7e 0x741f1836a8107 0x20c1da898f00e2))) (q (q (w 0x9e436f803f03aa 0x21e4440830500ea 0x2b3c0d3846f14ae 0x18d406c80070122) (w 0x1f840c1842d0ab2 0x2c4a01fc88910ee 0x140a038c67b172a 0xf8c44086430146)) (q (w 0x150c1e383b5003a 0x18d406c858d1626 0x22240c1842d0ab2 0x61a03ac03f0076) (w 0x24dc39c81010396 0x20c67d8701011e 0x140c2d187bf0f96 0x1b4320854306e6)))) (q (q (q (w 0x1194510856f0772 0x9e436f80750cf2 0xec003814100e2 0x1f8443b8889007e) (w 0x10b42ac863501b2 0x1cc35586af0306 0x14401380bf0532 0x2002c0050002)) (q (w 0x3e2002c00501f6 0x1ac02f4027808e 0x9741628c8d02fe 0x12ea023c3cd007f) (w 0x17e1f5805b075a 0x2035c14f0009 0x17a036c06b02b2 0xfc02383f71a56))) (q (q (w 0x1aac3528903058a 0xfe002800100d6 0x1ce2023c09108cd 0x33ec02382c501ee) (w 0x1efc0c183730c6a 0x1c5c2a185950b46 0x1b445b687c11246 0x10b432083370f96)) (q (w 0x21ca023c2570282 0x204444d80470cce 0x1a9415e800b0fe2 0x14401f806b00da) (w 0x7ca005c0050002 0x15a412086010752 0x47c002403f876a 0x190c1ef88e6808f))))) (q (q (q (q (w 0x2cc164833707d6 0x15a413f82031186 0xed406e85590c6a 0xa8c002405f84ae) (w 0x2a45bf876a80d7 0x9640d08249031a 0x1c614e8141058a 0x17c457802300d6)) (q (w 0x421680510306 0x374023881104ae 0x17e036800b000a 0x22bc01180710545) (w 0x95c02f858d007e 0x3740238811085a 0x60c00580050002 0x240a005c05100da))) (q (q (w 0x1a94002800b029e 0x600086ab0002 0x12005c45108fd 0x1a74000c001001a) (w 0xfe34b8000800b 0x2fca023c09b037d 0x239c68c8439128a 0xd3202fc0d7004a)) (q (w 0x1e4c02f8cef0d0a 0x138466787870ee6 0x22bc028884b0002 0x1d34584406b804a) (w 0x1a1c12587dd0152 0x101c30285cd0a56 0xabc25083ff040e 0x8941fa846309b2)))) (q (q (q (w 0x17c02b8055076e 0x11240c1806b1242 0x18fc02880611096 0x21cc328825f02c6) (w 0x1a7c24c80d70b3a 0x17e0008005004a 0x18422483190561 0x17c01d843f0052)) (q (w 0x126402880d702c6 0xa600280010d3e 0x194406081950b1d 0x168c33381f710e6) (w 0x1fc434f84990446 0x248c3df81831136 0x26bc5a2842718be 0x431f8a350f82))) (q (q (w 0x18d401480bf096a 0x9442580510ab2 0xa3c124405f800a 0x2a42c6825904da) (w 0x12841df8b090126 0xc742b4887b11ce 0x18444d83310762 0x1dcc0c1869f0932)) (q (w 0x1f0462f89af0f7e 0x12d4000863f146a 0x944258559017e 0xa42138051000a) (w 0xe743b0405f80be 0xf542d183a509ca 0x78c2e7833f0a02 0x17c457802305fe)))))) (q (q (q (q (q (w 0x248c4d78721003e 0x1f2c3e087c90e2e 0x18fc31a8427146a 0x12d444d87f10002) (w 0x15640c18029017e 0x14400280251096 0x144030838e803f 0x1a7c24c801f0076)) (q (w 0x239a02fc0050002 0x180c0bd85cd06ce 0x61c2c682fb0406 0x22bc2b6822306e6) (w 0x18d4270805f02a2 0x2fc25a80610c7e 0x9442581830052 0x126400f803b00a2))) (q (q (w 0x17e00280010d3e 0x63412c89330219 0x8c3e58717035a 0xadc0a888af0c92) (w 0x156400f803b00be 0x18442584b50306 0x12640128029017e 0x14431a80050d3e)) (q (w 0x1de200fc0010c7e 0x283456886810c5a 0x1224429829f00f2 0x126400f80111206) (w 0x7e00280010d3e 0x7a014c43d01d5 0x434d80010d2e 0x1461f78848803f)))) (q (q (q (w 0x22b202fc01f0521 0x1a6c24c406182da 0x17c000869f00d7 0x22e202fc0010d2e) (w 0xfc035406d81e6 0x4201fc0010d3e 0x1a6c000406b8d36 0x40d180108003)) (q (w 0x601f805f003e 0x7e0cc85df0079 0x201ec09b0131 0x1627a8001800a) (w 0x62405380850479 0x134000403f8002 0x11ec1e386e4809b 0x259202fc3ad020a))) (q (q (w 0x13b42b280430956 0x9bc00040718002 0x1d6199800080e7 0x203cc3ad0111) (w 0xc4400040838626 0x21e2da8000810b 0x2044c4ef0001 0x1474000408b8a0e)) (q (w 0x23e2888000811b 0x2049c5130001 0x76400040958b82 0x26e2db80008133) (w 0x204ec0050619 0x143c00040a38ad6 0x2b62d78000814b 0x2059c5a90001))))) (q (q (q (q (w 0x1df400040b58a36 0x16002830a816f 0x205eca410001 0x2d8400040bf914e) (w 0x34e11380008183 0x206acc410001 0xc5400040d9892a 0x37608c800081b7)) (q (w 0x2073c6650001 0x159400040e98a2a 0x3be480800081d7 0x2078c5670001) (w 0x200c00040f389da 0x3de0cd800081eb 0x207dca250001 0x1d7c00040fd8596))) (q (q (w 0x406373800081ff 0x2084c6e90001 0x2194000410d822e 0x31e0638000821f) (w 0x2088c7d70001 0x87c000411398ba 0x45e2d88000822b 0x208cc3410001)) (q (w 0x62400041258f36 0x4ae37c80008253 0x2096c3490001 0x8c400041318566) (w 0x5160a380008283 0x2021c0430001 0x1f3c0004147921a 0x52e2438c108003)))) (q (q (q (w 0x19c35180db15a2 0x92403886a500f2 0x53634b82c504b2 0x20c06381e501a9) (w 0x1b4c54340c781e6 0x8944a8414f81e6 0x53c0cc88c913aa 0x1a7407580310092)) (q (w 0x1720a7c259022a 0x10c063814f0d3a 0x8bc12c80f301d6 0x17634d89028087) (w 0x36c0a540438086 0x1aac0338079163a 0xb1403889030492 0x10e0a682590086))) (q (q (w 0x36c1b580990169 0xfc41d380da80cf 0xe9c2ad4099828e 0xf240a38099018f) (w 0x27c07986a500be 0x1c464c40998d2e 0x10c04c888b0716 0x21245c9836c8087)) (q (w 0x8c66640719726 0x13204ccaa90ac6 0x2b41b5404d8daa 0x3b608680ec81b7) (w 0x14cc0a083e30655 0x4642558161003a 0x3cc48183b501d6 0x4341e481468233)))))))) (q (q (q (q (q (q (w 0x54404c40438086 0x52e17982f5111e 0x7ca0a6c10f03dd 0xed413f80dd044a) (w 0x4461e58110829f 0x63a0a9c45302cd 0x12aa0acc0f3076a 0x56407983b50212)) (q (w 0x37407e80e08213 0xed407581090762 0x43404a80c481bb 0x31608682d4812b) (w 0x3860868b510225 0xeb408282db0245 0x42e08587f68247 0x40a022c1290089))) (q (q (w 0x10c02381598d2e 0xb442218ca082bb 0x2c40cc824901c6 0x1a7c0c080d1127a) (w 0x2844fd829d052a 0x40a068c15d04b6 0x38e02380430d4a 0x3740aec6a30021)) (q (w 0x11c071810301bb 0x372071c04301a2 0x10c06880dd8d4a 0x3ac357810882c3) (w 0x55413986ad0022 0xa740b0888b04d6 0x38c12d80a113f6 0x22fa050c04301a2)))) (q (q (q (w 0x2c7412080410176 0x7c05e80fd13aa 0x1a6c008828b0762 0x1cc4078804301e6) (w 0x7e34b869d04b2 0x21cc15781c91255 0x9b40b5824904f2 0x32c00883930152)) (q (w 0x3c102820f084a 0x2b2c39386d100d2 0x8c3df87cb0f82 0x7c45781a51552) (w 0x109c04882570d3a 0x226c408884b0c6e 0x45434b88db0fe2 0x56431f804304b2))) (q (q (w 0x10c06e401f8086 0xb9a020c0a1003e 0x83c473877f0c86 0x4455580810236) (w 0x10c46d8637029e 0x91c0c68249022a 0x2322034c2c504b2 0x80c10782ef0232)) (q (w 0x32c37b86cd035e 0x1a445785630046 0x9240c681990152 0x109c0488257048e) (w 0x212c12c8115058a 0x10446d81031022 0x7e0508043003e 0x24840af805504e5))))) (q (q (q (q (w 0x182402c81408083 0x8cc058835f00ee 0x4407582250002 0x3cc5f680410266) (w 0x6490815f0086 0x60008697023d 0x9ec07c4041875e 0x15612d80b1133e)) (q (w 0x10402a8129118d 0x6050801f0002 0xa4c086814d058d 0x40968221005a) (w 0x7e149823b0086 0x38433c40418002 0x51c02180f302a6 0x10400080f5021a))) (q (q (w 0x16607080e880ab 0x5cc21b82430811 0x55c0778329033e 0x157c21d863f0c86) (w 0xa6408584270122 0x10c01d810d0442 0x1a4221896680d3 0x15400d805905f6)) (q (w 0x10c07980f10082 0x4340a383bd025a 0x10740e140418002 0x18dc11082990216) (w 0x2ae422240558076 0x7c02a80f30c42 0x4340a383bd0082 0x25c0218001025a)))) (q (q (q (w 0x4340a383bd00aa 0x10400f8043025a 0x1ec1dd40558002 0x44405d844709aa) (w 0x9404a86790226 0x3cc021810d0082 0x55a034c0550002 0x83439683e7072a)) (q (w 0x24434d806908ca 0xec1108299005a 0x6c00f810d025a 0x15401280710086) (w 0xb4200dc0410002 0x2c40cc82491942 0x267c4638233127a 0x130c00e401f84b6))) (q (q (w 0x24f431086790a56 0x96c4cf8233014a 0xc5c02c88c7021a 0x267c14b801f012a) (w 0x10402a801b04b6 0x10c0798001025a 0x6e044836a8003 0xbba00fc0850719)) (q (w 0x15c02d81f102d2 0xb1412380011576 0x262402382590d3a 0x10e07b80418002) (w 0x156000874f0249 0x15404d80b306d5 0x4416280790342 0x10c34b86a30082)))))) (w 0x7e42288a7280af 0x11241d880a314ce 0x1660208443008e 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,102),(1,8892398118149148360800),(2,53839737680046274165623375239083008025),(3,9334917261702237519900),(4,137454725488766),(5,75566719217033527541350503),(6,12953042988),(7,126033652970105136648265733),(8,16107864176),(11,13208400238713586335751),(13,15235498188),(14,137454927200382),(15,8707854109071898124428),(16,693273021061321329719944314897),(18,16980516960),(19,76169411036695548729335837),(20,117111478026268),(21,72846525383877827868221536),(22,14227611673),(23,83569326694424),(25,999917878492004448),(26,16980516908),(27,132506050748542),(28,121510329843740),(29,1736788),(30,990895284665188380),(31,14294548508),(32,1581153),(33,14295834817),(34,360476),(35,1581084),(36,112159648751645),(37,13503584177088541081643),(38,16980287532),(39,12953264172),(40,68177237901352),(41,1823983139865886726),(42,8892393603553935286368),(43,13490462845),(44,76171218921238801220640921),(46,138554572267644),(47,1017933926604193888),(48,900788102712000584),(49,402940849268156479434927390813846646292505),(50,1581243),(51,8634094159872918847532),(53,16107864191),(54,9224218816399864365084),(57,14295719980),(58,14295834777),(60,120409476284512),(62,972894631594926176),(63,132507057758304),(65,14295834821),(67,16980517101),(69,15638225061),(70,129757942939812),(71,15637979301),(73,15906414757),(74,16980222048),(76,2393611561919072889695516756353049),(77,16175177933),(78,1459212463857246212),(81,16175145161),(83,14295408668),(86,16980484331),(87,12544348967910376710169),(89,16175177963),(90,129757540286628),(91,16779141330),(92,1085473625417850983),(95,16980517084),(96,487338852667256153530434728885080683782152),(97,4203992676558365147022449703658708817940783124),(98,16979329052),(99,9261260940380906438752),(105,132506722009132),(106,132507057733756),(107,83571205996568),(108,130300450308140),(109,139104127500492),(111,8117553798962057125984),(114,596752086557535328919582670877),(115,1130524467044769940),(118,139102516682848),(125,132506923630788),(127,120410819076192),(128,16980517057),(129,1135023667216056444),(130,122610244370528),(131,16980123744),(134,2072827),(135,16980467900),(138,12953518124),(139,15772188716),(142,999917878290677856),(145,8080579233923025846368),(146,1085497266058690656),(147,128657693253728),(148,1351724),(149,68177237663808),(151,931007076444565705526459670569),(152,139104194748586),(156,12618036868861838114889),(157,14610114065644726198278),(160,130306758639728),(161,1022569908321459731210250272790),(162,132505446981728),(164,869295894964732030),(165,60450644934787248362430489),(168,13422501913),(171,963886881375977558),(173,88520417607708),(174,16107864189),(177,106113677860960),(181,1085473625619234912),(183,3449113),(184,89464347826477860678557704),(185,122609975935072),(186,35666890729827963559452697),(192,138551350796352),(207,1126018117094326368),(208,12953567398),(211,31435650370190558779121689),(220,8597182655677521379431),(222,102266259726381),(225,954873085051469896),(226,3514649),(227,13208332681419566948390),(237,1080961229026099245),(239,13872474017616106029081),(243,864788446912315437),(246,130870905910181530754719785),(251,132504103944220),(260,792301272401087145672169562144),(268,132504037089344),(272,16979787800),(279,14295769116),(296,596758434229875671898508238944),(310,132504104697952),(314,15973441662),(322,954873082366599253),(324,1135009365041324077),(329,16980090908),(330,12685107228),(332,12886147129),(336,732891939128577147048250646536),(337,12953550974),(338,94905178138068790072827933),(341,95668316930076),(351,12544348970109601751060),(352,4888640140543256971292325570207840),(354,12953575550),(358,12819226750),(359,12819095678),(366,15495773987504701005869),(401,59485062437015105915108400262820184068),(406,13423403111),(407,14362927207),(413,812120101642940573180854738952),(422,108202919603130170765549609),(427,19948973277235043740205060),(428,31243388898249398576439792125250381001851279171669),(429,1463728159052103746),(432,1032479775680763189848315240468),(437,15705260236),(440,102762974708232082422341652),(456,3800475185030400884740),(457,1783450743219552262),(459,1765436344710070278),(461,968391031161602144),(467,16846250110),(469,132505178579040),(470,16846119038),(472,132505178546272),(475,132505178087520),(476,132507192090750),(486,132507191599230),(492,12544200349672429617172),(496,292185284921710918889868861460),(501,130856783429758),(521,139103053717532),(522,121510732496924),(528,121509792972828),(530,693272114366956623696268304404),(532,1769972933713297474),(539,119311441666144),(541,292185284589669533260483854356),(542,119311307448416),(545,119310501748832),(551,8377477000597060416286307802914836),(556,8191340771404375916572),(557,70730314890226664668135452),(569,6937136263739480949524884024270912),(573,121510733455456),(576,137451705188447),(577,137447410098271),(579,121510330736736),(583,75566719217032421788409952),(588,864759305693036608),(593,120960574849172),(594,137454926962814),(597,16845996158),(600,7969961828124573556832),(602,1085451079522918425),(604,106115691053182),(611,122610378874976),(613,122610110439520),(614,122609573568608),(619,999920078052130912),(620,999920077515260000),(659,277327586008310771481005129734),(756,1080995317913337959),(865,1842008533760000004),(871,3449129),(872,3547417),(877,13872906371428751179801),(895,732891937394506636878170759173),(907,3547433),(910,3481959),(912,3514697),(915,3383611),(918,3837337146331765342228),(922,3547457),(925,3252549),(926,3006789),(930,841874792916708181866770505748),(933,3449161),(953,3383639),(959,12953354388),(961,117661167190105),(969,3383655),(971,1139548160517644384),(972,35667591683584768331816985),(1057,72845787460067835063435360),(1059,13422633063),(1063,990910129816895584),(1097,732894659248524229666949767173),(1109,12953575568),(1119,596754202436073183732005273696),(1121,132504104607902),(1169,3416405),(1171,999919528229519510),(1173,1787965338231554052),(1180,14429913191),(1190,1135024762164011111),(1192,72844274606351017906864224),(1196,89467041551042968243478536),(1204,3449209),(1220,1253479),(1233,102762974703728481855021076),(1234,1531271707766587412),(1273,1053962173263904832),(1283,120960574963908),(1286,139104999932097),(1296,9335106465120168443968),(1304,1693410090444988472),(1306,13872483025365921890329),(1314,103367511405016791560798230),(1337,9298154428528259072029),(1364,113643380997842478062567465),(1373,11678310503),(1380,693292062196459156729611100180),(1412,1540282755446382614),(1415,693273020434064475570141560849),(1422,1135035763589218428),(1459,1022435876964696212),(1462,693273020434064477219677478917),(1584,139104999809212),(1612,16913399873),(1615,11678236689),(1635,972878685320454294),(1653,1531274456680013844),(1661,15237474508084322050083),(1669,118209178165392),(1680,693273021577830163784214454280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478301 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x135c08e812314e5 0x58c221804702e6 0x37c06a405b8082 0x12c4461860900fe) (w 0x1a605183b1086e 0x4d4122895905dd 0x6406580cf0152 0xbec07d83510582)) (q (w 0x1a419788e71346 0x1041d880a304da 0x412c80470122 0x1b4438b892300d6) (w 0x95c36d87cb0f82 0x18dc213884b0a9a 0x2044320804311b6 0x15200cc00100ae))) (q (q (w 0xb1403c81a101aa 0x10c02080190022 0xd6c002405580ae 0xb74191843b06e2) (w 0x634449844f19f6 0x1e4c38b892310e6 0x25a403281a1041e 0x343df87cb0f82)) (q (w 0x212c12b812f058a 0x24421380550a8a 0x6402188db0c6e 0x1fc402383311022) (w 0x402b86411136 0x164034832e800b 0x400280570082 0x1403a806b001b)))) (q (q (q (w 0x2c240548cc68033 0x76c0fa83eb0942 0x248c1ac84b905de 0x4bc3df87c10ee6) (w 0x239c00884111096 0x236c02d800d0c6e 0x6403a825f009e 0x1904002844302c6)) (q (w 0x16000804100ae 0x1aa006c0a70945 0xa8c00281010086 0x2a002c005053e) (w 0x2012005c00106d2 0x82008c151050a 0x50c3f14019827a 0x4e0008013002a))) (q (q (w 0xcb43c1839b0021 0x26c30240118002 0x1b0c39f809c802b 0x94472402182e2) (w 0xe401e402591ce 0x22bc08088ac807b 0x2c1b54043800a 0xa7c506810f18c2)) (q (w 0x2e00288af021a 0x13e0008369091d 0x22ac17082e312a1 0x126024804104da) (w 0x210c04780930c11 0x10412c83ed07e2 0x541b540558efe 0x12941f583a7099a))))) (q (q (q (q (w 0x1e410e83cd0292 0x2aec12c82c50082 0x41628259048e 0x131c26583ec802b) (w 0x7c40ff814907d6 0x91c0208abb0792 0x27c0008259058a 0x17a202cc69700af)) (q (w 0x67c1f583a703fe 0x57202dc00102e6 0x16634b801500b2 0x2c72032c9890001) (w 0xac243847b04a2 0x964002805505de 0xae02080ed00b2 0x1a600082590171))) (q (q (w 0x15401584870091 0x96408a83c900d2 0xc404f8041045e 0x104076805d000a) (w 0x7b41ab402b80b2 0x1b440078425161e 0x1efc3e587c119f6 0x24431b84b50c92)) (q (w 0x21cc4258847050a 0xec021812b0fe2 0x17b408081f702d6 0x96408a800505a6) (w 0x191402c804101ae 0x41a002c0010056 0x14035400f8082 0xae02b80058056)))) (q (q (q (w 0x11ac1c8871d038d 0x33ac1b887770602 0xefc52289a50c6e 0x1d9c015803b0122) (w 0x151c19084190286 0x1fc44a6890311ce 0x2c054818d00b6 0x11c1248247001e)) (q (w 0x35c00282c5002a 0x402c804104b2 0x864002c0011312 0xf40ad806c8017) (w 0x3e05380e7052a 0xfc2005c69f0015 0x8f433f83c90126 0xa4c08680a70826))) (q (q (w 0x1434d8888802b 0x1e5a005c00b0d3e 0xd4445402b821a 0x27c09384a28063) (w 0xc8404c82fb022e 0x3940a888791102 0x222c31986a5028a 0x19043fe800b006a)) (q (w 0xd60008005106a 0xc600286a50061 0x28c0dc8ac90385 0xbec1de817301a6) (w 0x2bc1ec83db02ae 0x248c018849908ea 0x28d43e587c10da2 0xec21386370122)))))) (q (q (q (q (q (w 0x11441a854d006a 0x222432087fd0016 0x4c2018c001000a 0xee40048275037a) (w 0x222408680bf1442 0xc40c08009800a 0x3201ac0050016 0xe441a809905f6)) (q (w 0xe6c44083210c82 0x5140a88879065a 0x222c3198889006a 0x2c3fe80310012) (w 0x8f2006c0050002 0x137c04f834d004e 0x4002800b016a 0x18c406383f0804f))) (q (q (w 0x27c045805f0792 0x22040a880c1004e 0xcb41cd88350046 0x1ff40a288790016) (w 0x281a013c001000a 0x26c059836b078e 0x26417d80270006 0x1e4c390800d106a)) (q (w 0x22043df87c90642 0x54443c839b03be 0x18cc01a8145065a 0x1ff400580091116) (w 0x1401888890c82 0x1c0c040038002 0x8b449c4007800a 0x55c17d80a3011a)))) (q (q (q (w 0x5d40d383e110f2 0x21c33d88350a9a 0x244352888b021a 0x19043fe800b000e) (w 0x4001803b1112 0x41422c4007800a 0x27cc210801e8013 0xf340f3806f0012)) (q (w 0x28c09286010772 0xaaa004c0050762 0x41400e84d9079a 0x26c059836b075a) (w 0x2c1d8800900fe 0xee41d3801c8013 0x1420a845a801b 0x342c493836a803b))) (q (q (w 0x136445f83b70756 0xdc155800d003a 0x240e1832d08e6 0x153432487bf0ee6) (w 0x109c0188641106a 0xc01d86370ffa 0x14444800b000e 0x4d401940098002)) (q (w 0x55c0b984370186 0x20d42a686490e5a 0x18dc21386410762 0x11d43fe80910016) (w 0x3600080050076 0x148429281e9072d 0x32c0648335026e 0x188c214840b0152))))) (q (q (q (q (w 0xf6c2d28597077a 0x5cc00c83d9057e 0x1e4c368892306c2 0x1efc3e587c102ae) (w 0xcb42a58a310e5a 0x24423a800d0386 0x18dc00384990012 0xc4001803b084e)) (q (w 0x1ff43f088770016 0x1400088890c82 0x1aac001c0050532 0x26351888a800f) (w 0x140038003018a 0x2b4027836a801b 0x43400185ed0056 0x19a00cc00b012a))) (q (q (w 0x10f408b809f16ce 0x76094808301fe 0x1c00180190011 0x1d1433c4009800a) (w 0x13c4f9801b015a 0x1a8c445810d012a 0x28d404887c11246 0x2401d84270c6e)) (q (w 0x1ff40058007001a 0xc2a285ed0c82 0x1414c8001000a 0x4ea003c6af0007) (w 0x1a9c00140099256 0xcf41b7809c801b 0xabc03140198676 0x1cd4368871705be)))) (q (q (q (w 0x18b4241401b8002 0x18441f885210272 0xcec55482fb0c1e 0x1d443bd879d0f96) (w 0xc8442580230c82 0x22bc42788e70a96 0xa40088039001a 0x5405380070016)) (q (w 0x12c290401f8002 0xa840b88008804f 0x7c38b801b0dfe 0x152c425820b0046) (w 0x22bc3f8889b11ce 0x544278289001a 0xe401f8029001e 0x40018007014e))) (q (q (w 0x1b4469085268013 0x2643cc87cb06de 0x8c190864103be 0x9c133400f8002) (w 0x5600087270f26 0x1bc43a38b6d0031 0x14c39d87af002a 0x401183210726)) (q (w 0x3340e287288033 0x184c00c80ab054a 0x84c007860d0c1e 0x1fc41e8864105be) (w 0x22bc011854b11ce 0x9f410480110d5a 0xcb41cd807310e6 0x212c003801d0016))))))) (q (q (q (q (w 0x2409f800d009a 0x1202007c0010006 0x184405a81390c56 0x1f2c19d8aa905f6) (w 0xb5c00d87510ef6 0x152c0948641055e 0x9f435680d90046 0x239c425807310e6)) (q (w 0x34457832d0736 0x2c00e8011009a 0xc0038009027e 0x1cf400a40198002) (w 0x18343078613013a 0xcec19e8aa906de 0x1d2c4b48b6d0542 0x1cbc399816f0d9e))) (q (q (w 0x9f43568019001e 0x212c011807310e6 0x22bc473854b0642 0xcb4008839b001a) (w 0x1904005804d003a 0x2409f800707a2 0xaa007c0010006 0x51407f8c990282)) (q (w 0x1c5c5b680208023 0x1efc3e580130da2 0x2643cc864906de 0x8c2a686410296) (w 0x327a009c0010642 0x93429382cd059e 0x484054818d0322 0xfec00b81c706de)))) (q (q (q (w 0x1e7419d833d0272 0x184400d87510ef6 0x9419080130c1e 0xcb4030839b0046) (w 0x1442a6820b0022 0xf44320800b0d5a 0x3c143813f000e 0x400680030012)) (q (w 0xdac25580b68003 0x2600583c500fa 0x43404a80db0f2d 0x106c07f800911ce) (w 0x34000840d02a2 0x1c0174001800e 0x40a000c0030002 0xc016800d0442))) (w 0x1414c80050002 0xca 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h60 h64 h73 h84 h90 h91 h122 h123
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2478301 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3949,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u71 Z1175 71),Z2214,(R Z2906 u128 128)⟩,⟨⟨(R u73 (R u65 Z415 65) 73),Z4071,(R u73 (R u65 Z415 65) 73),(R u73 (R u65 Z415 65) 73)⟩,Z1508,Z2361,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z676,Z4161,Z676,Z676⟩,Z1727,Z2565,Z3458⟩,⟨Z876,(R u101 Z1936 101),(R u101 Z2736 101),Z3746⟩⟩,⟨⟨⟨Z159,Z3971,Z159,Z159⟩,Z1223,Z2236,(R u57 Z2925 57)⟩,⟨⟨(R u90 Z478 90),Z4104,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1540,Z2382,(R u64 Z3274 64)⟩,⟨(R u7 Z723 7),Z1773,Z2615,Z3543⟩,⟨Z976,Z2011,Z2771,Z3810⟩⟩,⟨⟨⟨Z289,(R Z3991 u84 84),Z289,Z289⟩,(R u91 Z1373 91),Z2264,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z547,Z4121,Z547,Z547⟩,(R u91 Z1584 91),Z2435,Z3324⟩,⟨Z771,Z1845,Z2650,Z3644⟩,⟨(R (R Z1075 u69 69) u81 81),(R u57 Z2070 57),Z2796,Z3859⟩⟩,⟨⟨⟨Z334,Z4013,Z334,Z334⟩,Z1459,(R u101 Z2322 101),(R u121 Z3143 121)⟩,⟨⟨Z593,Z4141,Z593,Z593⟩,Z1634,(R u57 Z2490 57),Z3382⟩,⟨Z802,(R u101 Z1891 101),Z2666,Z3690⟩,⟨(R u7 Z1132 7),Z2143,Z2841,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3953,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1187,(R Z2221 u123 123),(R Z2911 u128 128)⟩,⟨⟨(R u73 (R u65 Z428 65) 73),Z4075,(R u73 (R u65 Z428 65) 73),(R u73 (R u65 Z428 65) 73)⟩,Z1515,Z2367,Z3251⟩,⟨Z697,Z1734,Z2573,Z3501⟩,⟨(R u90 Z908 90),(R u101 Z1940 101),(R u101 Z2745 101),Z3776⟩⟩,⟨⟨⟨Z164,Z3975,Z164,Z164⟩,(R Z1231 u84 84),(R u60 Z2240 60),(R u57 Z2929 57)⟩,⟨⟨Z493,Z4108,Z493,Z493⟩,(R u90 Z1544 90),Z2409,(R u64 Z3278 64)⟩,⟨(R u71 Z740 71),Z1799,Z2624,Z3595⟩,⟨Z992,Z2049,Z2780,Z3820⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z3995 u84 84),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R (R u91 (R Z1390 u89 89) 91) u123 123),(R Z2274 u124 124),(R u60 Z3076 60)⟩,⟨⟨Z569,Z4128,Z569,Z569⟩,Z1589,Z2466,Z3331⟩,⟨Z777,Z1852,Z2654,Z3653⟩,⟨Z1089,(R u121 (R u73 Z2100 73) 121),Z2802,Z3863⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4054,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1470,Z2335,Z3158⟩,⟨⟨Z598,Z4146,Z598,Z598⟩,(R Z1654 u128 128),(R u57 Z2503 57),Z3388⟩,⟨Z806,(R u101 Z1901 101),Z2679,Z3708⟩,⟨(R u7 Z1148 7),(R Z2164 u122 122),Z2855,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3958,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1197,(R u60 Z2226 60),(R u57 Z2917 57)⟩,⟨⟨Z453,Z4082,Z453,Z453⟩,Z1530,Z2371,(R (R Z3259 u123 123) u128 128)⟩,⟨Z702,Z1750,Z2583,Z3510⟩,⟨Z924,(R u37 (R u7 Z1962 7) 37),Z2757,Z3783⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u84 84),(R Z3980 u84 84),(R (R (R Z191 u66 66) u67 67) u84 84),(R (R (R Z191 u66 66) u67 67) u84 84)⟩,(R u90 Z1328 90),Z2250,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123)⟩,⟨⟨(R u91 (R u73 Z522 73) 91),Z4113,(R u91 (R u73 Z522 73) 91),(R u91 (R u73 Z522 73) 91)⟩,Z1555,Z2415,(R u64 Z3284 64)⟩,⟨(R u71 Z751 71),Z1818,Z2639,Z3615⟩,⟨Z996,Z2054,Z2786,Z3825⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4002,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1411,(R u101 Z2304 101),(R u57 Z3118 57)⟩,⟨⟨Z573,Z4132,Z573,Z573⟩,Z1603,Z2476,Z3339⟩,⟨Z791,Z1867,(R u60 Z2658 60),Z3660⟩,⟨Z1098,Z2117,Z2824,Z3873⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4061,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1475,Z2346,Z3192⟩,⟨⟨(R u73 Z626 73),Z4151,(R u73 Z626 73),(R u73 Z626 73)⟩,(R Z1658 u128 128),(R u121 Z2525 121),Z3432⟩,⟨(R u1 Z814 1),(R u37 Z1910 37),(R u37 Z2703 37),Z3715⟩,⟨(R u71 Z1161 71),(R Z2168 u122 122),Z2886,Z3935⟩⟩⟩,⟨⟨⟨⟨Z141,Z3964,Z141,Z141⟩,Z1210,Z2232,(R u57 Z2921 57)⟩,⟨⟨(R u73 Z470 73),Z4095,(R u73 Z470 73),(R u73 Z470 73)⟩,Z1535,Z2375,(R u64 Z3266 64)⟩,⟨(R u7 Z713 7),(R (R Z1761 u66 66) u97 97),(R Z2591 u122 122),Z3517⟩,⟨(R u91 Z961 91),(R u101 (R u71 Z1988 71) 101),Z2765,Z3789⟩⟩,⟨⟨⟨Z267,(R Z3987 u84 84),Z267,Z267⟩,(R (R u90 (R Z1337 u89 89) 90) u122 122),Z2256,(R u57 Z2951 57)⟩,⟨⟨(R u91 (R u73 Z531 73) 91),Z4117,(R u91 (R u73 Z531 73) 91),(R u91 (R u73 Z531 73) 91)⟩,(R u91 Z1580 91),Z2427,Z3320⟩,⟨Z761,Z1839,(R Z2645 u123 123),Z3632⟩,⟨Z1038,Z2059,Z2792,Z3833⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4008,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u91 (R u90 Z1421 90) 91),(R u101 Z2313 101),(R u121 Z3136 121)⟩,⟨⟨Z585,Z4136,Z585,Z585⟩,(R u64 Z1616 64),(R Z2485 u128 128),Z3353⟩,⟨Z798,(R u37 Z1879 37),(R u60 Z2662 60),Z3666⟩,⟨Z1120,Z2139,Z2834,Z3877⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4067,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1500,Z2353,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z652,Z4156,Z652,Z652⟩,(R u37 (R u1 Z1678 1) 37),Z2560,Z3437⟩,⟨Z864,(R u101 Z1932 101),Z2722,Z3722⟩,⟨(R u71 Z1169 71),Z2193,Z2892,Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z3950,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,Z1182,(R Z2217 u123 123),(R Z2907 u128 128)⟩,⟨⟨(R u73 (R u65 Z418 65) 73),Z4072,(R u73 (R u65 Z418 65) 73),(R u73 (R u65 Z418 65) 73)⟩,Z1509,Z2362,Z3211⟩,⟨⟨Z677,Z4163,Z677,Z677⟩,Z1728,Z2567,Z3477⟩,⟨Z877,(R u101 Z1937 101),(R u101 Z2738 101),Z3756⟩⟩,⟨⟨⟨Z161,Z3972,Z161,Z161⟩,Z1224,(R u60 Z2237 60),(R u57 Z2926 57)⟩,⟨⟨Z479,Z4105,Z479,Z479⟩,Z1541,Z2385,(R u64 (R u60 Z3275 60) 64)⟩,⟨(R u7 Z725 7),Z1787,Z2616,Z3546⟩,⟨Z977,Z2033,Z2772,Z3813⟩⟩,⟨⟨⟨Z293,(R Z3992 u84 84),Z293,Z293⟩,(R u91 Z1384 91),Z2267,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z548,Z4123,Z548,Z548⟩,(R u91 Z1585 91),Z2462,Z3327⟩,⟨Z772,Z1846,Z2651,Z3645⟩,⟨Z1076,(R u57 Z2076 57),Z2797,Z3860⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4015,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1463,Z2325,(R u121 Z3144 121)⟩,⟨⟨Z595,Z4142,Z595,Z595⟩,Z1635,(R u57 Z2493 57),Z3384⟩,⟨Z803,(R u101 Z1892 101),(R u60 Z2667 60),Z3691⟩,⟨(R u7 Z1135 7),Z2144,Z2843,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3954,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1193,(R Z2222 u123 123),(R u57 Z2914 57)⟩,⟨⟨(R (R u73 Z436 73) u89 89),Z4077,(R (R u73 Z436 73) u89 89),(R (R u73 Z436 73) u89 89)⟩,Z1516,Z2368,Z3253⟩,⟨Z699,Z1735,Z2574,Z3505⟩,⟨(R (R (R Z913 u66 66) u81 81) u84 84),(R u101 Z1941 101),Z2748,Z3778⟩⟩,⟨⟨⟨Z185,Z3976,Z185,Z185⟩,(R u57 Z1253 57),Z2241,(R u121 Z2939 121)⟩,⟨⟨Z500,Z4109,Z500,Z500⟩,(R u90 Z1545 90),Z2411,(R u64 (R u60 Z3281 60) 64)⟩,⟨(R u71 Z742 71),(R (R Z1813 u67 67) u97 97),Z2627,Z3611⟩,⟨Z993,Z2051,Z2781,Z3821⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z3997 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2276,Z3105⟩,⟨⟨Z570,Z4129,Z570,Z570⟩,(R u91 Z1592 91),Z2468,Z3333⟩,⟨Z787,Z1860,(R u60 Z2655 60),Z3654⟩,⟨Z1092,(R u121 Z2102 121),Z2804,Z3864⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4056,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1471,Z2336,(R u64 Z3172 64)⟩,⟨⟨Z602,Z4147,Z602,Z602⟩,(R Z1655 u128 128),(R u57 Z2506 57),Z3390⟩,⟨Z807,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2685,Z3710⟩,⟨(R u7 Z1149 7),Z2165,Z2858,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3959,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1199,Z2227,(R u57 Z2918 57)⟩,⟨⟨Z455,Z4087,Z455,Z455⟩,(R u90 Z1531 90),Z2372,(R (R Z3260 u123 123) u128 128)⟩,⟨Z703,Z1752,Z2586,Z3512⟩,⟨Z930,(R u37 (R u7 Z1971 7) 37),Z2758,Z3784⟩⟩,⟨⟨⟨Z247,(R Z3983 u84 84),Z247,Z247⟩,(R u90 Z1331 90),Z2251,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨(R u73 Z523 73),Z4114,(R u73 Z523 73),(R u73 Z523 73)⟩,Z1556,Z2418,Z3317⟩,⟨Z754,Z1821,(R Z2641 u123 123),Z3616⟩,⟨Z1025,Z2055,Z2788,Z3827⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4005,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u60 Z1412 60),(R u101 Z2307 101),(R u57 Z3123 57)⟩,⟨⟨Z579,Z4133,Z579,Z579⟩,Z1606,Z2479,Z3341⟩,⟨Z794,Z1869,Z2659,Z3661⟩,⟨Z1102,Z2122,Z2830,Z3874⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4063,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1495 u89 89),Z2347,Z3193⟩,⟨⟨(R u73 Z631 73),Z4152,(R u73 Z631 73),(R u73 Z631 73)⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2537 u81 81) u97 97),Z3433⟩,⟨(R u1 Z823 1),(R u37 Z1911 37),(R u37 Z2710 37),Z3716⟩,⟨(R u71 Z1163 71),(R Z2169 u122 122),Z2888,Z3937⟩⟩⟩,⟨⟨⟨⟨Z155,Z3965,Z155,Z155⟩,Z1212,(R u60 Z2233 60),(R u57 Z2922 57)⟩,⟨⟨(R u90 (R u73 Z472 73) 90),Z4099,(R u90 (R u73 Z472 73) 90),(R u90 (R u73 Z472 73) 90)⟩,(R u90 Z1537 90),Z2377,(R u64 (R u60 Z3269 60) 64)⟩,⟨(R u7 Z716 7),(R (R Z1762 u66 66) u97 97),(R Z2592 u122 122),Z3534⟩,⟨(R (R (R Z966 u67 67) u81 81) u84 84),(R u101 (R u71 Z1997 71) 101),Z2766,Z3791⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z3988 u84 84),(R Z270 u5 5),(R Z270 u5 5)⟩,(R (R u90 (R Z1338 u89 89) 90) u122 122),Z2258,(R u57 Z2952 57)⟩,⟨⟨(R u91 (R u73 Z535 73) 91),Z4118,(R u91 (R u73 Z535 73) 91),(R u91 (R u73 Z535 73) 91)⟩,Z1581,Z2430,Z3321⟩,⟨Z764,Z1842,(R Z2646 u123 123),Z3635⟩,⟨(R Z1046 u5 5),Z2060,Z2793,Z3835⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4009,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u91 (R u90 Z1423 90) 91),(R u101 Z2316 101),(R u121 Z3137 121)⟩,⟨⟨Z587,Z4138,Z587,Z587⟩,(R u64 Z1619 64),(R Z2486 u128 128),Z3357⟩,⟨Z799,(R u37 Z1880 37),Z2663,Z3668⟩,⟨Z1123,Z2140,Z2836,Z3881⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4068,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1502,Z2356,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z656,Z4157,Z656,Z656⟩,Z1712,Z2562,Z3439⟩,⟨Z865,(R u101 Z1933 101),(R u101 Z2729 101),Z3724⟩,⟨(R u71 Z1171 71),Z2194,Z2895,Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z3951,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1183,(R Z2219 u123 123),(R Z2909 u128 128)⟩,⟨⟨(R u73 (R u65 Z422 65) 73),Z4073,(R u73 (R u65 Z422 65) 73),(R u73 (R u65 Z422 65) 73)⟩,Z1510,Z2365,(R u64 Z3219 64)⟩,⟨⟨Z678,Z4164,Z678,Z678⟩,Z1729,Z2568,Z3483⟩,⟨Z880,(R u101 Z1938 101),(R u101 Z2740 101),Z3763⟩⟩,⟨⟨⟨Z162,Z3973,Z162,Z162⟩,Z1228,Z2238,(R u57 Z2927 57)⟩,⟨⟨(R u90 Z482 90),Z4106,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1542,Z2392,(R u64 (R u60 Z3276 60) 64)⟩,⟨(R u71 Z736 71),Z1788,Z2618,Z3550⟩,⟨Z978,Z2035,Z2773,Z3816⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z3993 u84 84),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u91 (R Z1388 u89 89) 91),(R Z2270 u124 124),(R u57 Z3010 57)⟩,⟨⟨Z551,Z4124,Z551,Z551⟩,(R u91 Z1586 91),Z2463,Z3328⟩,⟨Z774,Z1847,(R u60 Z2652 60),Z3651⟩,⟨Z1086,(R u121 Z2093 121),Z2798,Z3861⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4016,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1468,Z2329,(R u121 Z3149 121)⟩,⟨⟨Z596,Z4143,Z596,Z596⟩,Z1643,(R u57 Z2497 57),Z3385⟩,⟨Z804,(R u101 Z1895 101),Z2674,Z3696⟩,⟨(R u7 Z1139 7),Z2148,Z2847,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3955,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1194,Z2223,(R u57 Z2915 57)⟩,⟨⟨Z440,Z4078,Z440,Z440⟩,Z1520,Z2369,Z3257⟩,⟨Z700,Z1737,Z2577,Z3506⟩,⟨Z917,Z1957,Z2753,Z3780⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u84 84),Z3978,(R (R (R Z188 u66 66) u67 67) u84 84),(R (R (R Z188 u66 66) u67 67) u84 84)⟩,(R u90 Z1325 90),(R u60 Z2242 60),(R u121 Z2940 121)⟩,⟨⟨(R (R Z514 u9 9) u27 27),Z4110,(R (R Z514 u9 9) u27 27),(R (R Z514 u9 9) u27 27)⟩,Z1550,Z2412,(R u64 (R u60 Z3282 60) 64)⟩,⟨(R u71 Z748 71),(R (R Z1814 u67 67) u97 97),Z2632,Z3613⟩,⟨Z994,Z2052,Z2783,Z3823⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z3998 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R u37 Z2278 37),(R u57 Z3111 57)⟩,⟨⟨Z571,Z4130,Z571,Z571⟩,(R u91 Z1597 91),Z2470,Z3335⟩,⟨Z788,Z1865,(R u60 Z2656 60),Z3656⟩,⟨Z1095,(R u121 (R u73 Z2106 73) 121),Z2806,Z3866⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4057,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1472,Z2339,(R u64 Z3173 64)⟩,⟨⟨Z609,Z4148,Z609,Z609⟩,(R Z1656 u128 128),(R u121 Z2516 121),Z3425⟩,⟨Z809,Z1905,(R (R Z2697 u84 84) u124 124),Z3712⟩,⟨Z1151,(R Z2166 u122 122),Z2859,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3960 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1200,(R u60 Z2229 60),(R u57 Z2919 57)⟩,⟨⟨Z458,Z4089,Z458,Z458⟩,(R u90 Z1532 90),Z2373,(R (R Z3262 u123 123) u128 128)⟩,⟨Z704,Z1755,(R Z2588 u122 122),Z3514⟩,⟨(R Z938 u27 27),(R u37 (R u7 Z1973 7) 37),Z2760,Z3786⟩⟩,⟨⟨⟨Z261,(R Z3984 u84 84),Z261,Z261⟩,(R u90 (R Z1335 u89 89) 90),Z2253,(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨(R u91 Z525 91),Z4115,(R u91 Z525 91),(R u91 Z525 91)⟩,Z1568,Z2420,Z3318⟩,⟨Z758,Z1822,(R Z2642 u123 123),Z3619⟩,⟨Z1028,Z2056,Z2790,Z3829⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4006,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u60 Z1413 60),(R u101 Z2310 101),(R u57 Z3124 57)⟩,⟨⟨Z581,Z4134,Z581,Z581⟩,(R u64 Z1610 64),(R Z2482 u128 128),Z3351⟩,⟨Z795,Z1870,Z2660,Z3663⟩,⟨Z1104,Z2126,Z2832,Z3875⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4064,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1496 u89 89),Z2348,Z3194⟩,⟨⟨(R u73 Z632 73),Z4153,(R u73 Z632 73),(R u73 Z632 73)⟩,(R u37 (R u1 Z1672 1) 37),Z2541,Z3434⟩,⟨(R u1 Z825 1),(R u37 Z1912 37),(R u37 Z2712 37),Z3718⟩,⟨(R u71 Z1165 71),Z2170,Z2889,Z3939⟩⟩⟩,⟨⟨⟨⟨Z157,Z3968,Z157,Z157⟩,Z1217,Z2234,(R u57 Z2923 57)⟩,⟨⟨(R u73 Z473 73),Z4101,(R u73 Z473 73),(R u73 Z473 73)⟩,(R u90 Z1538 90),Z2379,(R u64 (R u60 Z3270 60) 64)⟩,⟨(R u7 Z720 7),(R (R Z1763 u66 66) u97 97),(R Z2593 u122 122),Z3536⟩,⟨Z972,(R u101 (R u71 Z1999 71) 101),Z2768,Z3792⟩⟩,⟨⟨⟨Z287,(R Z3989 u84 84),Z287,Z287⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2260,(R u57 Z2954 57)⟩,⟨⟨(R u91 Z538 91),Z4119,(R u91 Z538 91),(R u91 Z538 91)⟩,Z1582,Z2432,Z3322⟩,⟨Z769,Z1843,Z2647,Z3639⟩,⟨(R (R Z1070 u69 69) u81 81),Z2064,Z2794,Z3854⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4010,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u91 Z1426 91),(R u101 Z2317 101),(R u121 Z3138 121)⟩,⟨⟨Z588,Z4139,Z588,Z588⟩,(R u64 Z1624 64),(R Z2487 u128 128),Z3359⟩,⟨Z800,(R u37 (R Z1888 u5 5) 37),(R u60 Z2664 60),Z3670⟩,⟨Z1126,Z2141,Z2837,Z3885⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4069,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1503,Z2358,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z673,Z4158,Z673,Z673⟩,Z1724,Z2563,Z3446⟩,⟨Z868,(R u101 Z1934 101),(R u101 Z2732 101),Z3733⟩,⟨(R u71 Z1172 71),Z2195,Z2898,Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z39 1),Z3952,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1184,(R Z2220 u123 123),(R Z2910 u128 128)⟩,⟨⟨(R u73 (R u65 Z424 65) 73),Z4074,(R u73 (R u65 Z424 65) 73),(R u73 (R u65 Z424 65) 73)⟩,Z1514,Z2366,Z3237⟩,⟨⟨Z682,Z4167,Z682,Z682⟩,Z1732,Z2571,Z3500⟩,⟨Z883,(R u101 Z1939 101),(R u101 Z2742 101),Z3775⟩⟩,⟨⟨⟨Z163,Z3974,Z163,Z163⟩,(R Z1229 u84 84),(R u60 Z2239 60),(R u57 Z2928 57)⟩,⟨⟨(R u90 Z485 90),Z4107,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u90 Z1543 90),Z2395,(R u64 (R u60 Z3277 60) 64)⟩,⟨(R u71 Z739 71),Z1791,Z2619,Z3589⟩,⟨Z991,Z2048,Z2777,Z3818⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z3994 u84 84),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R (R u91 (R Z1389 u89 89) 91) u123 123),(R Z2273 u124 124),(R u57 Z3013 57)⟩,⟨⟨Z554,Z4125,Z554,Z554⟩,Z1588,Z2465,Z3330⟩,⟨Z775,Z1849,Z2653,Z3652⟩,⟨Z1088,(R u121 Z2096 121),Z2799,Z3862⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4050,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1469,Z2330,(R u121 Z3150 121)⟩,⟨⟨Z597,Z4145,Z597,Z597⟩,Z1646,(R u57 Z2499 57),Z3386⟩,⟨Z805,(R u101 Z1896 101),Z2676,Z3707⟩,⟨(R u7 Z1146 7),Z2161,Z2850,Z3921⟩⟩⟩,⟨⟨⟨⟨Z61,Z3956,Z61,Z61⟩,Z1195,Z2225,(R u57 Z2916 57)⟩,⟨⟨Z451,Z4079,Z451,Z451⟩,(R u90 Z1527 90),Z2370,(R (R Z3258 u123 123) u128 128)⟩,⟨Z701,Z1749,Z2580,Z3509⟩,⟨Z921,Z1958,Z2754,Z3782⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),Z3979,(R (R (R Z190 u66 66) u67 67) u84 84),(R (R (R Z190 u66 66) u67 67) u84 84)⟩,(R u90 Z1326 90),(R u60 Z2243 60),(R u121 Z2942 121)⟩,⟨⟨(R (R Z519 u9 9) u27 27),Z4112,(R (R Z519 u9 9) u27 27),(R (R Z519 u9 9) u27 27)⟩,Z1553,Z2414,(R u64 (R u60 Z3283 60) 64)⟩,⟨(R u71 Z749 71),(R (R Z1817 u67 67) u97 97),Z2636,Z3614⟩,⟨Z995,Z2053,Z2784,Z3824⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4001,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1394,Z2299,(R u57 Z3112 57)⟩,⟨⟨Z572,Z4131,Z572,Z572⟩,(R u91 Z1598 91),Z2472,Z3337⟩,⟨Z790,Z1866,Z2657,Z3658⟩,⟨Z1097,(R u121 (R u73 Z2109 73) 121),Z2807,Z3868⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4058,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1473,Z2342,Z3183⟩,⟨⟨(R (R Z620 u5 5) u9 9),Z4149,(R (R Z620 u5 5) u9 9),(R (R Z620 u5 5) u9 9)⟩,(R Z1657 u128 128),(R u121 Z2519 121),Z3427⟩,⟨Z810,(R u37 Z1906 37),Z2700,Z3713⟩,⟨(R u71 Z1158 71),(R Z2167 u122 122),Z2882,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3961,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1206,(R u60 Z2231 60),(R u57 Z2920 57)⟩,⟨⟨(R u90 (R u73 Z469 73) 90),Z4091,(R u90 (R u73 Z469 73) 90),(R u90 (R u73 Z469 73) 90)⟩,(R u90 Z1533 90),Z2374,(R u64 (R u60 Z3265 60) 64)⟩,⟨(R u7 Z710 7),(R (R Z1760 u66 66) u97 97),(R Z2589 u122 122),Z3515⟩,⟨(R Z943 u27 27),(R u37 (R u7 Z1974 7) 37),Z2762,Z3787⟩⟩,⟨⟨⟨Z264,(R Z3985 u84 84),Z264,Z264⟩,(R (R u90 (R Z1336 u89 89) 90) u122 122),Z2254,(R u60 (R u57 Z2949 57) 60)⟩,⟨⟨(R u91 Z529 91),Z4116,(R u91 Z529 91),(R u91 Z529 91)⟩,(R Z1578 u27 27),Z2424,Z3319⟩,⟨Z759,Z1834,(R Z2644 u123 123),Z3620⟩,⟨Z1032,Z2057,Z2791,Z3830⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4007,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u60 Z1414 60),(R u101 Z2311 101),(R u121 Z3132 121)⟩,⟨⟨Z584,Z4135,Z584,Z584⟩,(R u64 Z1615 64),(R Z2484 u128 128),Z3352⟩,⟨Z797,(R u37 Z1873 37),(R u60 Z2661 60),Z3665⟩,⟨Z1113,Z2138,Z2833,Z3876⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4065,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1498 u89 89),Z2349,Z3204⟩,⟨⟨(R Z649 u69 69),Z4154,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u37 (R u1 Z1677 1) 37),Z2553,Z3436⟩,⟨Z833,(R u37 Z1913 37),(R u37 Z2716 37),Z3721⟩,⟨(R u71 Z1167 71),Z2191,Z2891,(R Z3940 u84 84)⟩⟩⟩,⟨⟨⟨⟨Z158,Z3970,Z158,Z158⟩,Z1222,(R u60 Z2235 60),(R u57 Z2924 57)⟩,⟨⟨(R u90 (R u73 Z476 73) 90),Z4103,(R u90 (R u73 Z476 73) 90),(R u90 (R u73 Z476 73) 90)⟩,(R u90 Z1539 90),Z2380,(R u64 (R u60 Z3271 60) 64)⟩,⟨(R u7 Z722 7),Z1765,Z2594,Z3539⟩,⟨Z973,(R u101 (R u71 Z2000 71) 101),Z2770,Z3805⟩⟩,⟨⟨⟨Z288,(R Z3990 u84 84),Z288,Z288⟩,(R u91 Z1372 91),Z2262,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z546,Z4120,Z546,Z546⟩,Z1583,Z2434,Z3323⟩,⟨Z770,Z1844,(R u60 Z2649 60),Z3641⟩,⟨(R (R Z1072 u69 69) u81 81),(R u57 Z2067 57),Z2795,Z3858⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z4011,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u90 Z1432 90),(R u101 Z2320 101),(R u121 Z3142 121)⟩,⟨⟨Z591,Z4140,Z591,Z591⟩,Z1627,Z2488,Z3372⟩,⟨Z801,(R u101 Z1889 101),(R u60 Z2665 60),Z3689⟩,⟨Z1128,Z2142,Z2839,(R Z3899 u84 84)⟩⟩,⟨⟨⟨Z386,Z4070,Z386,Z386⟩,Z1504,Z2359,(R Z3209 u122 122)⟩,⟨⟨Z675,Z4160,Z675,Z675⟩,Z1726,Z2564,Z3452⟩,⟨Z871,(R u101 Z1935 101),(R u101 Z2734 101),Z3739⟩,⟨(R u71 Z1174 71),Z2201,Z2901,Z3948⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
