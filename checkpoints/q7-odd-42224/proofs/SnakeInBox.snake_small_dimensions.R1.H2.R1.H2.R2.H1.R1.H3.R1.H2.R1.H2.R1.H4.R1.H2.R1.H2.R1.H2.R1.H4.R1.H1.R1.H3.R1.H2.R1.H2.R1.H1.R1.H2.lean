import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 105565599039546) (lf 548883) (lf 548883)) (lf 7449468971) (lf 136904298930391) (lf 3424537)) (node (node (lf 11879456905) (lf 15033172052) (lf 11879456905) (lf 11879456905)) (lf 105016045559963) (lf 1892581) (lf 3195211)) (node (lf 8117414157133615890572) (lf 7084410014100092207262) (lf 62129722662957) (lf 12080701492)) (node (lf 125906229469349) (lf 5167947789) (lf 2039929) (lf 98967321215016))) (node (node (node (lf 1237127) (lf 12885549120) (lf 1237127) (lf 1237127)) (lf 62126769446957) (lf 14967070875) (lf 3375401)) (node (node (lf 46732801187861) (lf 131956428636256) (lf 46732801187861) (lf 46732801187861)) (lf 68723839311925) (lf 16040927463) (lf 3277151)) (node (lf 1318945) (lf 46734412161093) (lf 139104127590573) (lf 15436144742)) (node (lf 6715398561535624495238) (lf 1712209) (lf 140203773386943) (lf 139649252048936))) (node (node (node (lf 24740957921293) (lf 15435874371) (lf 24740957921293) (lf 24740957921293)) (lf 1387141674136010772) (lf 1135028616763637916) (lf 3473717)) (node (node (lf 13745439023113) (lf 138555109113976) (lf 13745439023113) (lf 13745439023113)) (lf 103915996946589) (lf 66527500738601) (lf 3391851)) (node (lf 123705863954589) (lf 127008023060679) (lf 140203907735787) (lf 109961363914776)) (node (lf 1400875) (lf 51132995510293) (lf 70926084087873) (lf 139649520484396))) (node (node (node (lf 1302663) (lf 1695828) (lf 1302663) (lf 1302663)) (lf 16711606425) (lf 8265145767599913156766) (lf 3408193)) (node (lf 10404369013426501148690) (lf 34638576148511) (lf 136905372803241) (lf 3219847)) (node (lf 1400995) (lf 8560262138234951729288) (lf 132507057856721) (lf 102265050841116)) (node (lf 1417261) (lf 48934106603593) (lf 3227913) (lf 139650057355316)))) (node (node (node (node (lf 1327238) (lf 13893058618) (lf 1327238) (lf 1327238)) (lf 16040468655) (lf 136904298930377) (lf 3195163)) (node (node (lf 1812111379) (lf 16643981396) (lf 1812111379) (lf 1812111379)) (lf 103366643761306) (lf 1892515) (lf 3211601)) (node (lf 4228112411) (lf 11806492703664705601584) (lf 139104396091627) (lf 12885426183)) (node (lf 30239321546787) (lf 14832738501) (lf 2072701) (lf 11274838056))) (node (node (node (lf 22541666164741) (lf 123158187999296) (lf 22541666164741) (lf 22541666164741)) (lf 91882494582086001678942224) (lf 53332555816989) (lf 3506473)) (node (node (lf 30238247673875) (lf 126459138850916) (lf 30238247673875) (lf 30238247673875)) (lf 68723570810909) (lf 1071984270166769830) (lf 3408225)) (node (lf 53330676293663) (lf 55530236715013) (lf 9298226494919463764140) (lf 16644104312)) (node (lf 57727112241189) (lf 53331750363153) (lf 140203706269886) (lf 105564659515436))) (node (node (node (lf 9887797121270329483268) (lf 13422420040) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 34638307581975) (lf 69825498701911) (lf 3473719)) (node (lf 48930482233353) (lf 7084401006900703232156) (lf 66527500509225) (lf 3375473)) (node (lf 8265006124671624773784) (lf 1646665) (lf 8855513644349823500462) (lf 117657945423896)) (node (lf 58827831877675) (lf 52232641372183) (lf 3227907) (lf 12080144436))) (node (node (node (lf 1187857) (lf 15034081376) (lf 1187857) (lf 1187857)) (lf 16711590041) (lf 106389051217826615441096736) (lf 3522881)) (node (lf 119857371906203) (lf 69823216672815) (lf 7449960491) (lf 3408255)) (node (lf 55528357404707) (lf 876611) (lf 1085498367650955440) (lf 10469629980)) (node (lf 90673421238059478307602444) (lf 53332287348761) (lf 3162383) (lf 109963377180726)))) (node (node (node (node (lf 4630618117) (lf 125356808634426) (lf 4630618117) (lf 4630618117)) (lf 16040583343) (lf 1008925627905540248) (lf 3391773)) (node (node (lf 29138736029715) (lf 125358687682646) (lf 29138736029715) (lf 29138736029715)) (lf 35738222026781) (lf 59930162274341) (lf 3539285)) (node (lf 86441664369572614550798358) (lf 11806492703664571285536) (lf 139104127639725) (lf 1695879)) (node (lf 56628540153895) (lf 663631) (lf 16980345020) (lf 11274977320))) (node (node (node (lf 40133852274697) (lf 136352327729216) (lf 40133852274697) (lf 40133852274697)) (lf 132504104607917) (lf 68725987057693) (lf 3457325)) (node (node (lf 47832447000599) (lf 139653278580836) (lf 47832447000599) (lf 47832447000599)) (lf 103916399665309) (lf 57731273498665) (lf 3539297)) (node (lf 35736342732817) (lf 125907840344261) (lf 62129856929839) (lf 85772107743256)) (node (lf 57727649128457) (lf 132505178579089) (lf 70927023808609) (lf 11543412780))) (node (node (node (lf 139271) (lf 123158724870216) (lf 139271) (lf 139271)) (lf 1396149973036613654) (lf 105784551419033653416149022) (lf 3391803)) (node (lf 10330573015638421438472) (lf 35738356244511) (lf 132506789404873) (lf 3539313)) (node (lf 2617548835) (lf 99135754527527676485877768) (lf 62129722499121) (lf 131951596797976)) (node (lf 58827831861283) (lf 122610110881991) (lf 3350935) (lf 12080283700))) (node (node (node (lf 2214731785) (lf 15436734566) (lf 2214731785) (lf 2214731785)) (lf 864791196094234776) (lf 123710025212113) (lf 3227975)) (node (lf 85837127663781805736230924) (lf 140200686117039) (lf 15906726059) (lf 3539327)) (node (lf 55528894308389) (lf 1925325) (lf 991317) (lf 123155772080156)) (node (lf 6936768500368374268044) (lf 53332287332377) (lf 3293455) (lf 117659958689846)))) (node (node (node (node (lf 188423) (lf 138550948364346) (lf 188423) (lf 188423)) (lf 62126769446959) (lf 6376104027) (lf 3391779)) (node (node (lf 46731190542357) (lf 138552827412566) (lf 46731190542357) (lf 46731190542357)) (lf 68723570860085) (lf 1892455) (lf 3490135)) (node (lf 14966579355) (lf 869299194305052832) (lf 139104396091597) (lf 15033171975)) (node (lf 56628540203047) (lf 1712335) (lf 2089087) (lf 126455112319016))) (node (node (node (lf 110512261177481) (lf 688195) (lf 110512261177481) (lf 110512261177481)) (lf 7084346957107568115856) (lf 139103322218701) (lf 3309873)) (node (node (lf 819742003801809030) (lf 139653412798566) (lf 819742003801809030) (lf 819742003801809030)) (lf 139100906021021) (lf 66527500754985) (lf 3457383)) (node (lf 53328528744465) (lf 56630687899719) (lf 69826438324327) (lf 100065759117336)) (node (lf 10920940892388331929608) (lf 132506252353681) (lf 70926889525313) (lf 126455380754476))) (node (node (node (lf 1187975) (lf 136352864600136) (lf 1187975) (lf 1187975)) (lf 12282405017) (lf 140202833862871) (lf 3277117)) (node (lf 32437539397651) (lf 69823350956087) (lf 132506789388457) (lf 3449251)) (node (lf 11476967587) (lf 128107668906183) (lf 111225898279995991730552880) (lf 92369446043676)) (node (lf 129205167038635) (lf 999917878962077846) (lf 3522821) (lf 126455917625396))) (node (node (node (lf 82209907429036952849055752) (lf 16912449615) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 34638576050203) (lf 1013431976714764448) (lf 3424585)) (node (lf 121506572181645) (lf 140200551866543) (lf 1941613) (lf 11274616839)) (node (lf 99517413499043) (lf 128657491869900) (lf 1024053) (lf 136349911810076)) (node (lf 8707709976289488437388) (lf 53332287234073) (lf 3358995) (lf 131953610063926))))) (node (node (node (node (node (lf 548899) (lf 12482797626) (lf 548899) (lf 548899)) (lf 7449468967) (lf 136903762043081) (lf 3473689)) (node (node (lf 11879587985) (lf 15301640276) (lf 11879587985) (lf 11879587985)) (lf 104466222637226) (lf 1925349) (lf 3244363)) (node (lf 1302559) (lf 1581121) (lf 62129722466349) (lf 12214255623)) (node (lf 125906229502117) (lf 14027432133) (lf 1693423836756508760) (lf 100066832859176))) (node (node (node (lf 1368199) (lf 13893107776) (lf 1368199) (lf 1368199)) (lf 35737416572945) (lf 122060556427418) (lf 3408169)) (node (node (lf 10470228117) (lf 136354475212896) (lf 10470228117) (lf 10470228117)) (lf 35738221912093) (lf 131407277777095) (lf 3318163)) (node (lf 18144022470681) (lf 55530505183301) (lf 130307497500845) (lf 16107044871)) (node (lf 8486285992611741450374) (lf 53331750395977) (lf 17114710238) (lf 98967589650476))) (node (node (node (lf 24740957888517) (lf 16107044931) (lf 24740957888517) (lf 24740957888517)) (lf 12685058213) (lf 1826911) (lf 3359031)) (node (node (lf 48930482233367) (lf 139654620758136) (lf 48930482233367) (lf 48930482233367)) (lf 139100905971885) (lf 57731139051561) (lf 3211631)) (node (lf 106113677893777) (lf 963883583378350214) (lf 140203907735783) (lf 10201194520)) (node (lf 32438747504683) (lf 6241820693) (lf 3162371) (lf 100067638165556))) (node (node (node (lf 1433735) (lf 14362001487) (lf 1433735) (lf 1433735)) (lf 16711688373) (lf 1843297) (lf 3440961)) (node (lf 102815008792731) (lf 69823216705591) (lf 136904835670185) (lf 3416479)) (node (lf 1351717) (lf 8560262142083443769480) (lf 1085498367919587536) (lf 105563585773596)) (node (lf 33538393350181) (lf 48934106603545) (lf 3326217) (lf 102266795671606)))) (node (node (node (node (lf 872488965) (lf 12482936890) (lf 872488965) (lf 872488965)) (lf 16040452267) (lf 136904298930329) (lf 3244315)) (node (node (lf 1812127763) (lf 16912449620) (lf 1812127763) (lf 1812127763)) (lf 1548349) (lf 1925283) (lf 3342673)) (node (lf 6375596059) (lf 11806492703664705601568) (lf 132507057873069) (lf 12886007872)) (node (lf 56627600613411) (lf 15906480325) (lf 139104127525053) (lf 109962437656616))) (node (node (node (lf 40133852209157) (lf 125357211287616) (lf 40133852209157) (lf 40133852209157)) (lf 132503030849705) (lf 53332555767885) (lf 3522857)) (node (node (lf 47830433718291) (lf 131956697071716) (lf 47830433718291) (lf 47830433718291)) (lf 95509714816837451367415836) (lf 1908841) (lf 3440993)) (node (lf 18143888220177) (lf 46734412128261) (lf 1957999) (lf 16912449543)) (node (lf 26940786663433) (lf 62127843385361) (lf 140203706269886) (lf 11543273516))) (node (node (node (lf 95118293082253) (lf 13893173320) (lf 95118293082253) (lf 95118293082253)) (lf 170428463505446) (lf 53332690001951) (lf 3506487)) (node (lf 10330573015638421454868) (lf 1564735) (lf 108807751488355205487820872) (lf 3441009)) (node (lf 8265006124671624741008) (lf 57729796874309) (lf 9372022478413690945710) (lf 123155503644696)) (node (lf 32438747488291) (lf 1540282755513507910) (lf 3252619) (lf 109963242962996))) (node (node (node (lf 1140957193) (lf 15301640271) (lf 1140957193) (lf 1140957193)) (lf 16711688361) (lf 106390194929471084095537184) (lf 3547567)) (node (lf 1286173) (lf 96114251522628260181950494) (lf 1630363545496281130) (lf 3441023)) (node (lf 29140078370853) (lf 12175328519692063703106) (lf 1085497268139327664) (lf 13892812828)) (node (lf 130304007577771) (lf 48934106505241) (lf 3211535) (lf 12214460470)))) (node (node (node (node (lf 4630814725) (lf 126456320278586) (lf 4630814725) (lf 4630814725)) (lf 1450033) (lf 1117012018962432152) (lf 3522845)) (node (node (lf 46730922074131) (lf 126458199326806) (lf 46730922074131) (lf 46730922074131)) (lf 68723839311931) (lf 13134568226422339960868) (lf 3359063)) (node (lf 12819112095) (lf 12953575613) (lf 139104396091621) (lf 688135)) (node (lf 30239724199971) (lf 647239) (lf 139104060407996) (lf 117659019165736))) (node (node (node (lf 40134926016521) (lf 138551351017536) (lf 40134926016521) (lf 40134926016521)) (lf 132503030833297) (lf 68725718556701) (lf 3359023)) (node (node (lf 47832446984211) (lf 131956831289446) (lf 47832446984211) (lf 47832446984211)) (lf 139100906021045) (lf 62129454243913) (lf 3391845)) (node (lf 53328528777233) (lf 13691846853) (lf 69826572574823) (lf 92369177608216)) (node (lf 10920688686960707141640) (lf 132506252353737) (lf 70927023743073) (lf 117659287601196))) (node (node (node (lf 253969) (lf 125357748158536) (lf 253969) (lf 253969)) (lf 12819292327) (lf 105785658223678075989245982) (lf 3506491)) (node (lf 14563877013) (lf 69823350956091) (lf 136904835915977) (lf 3252619)) (node (lf 2885984291) (lf 99135754527527676485861384) (lf 111225898279995991999184976) (lf 136349643374616)) (node (lf 10994736874783114616866) (lf 122060287959238) (lf 3391749) (lf 117659824472116))) (node (node (node (lf 3288473609) (lf 16107823216) (lf 3288473609) (lf 3288473609)) (lf 1116998272919437480) (lf 123709890961617) (lf 3342663)) (node (lf 88521223397525) (lf 140200686117023) (lf 1958123) (lf 10200743943)) (node (lf 55528088969221) (lf 1794255) (lf 991285) (lf 125354795368476)) (node (lf 8707709976289488486564) (lf 48933972287513) (lf 3326223) (lf 123157516910646)))) (node (node (node (node (lf 319495) (lf 139650460008506) (lf 319495) (lf 319495)) (lf 35737416605737) (lf 6376087579) (lf 3424547)) (node (node (lf 29138736029701) (lf 139652339056726) (lf 29138736029701) (lf 29138736029701)) (lf 33539064438813) (lf 1612349146718330950) (lf 3539287)) (node (lf 12819095703) (lf 565315) (lf 139104396091565) (lf 15033491552)) (node (lf 88859811084653856798556166) (lf 1695943) (lf 1720445434923434046) (lf 131952670539816))) (node (node (node (lf 756688309946753158) (lf 14362001475) (lf 756688309946753158) (lf 756688309946753158)) (lf 8855301943827497320616) (lf 139103322218653) (lf 3375413)) (node (node (lf 963857191877664902) (lf 136355548954736) (lf 963857191877664902) (lf 963857191877664902)) (lf 139101174472885) (lf 57731273269289) (lf 3506535)) (node (lf 53330676293657) (lf 98530627489893313900199942) (lf 69826438324271) (lf 102264782405656)) (node (lf 10920940892388331913224) (lf 8855446076609906966728) (lf 70926889394241) (lf 131952938975276))) (node (node (node (lf 1302673) (lf 138551887888456) (lf 1302673) (lf 1302673)) (lf 16711606453) (lf 140202833862815) (lf 3277119)) (node (lf 50031738724379) (lf 69823350956079) (lf 136904835899593) (lf 3506553)) (node (lf 1351843) (lf 119311039013061) (lf 111225898279994892218925104) (lf 94568469331996)) (node (lf 129205167055019) (lf 122060220711062) (lf 3547567) (lf 131953475846196))) (node (node (node (lf 10805715085) (lf 16913129596) (lf 10805715085) (lf 10805715085)) (lf 1414164371881812010) (lf 1013431976714698912) (lf 3457353)) (node (lf 8117288054694580748428) (lf 140200551866527) (lf 62129722712165) (lf 11275395112)) (node (lf 125905692565667) (lf 5436448837) (lf 827477) (lf 138548935098396)) (node (lf 3288719399) (lf 66526963769369) (lf 3277079) (lf 136351656640566))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 109963645616186) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 91277957943850287122169894) (lf 119311441666201) (lf 3490073)) (node (node (lf 14027202705) (lf 15435874388) (lf 14027202705) (lf 14027202705)) (lf 104466222637210) (lf 1876131) (lf 3342667)) (node (lf 2214846487) (lf 35738356260897) (lf 59930162339885) (lf 12214919222)) (node (lf 1026915284316102818) (lf 14832771277) (lf 16712016089) (lf 102265856147496))) (node (node (node (lf 1630343) (lf 12885590080) (lf 1630343) (lf 1630343)) (lf 62126769446953) (lf 1810525) (lf 3424553)) (node (node (lf 1237015) (lf 138553498501216) (lf 1237015) (lf 1237015)) (lf 68723839311917) (lf 16040911047) (lf 3342687)) (node (lf 35736342749209) (lf 55531042054213) (lf 139104127393965) (lf 16107233392)) (node (lf 1384489) (lf 62128917192781) (lf 17114710206) (lf 100067101294636))) (node (node (node (lf 42334217805837) (lf 16643981379) (lf 42334217805837) (lf 42334217805837)) (lf 103366241058964) (lf 53332690034775) (lf 3408183)) (node (node (lf 48929945346057) (lf 139654889193596) (lf 48929945346057) (lf 48929945346057)) (lf 139100905971869) (lf 66528037642281) (lf 3285391)) (node (lf 123705863938193) (lf 1035941177416278150) (lf 140203907735727) (lf 13892780056)) (node (lf 32438613270563) (lf 12544200349672429617172) (lf 3187075) (lf 102266661453876))) (node (node (node (lf 1695919) (lf 14362992726) (lf 1695919) (lf 1695919)) (lf 12148088985) (lf 53332690018337) (lf 3473729)) (node (lf 120409073885339) (lf 69823216705583) (lf 8855486620552901755048) (lf 3359103)) (node (lf 24741763391523) (lf 8560262142083443753096) (lf 1085498367919587504) (lf 10469531676)) (node (lf 90671650296583557193433100) (lf 53332287348809) (lf 3178765) (lf 105565330604086)))) (node (node (node (node (lf 2483101701) (lf 117660227125306) (lf 2483101701) (lf 2483101701)) (lf 12819226791) (lf 136903761928345) (lf 3277083)) (node (node (lf 1234000593027235859) (lf 17046683732) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 35738222026805) (lf 128658297356450) (lf 3375445)) (node (lf 4228112407) (lf 96718788228421268288176160) (lf 139104127639781) (lf 13422362631)) (node (lf 30239724216359) (lf 15906611405) (lf 16980476124) (lf 11274936360))) (node (node (node (lf 40134925950981) (lf 126456722931776) (lf 40134925950981) (lf 40134925950981)) (lf 132504104607919) (lf 53332555767837) (lf 3309867)) (node (node (lf 30238650343447) (lf 136354743648356) (lf 30238650343447) (lf 30238650343447)) (lf 106115557187741) (lf 62129454243941) (lf 3490145)) (node (lf 35736342732825) (lf 97926090784102505085681668) (lf 62129856929895) (lf 16912539772)) (node (lf 57727649128487) (lf 62128917192721) (lf 70927023841377) (lf 109962706092076))) (node (node (node (lf 112711552966797) (lf 13422461000) (lf 112711552966797) (lf 112711552966797)) (lf 170428463505430) (lf 69825498701855) (lf 3522871)) (node (lf 10330573011789929414664) (lf 35738356244535) (lf 136904835916005) (lf 3457393)) (node (lf 8265006124671490523280) (lf 44535120437257) (lf 1974385) (lf 125354526933016)) (node (lf 58827026554915) (lf 1540282755513507862) (lf 3293443) (lf 12080242740))) (node (node (node (lf 3288473613) (lf 15302516836) (lf 3288473613) (lf 3288473613)) (lf 16711688345) (lf 106390194929471083827036192) (lf 3178821)) (node (lf 51129237069845) (lf 140200686117051) (lf 16040960235) (lf 3473791)) (node (lf 24741763391493) (lf 1695949) (lf 1024121) (lf 10469670940)) (node (lf 130303739125925) (lf 66526426882073) (lf 3244303) (lf 13893025846)))) (node (node (node (node (lf 78582687194285503361908741) (lf 131953878499386) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 26941189365801) (lf 1117015867454455960) (lf 3440927)) (node (node (lf 15944596496389) (lf 131955757547606) (lf 15944596496389) (lf 15944596496389)) (lf 33539064504365) (lf 15906709733) (lf 3424599)) (node (lf 10671579287) (lf 106115691421873) (lf 132507057823949) (lf 1106004)) (node (lf 56628003266595) (lf 778319) (lf 139104060407996) (lf 123156577386536))) (node (node (node (lf 40134926082057) (lf 139650862661696) (lf 40134926082057) (lf 40134926082057)) (lf 132503030800529) (lf 139103322218715) (lf 3457327)) (node (node (lf 47832447049751) (lf 136354877866086) (lf 47832447049751) (lf 47832447049751)) (lf 103916399599773) (lf 62129454243881) (lf 3359079)) (node (lf 53330676293661) (lf 15302492357) (lf 62129856897071) (lf 94568200896536)) (node (lf 10920940892388331929636) (lf 123709085524113) (lf 70927023743041) (lf 123156845821996))) (node (node (node (lf 385041) (lf 126457259802696) (lf 385041) (lf 385041)) (lf 104465886920854) (lf 123710025195735) (lf 3522875)) (node (lf 1269787) (lf 35738356211759) (lf 136904835915945) (lf 3375481)) (node (lf 2886000675) (lf 119311039013063) (lf 111225898279995991999184944) (lf 138548666662936)) (node (lf 102815948431523) (lf 122060287959190) (lf 3449251) (lf 123157382692916))) (node (node (node (lf 5435957257) (lf 16643981391) (lf 5435957257) (lf 5435957257)) (lf 1116998272919339160) (lf 1013431976714764496) (lf 3375433)) (node (lf 121506572230805) (lf 105015911309471) (lf 16040943787) (lf 10201653272)) (node (lf 55528894341157) (lf 1925327) (lf 1024101) (lf 126454307012636)) (node (lf 8707655931444491223180) (lf 66526426865689) (lf 3457297) (lf 125356540198966)))) (node (node (node (node (lf 581639) (lf 12885450816) (lf 581639) (lf 581639)) (lf 26941055115281) (lf 14967087323) (lf 3211559)) (node (node (lf 46730922074117) (lf 125359358771296) (lf 46730922074117) (lf 46730922074117)) (lf 35738221977645) (lf 1612349146718330918) (lf 3211615)) (node (lf 14966579351) (lf 581699) (lf 132507057627309) (lf 15301640199)) (node (lf 88859811120685952352403462) (lf 1827023) (lf 1720445434923302974) (lf 136350717116456))) (node (node (node (lf 900812294652502150) (lf 15033172035) (lf 900812294652502150) (lf 900812294652502150)) (lf 8855301943827363070096) (lf 139103053652125) (lf 3391797)) (node (node (lf 1253401) (lf 138554572243056) (lf 1253401) (lf 1253401)) (lf 139101174472877) (lf 62129454227529) (lf 3539303)) (node (lf 53330676293649) (lf 98531217785703672605851654) (lf 69826438291503) (lf 105563317338136)) (node (lf 11879653543) (lf 8265082710607389065360) (lf 70926621089857) (lf 136350985551916))) (node (node (node (lf 1433745) (lf 139651399532616) (lf 1433745) (lf 1433745)) (lf 16711688375) (lf 140202699612375) (lf 3350935)) (node (lf 50029859659795) (lf 69823350956063) (lf 136904835899561) (lf 3539321)) (node (lf 11476983971) (lf 7969930299079227113608) (lf 132507192107241) (lf 98966515908636)) (node (lf 129205167022243) (lf 1777753) (lf 3383707) (lf 136351522422836))) (node (node (node (lf 14026940557) (lf 17047347326) (lf 14026940557) (lf 14026940557)) (lf 1414164371881811994) (lf 1013431976446263456) (lf 3539273)) (node (lf 8117414157133615939732) (lf 140200551833775) (lf 68727060930661) (lf 11543085063)) (node (lf 125906229436579) (lf 6241787981) (lf 827445) (lf 139648446742556)) (node (lf 4228259887) (lf 66526426767385) (lf 3375385) (lf 138550679928886))))) (node (node (node (node (node (lf 1335431) (lf 12482895930) (lf 1335431) (lf 1335431)) (lf 12819243183) (lf 136903762043033) (lf 3522841)) (node (node (lf 7674638256168252833928) (lf 16107044948) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 855787295844155546) (lf 1925351) (lf 3178833)) (node (lf 2080595991) (lf 11806208975238779502624) (lf 132507057873125) (lf 12483354682)) (node (lf 1368103) (lf 15906513101) (lf 16712007896) (lf 105564391079976))) (node (node (node (lf 1122313) (lf 117660629778496) (lf 1122313) (lf 1122313)) (lf 62126769446929) (lf 53332555817045) (lf 3457321)) (node (node (lf 17044108140563) (lf 139653010145376) (lf 17044108140563) (lf 17044108140563)) (lf 68723839311901) (lf 16040911015) (lf 3375457)) (node (lf 53328528793625) (lf 46734143692805) (lf 8855504637150434525356) (lf 16643981319)) (node (lf 26940786663461) (lf 62128917192777) (lf 17114579134) (lf 102266124582956))) (node (node (node (lf 9887797112474236461060) (lf 16912449603) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1499191) (lf 69825498701915) (lf 3424567)) (node (lf 18143619751945) (lf 139100905906333) (lf 62129453998121) (lf 3309935)) (node (lf 123708011454609) (lf 1035945575865442438) (lf 140203773485287) (lf 10201235480)) (node (lf 58826892337187) (lf 1761367) (lf 3195139) (lf 105565196386356))) (node (node (node (lf 927837191354318982) (lf 15033172047) (lf 927837191354318982) (lf 927837191354318982)) (lf 16711590057) (lf 53332689952801) (lf 3506497)) (node (lf 102265185861787) (lf 69823216705567) (lf 1925227) (lf 3383707)) (node (lf 55528088969251) (lf 630851) (lf 1085498367919390896) (lf 109961632350236)) (node (lf 90673421238059478307651620) (lf 66526963769431) (lf 3195149) (lf 12214362166)))) (node (node (node (node (lf 4630585349) (lf 123157785346106) (lf 4630585349) (lf 4630585349)) (lf 16040452263) (lf 1117015867454570696) (lf 3326235)) (node (node (lf 1220629) (lf 123159664394326) (lf 1220629) (lf 1220629)) (lf 35738222026797) (lf 1876069) (lf 3391829)) (node (lf 6375596055) (lf 11806492703664705503264) (lf 130307900350637) (lf 13422878792)) (node (lf 56628003282983) (lf 14832738445) (lf 16980476092) (lf 13892911144))) (node (node (node (lf 22541666230281) (lf 131954281152576) (lf 22541666230281) (lf 22541666230281)) (lf 132503030833321) (lf 53332555702301) (lf 3391789)) (node (node (lf 47830836387863) (lf 138553766936676) (lf 47830836387863) (lf 47830836387863)) (lf 103916399665325) (lf 57731273498697) (lf 3514795)) (node (lf 53328528777241) (lf 97926681079912863791333380) (lf 69826572574827) (lf 17046757502)) (node (lf 26940786647049) (lf 101553901283135817486237712) (lf 70927023841345) (lf 13892943916))) (node (node (node (lf 112161730035853) (lf 117661166649416) (lf 112161730035853) (lf 112161730035853)) (lf 170427993604118) (lf 69825364451415) (lf 3359035)) (node (lf 10330573015638421454856) (lf 35738356244527) (lf 136905372803303) (lf 3482023)) (node (lf 1335331) (lf 99135754527523827993837576) (lf 62129856716849) (lf 126454038577176)) (node (lf 58827831894059) (lf 1540279456911376406) (lf 3326211) (lf 13893009460))) (node (node (node (lf 5435957261) (lf 15435874383) (lf 5435957261) (lf 5435957261)) (lf 16711491737) (lf 106390194929469984315408416) (lf 3227973)) (node (lf 85837127663781805736280084) (lf 140200686117047) (lf 1941739) (lf 3506559)) (node (lf 55528357437477) (lf 1794253) (lf 991333) (lf 117658213859356)) (node (lf 130303739125901) (lf 53332287332425) (lf 3260687) (lf 12214501430)))) (node (node (node (node (lf 73735) (lf 136351925076026) (lf 73735) (lf 73735)) (lf 35737416622121) (lf 1794139) (lf 3359011)) (node (node (lf 29139004497941) (lf 136353804124246) (lf 29139004497941) (lf 29139004497941)) (lf 33539064504349) (lf 1062977070777794724) (lf 3473751)) (node (lf 12819095707) (lf 12953575601) (lf 132507057823917) (lf 14362402902)) (node (lf 56628540137507) (lf 909391) (lf 139104060407996) (lf 125355600674856))) (node (node (node (lf 79791760605864921497911300) (lf 13422362691) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 132504104607889) (lf 139103053766813) (lf 3178801)) (node (node (lf 84023517546408279781031942) (lf 138553901154406) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 139100906021037) (lf 66527500755017) (lf 3408231)) (node (lf 35736342700049) (lf 1630279) (lf 69826572574767) (lf 98966247473176)) (node (lf 10920940888539839889416) (lf 132505178546321) (lf 70927023611969) (lf 125355869110316))) (node (node (node (lf 9961593105864873607174) (lf 131954818023496) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12282405033) (lf 140202833862875) (lf 3195197)) (node (lf 32437673631771) (lf 35738356211743) (lf 136905372803301) (lf 3424633)) (node (lf 1306066984232058915) (lf 128107132035271) (lf 111225898279995991998988336) (lf 139648178307096)) (node (lf 129204227498147) (lf 118761685827734) (lf 3482023) (lf 125356405981236))) (node (node (node (lf 5436219409) (lf 16644694136) (lf 5436219409) (lf 5436219409)) (lf 1531963) (lf 8302034753247350751392) (lf 3408201)) (node (lf 88521223348365) (lf 140200551866551) (lf 1925291) (lf 10469212167)) (node (lf 95119098552483) (lf 1925339) (lf 1024085) (lf 131951865233436)) (node (lf 8707709974640019669132) (lf 66526963769417) (lf 3490065) (lf 126456051843126)))) (node (node (node (node (lf 1122439) (lf 109964048269376) (lf 1122439) (lf 1122439)) (lf 62125695672361) (lf 14832853147) (lf 3260711)) (node (node (lf 46731190509573) (lf 126458870415456) (lf 46731190509573) (lf 46731190509573)) (lf 35738221977629) (lf 1612345848116068390) (lf 3244383)) (node (lf 14966841503) (lf 1613893) (lf 139104127590605) (lf 15301927012)) (node (lf 127005338443943) (lf 1958095) (lf 14093889002892771967038) (lf 138549740404776))) (node (node (node (lf 1155085) (lf 15301640259) (lf 1155085) (lf 1155085)) (lf 1482805) (lf 1008927827197264028) (lf 3424565)) (node (node (lf 18143619768341) (lf 139654083887216) (lf 18143619768341) (lf 18143619768341)) (lf 139101174472861) (lf 62129454227497) (lf 3211625)) (node (lf 106113677910173) (lf 98531217821735768159698950) (lf 110620845065368920025317422) (lf 10201096216)) (node (lf 11879653541) (lf 8855378520966094717072) (lf 70926620958785) (lf 138550008840236))) (node (node (node (lf 1695889) (lf 688207) (lf 1695889) (lf 1695889)) (lf 16711606441) (lf 140202699579551) (lf 3375425)) (node (lf 10404368998033204142098) (lf 34638576148527) (lf 136905372803273) (lf 3187075)) (node (lf 1368227) (lf 8560226109437932765320) (lf 132507192107217) (lf 100066027552796)) (node (lf 1053937981860438178) (lf 53332287348821) (lf 3178761) (lf 138550545711156))) (node (node (node (lf 10805715081) (lf 14362001492) (lf 10805715081) (lf 10805715081)) (lf 1414164371814563866) (lf 1013430876934635680) (lf 3162443)) (node (lf 8117414155484147122316) (lf 140200551833759) (lf 62129722662989) (lf 12080021511)) (node (lf 99517413531813) (lf 5436448781) (lf 696373) (lf 94569274638376)) (node (lf 7449485359) (lf 123709622509769) (lf 3408153) (lf 139650191573046))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7e4199849691af14ac2b246c58dce235a1ecc34107b117be36285ee94bb05c43db4a5b883e0a1252cc4d10a8615a2491c6e71245295e0ec828294ab0e7c1cd84a88e431c840044a538ad215ac1c684ed06f1294624088aa83bb0774144431982ea05ac3cb42ed8046009425442ad85da0ab4142831901c608b2527c45907a5293617e82ff00cd11061b8844094970e7c1cc8568949312043fa4a478902227a522c4811139290e05283d49483029422183d4947f1204241854a8d2b13d40ef45ad8b5a16722e1c6df0b860012337c6d30cdd178636985e08bab02c409783cd08d6175434a46858d0a0daa51ec2af048928ee26f89889473033c4f78310946f15fc4464a358afe1f82519c571111928c6355846e945f0b34516c307145723f45124a29815a02a44764a2788860f6a512c0b1049927f61fc8a0c8c0f0fe44fe46018db218022edc5db0c0d28861108a208bd717ac02b463d848218f40684a1f87f6088450f45dd8bba02c446b4a238cc6191c4f6462789a6161a2ebc5d70c4d28862de88f2943f16fc09a88f391e6160a50ec1c511b5286e47881ba8c4b1b643124a198306091250bc09913f9285648b846e94270b340c889ed127206e2508c1bb061e23c64788624941f0e9c09d8353061e23c433c4a0d874e11ba505c29114151a0e341836a941704b41854a0987e204ec0654a07885a28161f78325078927f609789fc94070c7c1e24a0189b6161a4ffc3f313fb00d406849fb82da06ea4fcc28f061127de052897883f301340fc49f5831a0b7c12549f38322127a36dc58301961b6c302c6af0c0927c618389ef91e218021fbc3f70b050ff61fe858293db064412549eb896206440da49e9832212ec0db469385b216d4184465b8dce1a4a175c05705d617bc362865a93cf25143b149e58a8214242b149e389021dca4f0c2d9061108ae115806693bf150c2d1422d846e08b403349dd8a1219fa4edc3b700cd19fe28c83788b8b171433f836a829b089c1d6855a81cf045c07341498292016c0a649d980e601c418749d785c609324eac1d50505274e07182f50509274622e8422939f13e42ca49cd86820f6a4e5c17f014609124e4c68106d5271e27c858c938b1d1c2bf873693870be417d8066938311642d349bf83aa0a224dec4490b3926ee15c85909373137c2c349b7887616424dac57f0f2126ce21d89b1858a16424d7c571110126b62b6888a935715c43b6433587160cd24d4c2bf0b2125de2b98976934f0a7414687a6934b0bc41798066934715f43ee49a18afe267e2bc888a933b0a7415087be8917122c1bc498193021f724cdc97f0fa226662bd87d6932f15c43ce49958af61e5a4c9c2bd0b21264616181790489263e37d856f11f21e5a308c6e30c2126362bf87808b2f0b0c28d85969317258c3a6422f845e146c2b548e18b1a120c470438b87160e242c6495792ae0c424c4c4090b0d261e289858c930b14842c649838a8616924c0c57f111125fe2be897d8afe220a4bdc5710e2925e61a083d691e723cc18849778ae21f424bac57b115925ce2b8882492e315c4441496992d222b24b7c2070226019a385c70b11f1184e2ed86128c631b3c318496d8ae21ef2359c6e30d6525ae38088f892d315ec444436186c60d841c183348bab175435549678afa1e5a4b2c51b0b1d258e240874e92c323cc187495f89021f62304c6e10c1118be371862e8e4b1c94004490f8e520022347c46f121e1a3a472c8e510b125762b7888892b71c0400449598a42163a4abc24111aa19820bbc1770011255637a88f892a715c43a94907920e18424a8c5210b29253e2068888929b1c54430806692970ecc23f49498e160022383c7070011251e3aa873d0e6e251615d8590928710342028896928311642d1461f8d8a187a489c50d122524fe2668586927b0b34480493b924a1a9a49cc8fb0c41046608c80e8926f093406586438c861b9c2fe49358a6a14b4499c05706d617ac370868092630c2c47e824c925f135c2c3492d8a26163a495c2cb0886169a494c46b122f199c356c6af0d59243e37186a88d93249436446e5921e1b92334c669122e1672326c5db0c99249e216813508d5249637386e48daf1b6436b49238d6a127208ac115017124860728422923f177434983cc923b1124235491b843624660968310922f176c37849158dd6191e36c86469227147c1bc491189f2163a487c6e70cbd23de04788f7048901f628b823303f201f42b5490d8abe11ea31ec63d0dc617fa485c057006e17a436f85de8be719cc2e8c0570ba217ca484c2130ad5241e3718660920b039c21149038dce1ad2480c21b03220c1c47fc24b11fb197c47dc6e70c8523d647a88530e1e23e6242800891ef05f400448f58af62132479c6d711e31b6433148ef81e203bc02180d901ae23b600280570b8e1b842f545cb800a17262e585c891d7176c33448e98afe1f2a473c0a5049923962b8884c91c71b8c34748e1886a10e41bc48df80b6017418048dd811e091246dc00506d61724369868288830ddc220463f8baa18fa46cc3b9046a15a22e7c0050ba2173a46bc64304992356371863c8c6f015c11485e90dbe18da469c1450282019a468c5450b49233e0c8849c919b10dc21e8378919702d422583cc885f0e94217846e9193205c3de88bb051e0b34463c2210611) (ReplayFast.packedGroup 6 0x180c30088fb0c9e184447185d70d560074409842d08de11ac50283c501de0ea41d3810b06360c9c06c80db00f221bc4eb84530d3e172c38e84d70e4521be04c842d078a0c6c237839112020b7c38f4079831205940db401d813200d406886030bee17f447d8601095611fc23c83a108860d441a9832710de00742c68561070e0ef4034807905c20b7c19f81118322093a03cc5f706a2007403c80d7022121be2fb803506a20e4c18e85d7003202b403c82df049206e40db821d02ca28a203cc6df13da01e2409c7d504c620a203cc5f706a20cfc10e804100f1201e40f82630f950cfe1c985f3067d1c3e370872f0e1e1e943fd87830e721d7c40983f3100d204e10d812d0622198c300809901a200d4403c7e9100b280438ac57b0fe91c3e39787150e1e1d6c3b087790e621d6410d82cd07e60c2440387668e1f1c3c3bf87850e661e741668a0b07e60fc4332878b0f2a18542c38a0108fe12ac26f879707421e6c28088038442156a387c70f0f7a1e9c39a82cd14160fcc32f87ad11f627b42c384d30f711c3e10d88030e761d4c16683090cbe199447d861513da1d3c387874b07de189c3a04803843604b41f983110cc6189437d8817100a161c50084d31022204c0b789ea8df7086c09683110cca185433186250cbe249447d83f107c60fcc166893d0df6200c44b88a308f2110c22c859d1185200e12680c50b0e12ac26984db037605bc45446fb90b2214442a847f0e22161c49f83a110ae12ac37d88528e5f1cbc3ad828f0ec11c5638a88030eb61d843bc875904360b3418488078cbe23ec4f686270ee9200e401879d14022652401c8030e6a1cec3a9821b059a0c2432f88fb13da189c3a74803813204b440187a7059a282c32f866311f6180451289ed01961ecc4fb87b8900704b404c821b0622198c30080cb014a02c42f88817112e24f44bc88b48be30264096821b0622198c30080cb01a200bc01486250be20b3416a82491006201c51481650b0e12ac0da45f1813204b410d83110cc6180406580d1005e00a432f88fb0be221bc0c4824a90df201c40186df145117c6096809904360c44331860101a200bc01480cb0cbe23ec49e86df10de06240b281c50be121be2c384d310de21045144901813210b423783c507220c6c51447158e2a1d6c3b087790e621d643b3821b051e0b3401a83090cbe198c47d862513da1dd43888777098e06ec0b789e28e2b1c54397c29105461e9a38ac7150efe1e143c687890f161ccc1668a0b013204b432f86630c9e180406580d1005600c438f814f0ce11c7e51481c304f51c5638d87150ea51c6e04c812d0e2f1c5c16687a7100a086c01a831113de034238bc30b0cbe198433188fb0c02032c0688029006a00bc41b88490f5a201436f8a290bdb06240b281c50bd91c5639a873b0e82086c16683090cbe199433388fb0c2a1ab44f6874f0e1e1d2c2168711026a11bc1d387508e23133c2c3470f88fe161c49f83a10956133c3a687510df714042ad46e190161f4444486e10fdd1bd602083a90bd11b9e0b781ba8dc31ec437087908dc706240b281b28dc31db414d87470d46098c41282cd025a240424488848dbf063412546d98f1a1e2447646a58ba21a92369c2f705051b3e0ea86a28d9b1c6c00446c18e5a002235cc6f500111abe38280088d471c5400446998e2e002233dc71f001119e639780088ce31bec004466b8e1e002232ec02500110d1e1cd834686870e6c1a1434587360d1232bc71100110cfe1c9833e867b0e4c19e433b87260cea19fc31d067d0cf618e833c86770c7419d460f8cba183a2f1c65d0bc5015e3518056800b1a8c00246518da619c231ac6e11391171e37085c68c671b8432b45e78dc2179a2ecc6df0bb1005633580148c5719ac31545f18db217c230dc6d90cf113ae37184ea8bdb1b8c2f645cd8dc6173230cc6e30ca117a635785e88c2f1abc34c45f58d9e17d203cc6cf00f1185636786cc8bf31b3c35c45f78d9e19ea102c6e70409055e3738156811b1b9c04644eb8d8213aa102c633040917d631a820482af185c0ab45f18c36055a2f6c61902ad044630a8110811b17e404640798bea01e22f4c5f700f1015e2f880568bb317a402b45d38bda015a00ac5d9002917362e98014800b173400248ef853623ba529ca4b14a528a600c8a2886d70e5c1b54a1787de285a50fc2a3143d24f6147893c9217005c4854a6b87c629aa0a6c5c1029928fe2018978833b006c0ce419b8036066a1d7c391075d0cbe18d832e8a7f0e5c29f4453872a114a228c39508a10cb618d832c806f005c01b433f803a0cfa19ec01d06790cee00e833a816f006405b43bf873e28fa01dc2f70b55007e00f803a877b0e641df43bb87320ef20d1c399077502ee01080ba8173008405c40238046068a2a4c39f0a91068601181a088c30e74230454b873e152a01ec01f00791a561058694822b008408a4a6b81620f322f7c5ef00ad171e2e3800492df06440db46c3832214ac24e46558cd61952327c6e70c9d020e041896e8d03115c2d3452388b20ecc1ff84748a1f148c28783788b93037c00285c90c150dae1b5853f0d021b843614a6988860f4a533c41d0b4d1ad6010802304a907d637386b5093505de0bb81f494cb15042d24a63870a0e342b34a618a2e125a52fc4ed0b490cce05283da83f3)) (q (ReplayFast.packedGroup 6 0x33c0db8093013a0ce40b38a7c869f191c37582cd069e1674452844308f10c9e1f98035015a0b34193434f8c8e1bac166859d0b3623ec32f864b0c0a191430c80eb0eaa21e4395813b07e21134223830f0446085c02b85ef0c5a1834044827f09d2074c19fc14f0d8102ce1b580b3058e1642044c0df011202a40654327826e02fc14d85ef067e0c9c350834f0cea19dc49288e30b3a0f1420c8450800b001431681d281670dac12380b28bab17c438b4561895613e423f8479074215842ad88bf08b222521b5c5d506d50f0609d83f1006a131c1d389ff06a60f0423745d58606091c4d882708b9b23ec4f643ab843627e21b5c24700590a6e1718a6f13ad02ce181829b04ea0eac059836b0ef6206404c8291025a0b34185865f0cc623ec3008a2513fe2264201885a86d70dac2e6809f0eb917361668099025a282c32f866311f6180451289ff0b220b0c3e584030fa50a6e18180b304ea0a6c1d5c755013e1cda14dc29b10320dae04f87c486bb0d041ae429b85361d7404f877a85370b3404c812d1416197c33188fb0c0227b44ff80b48263290423540b58606161c138809f116e134c42d40b38fa2222c04fc2c30b2100b6370870f005a1e043c287830eb21e7c3ce809f128a1e1a04fc73301320f74166812d1416197c33086630cce23ec47186010d5a28940688793080610043c58795085a11bc1a683c4805b1c3c370802d0f7a1efc3d187350f4a29e43ad80990f4e0f7439782cd0e36282c20484030cc61ed43d9860101622822016c70f0dc200b43e187fb0ffa1ce43f1875f14ee00ce14d80990fd61c0c3f383dd043604b4188865f0cc2198c333864f0c22238c30086ad01a2032c0148035005e1fa420484030fe61fc421680ab015e11bc23580f1078a110c224837f0af61ffc19785a70cda0b2c2ec85c3039609ea016c70f0dc217543aa873b0e6e1cc43a98a7b059a0a6c10d83090cbe23ec4f6874f0dbe199c35686610c22196c3a186f30e7e0f74016840908061d2c3a4842d026a232c237846b049a092c2218449016606243ab85a30a861d441d685d311de027c2e5402d859a0a6c10d83090cbe23ec4f6864f0dbe199c35686610c5e24943a186f30e7e0f743a0836b0e9610043a4824d049602d405981890b1a00b42e585d3026200ca016c09f00860c9c016816d0b9900ce27c8033008217a40f483ab02de1d44289874c86d71d3c166829b0e7e10b409a846f08d60e8c1d384430ea20dac4ef875686d709ec2cd844703920daa2eac6e10bda01e4480431d831a29b203cc71f00f20a6c4094079863a1c7c1ee877b0e56211c43c809900f2102420188a5113210b409780b1019617f42ff8a7511f6184416f8a73049d0c7638f83dd063a01e42048403102e1c24058809910de10b409785d50196110c22485fd11f6164451282bb0596169c3f0470981620264384881d104220a4216812f0baa032c221844914ea20d4417c2cb0b4d0c764f3875c80f30e4c04c83dd00f229c418e80b1105e03342fe859111f6196c15d8a2514d624ac3f04a718162207c01a882f019a20d41a5c5fd11f6196c512892b14d501e61ee8817080221bc1a58079063b00d418e4079825e10b404c80d10bfa17fc301860111f6184447185d70d5603c41e2846b08de010418d8395128a1f2c37f8078869704bc21680990e122074410881f006a181c2fe85ff0c06180447d861111c6175c35580f1078a11bc0208079869601e44fa88ee90df20a44a287d4902f209c4a287d28bdb0f74397821b0bda211443a88170ef20b3404c812d0612197c331860101a229c406545ed84361cbc1ee8a7f0812100c2f687610ee21dbc09d8a2e8bdb086c04c812d0622197c33086630cce193c47186010d5a03440658029005e02c4406888f0bda21ba53fc21b0e5e0f7438d87610dee1da43b28767059a00d4184865f0cc6199c47d864f124a180431286ad144a1b7c3b784010ee204ec38b80cf0126027405689470dc71b8c53ec0ad1452172c1d4869f08de11b42138452928f09ec13e859d038a106c2e448078c16037a387c6e10e1e251c53e8a7f100e1f0c3fe8a77928a1f92403ca7707e624044f1880694ff1e043c389450f3d29f63df87a314f325143d44a7794f229da53dc9450e7929e6145871f053616443bd4a778cfa278c4804a758bfa17fc47d861104961b7c539c0f10312010447743658d1a1a9c1e2846f063e0e841b24a71805e00a447d8a6f84961b7c536c189145128c62bd88ae93c728044e48263133527262bd882a8cfb19f4480c831118225143ee482f819a190c4eb467d8e3e19f4409c75d0ec625143bd471f900220644a287c48cfb00741c9c833042b098c3ef401d8132007405882150bfa033401a881f063b25143e54215816223ec32d8a2513ae29ac16584430b4e1f84131883482171804518401d8132161c2558807006a007409781230256204c23f83a10216033430186150b1a13e42b0831d043e156a085c3a1006a12ac10a810b0492163427c8561063a087c0dc855b0c4a1b2a18ec82f04c61f6a10ac0350c4219d403c835106a60c741c983271452063410a81b88217006401a809911f6193c36f89ed067e0d4433e862b00f2042c021832702da0052085c10b04c61f243e6871e82172074410871e803b201c01a85870956026406885fd0bfe) (q (ReplayFast.packedGroup 6 0x8943a187b102d60a3442f88390e260f743ab821d109a0b7c204887f110204ec18889570cbe1984333808f0122025c04d864f124a18bc356876d0e3622342c684f903d2079c01f81c5038603ec2e380d504fa0b2c16885a70bd6110c1d6846c8eaf0f740b5828d0c42188c2eb865b11aa19941208311061202fc09d82cb05a6220444684010b4e21fc22183cc8e8726144bf473b8e76221239ec48111051cee240897e806715fc019471783d2079c02381c90b8a1792371c16b14b904c609880ca8bdb197c492859e8a6b05ac4ab418785b60b742e94033803a061c019852d8fb613fe4c3899a86a702642168353142d00ce27f85ed04b600ca1a9c5ff11c62812019c7e30b220a2c16182c50f4a1d7c10d8032830f00740c383530a5a09743e3452d830e13fe12d835394ee1f0a0c3c1870fc6096c3e241878bda089437183530b220a2c12d87010fa61c5c32f86630cca249431286150a5a1f5429a84090f960d0c01a84c7037606e40a881870fc2163427c85550a56168c22b844f9336067628f850d0e1d061e0c387cd0f920b4c31687d90b36167429582030a5e110c22784a9033a11ec266861d07421f5c31a84ff0ab514d62c3847f09560e844e3855a8a5b1c5c33286150cbe249432d83530fa61c6c3f0858d133613e41f187cd0f921bfc112851f0a1a1c3c20b84810fb212d42aa855b029a14ac29a852d074a168c34284430ba21c7e05783cc8e370b4c4de471785160894184831105960b4c09d87e10faa16942c685a709da115c387851f13311c3e3e783788e1315ec3b944e989da15221a9c225078e1644145825b0e12198c332861b0c2a0d4c2c6870f0faa1004274470f87821f2c16f899a86a70894169862d0fb20c9c3e5803507e6131c36f87d5080211fc49f83a10fae0c941a9470986220c2409d82cb05a61f544e087e08df704ec09687708dc708943e1859105160b0c16287a50ebe00ce019812d01320c443318601100a27fc3f446e18fda0de236fc22502760f0418746c787e228241e6867d8cb617f233bc8e3078919d62bd88b08783199c35686630c3618041e04641937a1fc231dc4810e2917b62bf85ec8c63109c21586848c5b0b4c18485f18dca014a2f6c7390bd3096c39b45d58af61d322b0c52f0c69014e299859a803b014c00e888b11820e4e2bf83928a7f120445b436189be02d216fc40314010076029801d101615fc38f401d80a60074418894513010a5645a84811159074e02b85ef0c5a18340e980df04fd09e6223844d1265087e017813901a1087601a84c70375027e24088b4811b2644487401d80a60d8400e823f013e16442c6828b09f215fc389883910be20944c987b1057e05ac3b68097048218ec3208631043a023410f88870a26266a046c2e105be174c0f481e7008609e40e285cb14520232059c1c502ad027e03c82950b22163414582bd057e13e42bf883910be22343d8876d02d6027c32289ed110a1b7c29f821f0166221a29fc0970482190431881e903ce010402181c51452093210ec21d008207a2274c5610b0d0a562bf89930f6205ac04f86450bfe1ba451289ed13ae167443f8885014a110c51f884d0b220afc3b680970c0e22042008478813f264c3d8829511aa09044d480970ed901e62bf8824803b027c27489450fa21e8c2c8828b057e1d7403c89e30f960fcc00e44e9813e20943d487c70b220a2c162807913c6207c1f9867c813f027c4c987c68833063429b824b122a166a1b0c73d128a2712059c54306261692029c053048e0c0c13a40538166014a1a7c4010b0d02ce1238303047e09c2044c4010e21014e059888b0eaa20643ef80890f7e0a3c029877b0bda04b404c86fb0ba9014e3aa82cd0756197c47d8a251132193c14786df0cce1ab433186250c02249410d8879108e1cac44580eb069e0f74201840110b6229401a813b019e0344054809d00a61b8a1a7c2cd0756197c47d89ed116e222c49f8a30867f009c240836080a7251c029829a81130b343aa888b01121dec09680991416197c33188fb0c0228944f689ff113222dc42d832789a602d620185868113222c16680b5011227b445b84890d81040601a8225098e283a044c3dd05820b343aa88790e56222c322864b0c8e186430286170dd6022445284010812226442d80b114d600d41e780cd0886033c19c808f08f6049409b88b701fa040406a804b009a0ef42a6820113be2312100c59b04fe080427480570d8e14fa044c8fb0cbe192c30b860501d60b343aa8879108e1cac445813b061e088c10b822501120c9c0588a6b1412112c049809d0ba60cfc2e543278d5a18141ee8879108e1cac44c840310b600d44ff80cf0126027419f8a7c8113191c375864b0c0a19242eb86450c320f7443c88470e5616742cd8449089a111c44c80570bde100c363860d10b6022401a89ff04fe033c04e84e9145214fc0a989e8816b0784166875510f2211c3958247069e28944f68899016a22dc01a83f30b0e24fc26784ab115e22f41928225141e229423c8443064e11644624327859a27b451289d704960634193836b8cd20c3a1a7c2cd0eaa192432588fb0bae17e430286170d5a197c1a788c50b0e0dac452847908861164535889886d712ac43c88470e5604ec1f8830f042e089445e84cf09be135c45b885b115e064401a89ff093e) (ReplayFast.packedGroup 6 0x197601a83f901a1008600486990cba00841ed4b0395f6260c1168b028b87170c336832c893b07fc0fd849c960b146c1644941887a14642ca41438a86250209fc143027d202640488cc827f04fc03349db94b22bec4ed4b0394b20edc4d24b018a12163a565c41d14ce2b2c2d14afb8a86168c08f85a480e301d4038846c94a704ec2dd831093c316bc4f048ed88020e4c2c384d509c60d1223fc18d031223b21e7c0b107d60ce41e7836395f61a5a040c4cf0419007e20483b306c6007c03f808108fe11f420e8a5295ff04ec4de80cf0bb61bc2106c543130612a4244820d034124ee2ce893b08d52bf60588339079d18ae0dc893904a1179e049809d0b8d05ce16a864d0c5606dc0dc817302ce088c2f34afb8bf2127a57cc44b088a24ca085c10b01a12bde29b852f126516b649285ac95eb0c2c4f780ce95e713542544af18962233a577c3a708d904761eb811d07a52bb62928594823b047405c4aeb8a9e166a574c64b0c2e0f32573c34708060d12023c5d90bca011a572c30f156a155a571c2db04320c3a319c5eb0c660aaa570c51b15bf0b0c2c74add84360c1a1dfc0970c0d08262b5856304120efa56dc3e909b62b6648f865e95af168c2d28443059611b456ac917061d2b4e280855495a30e342c84acf82760c3a566c4250b212b2e17885488d7714ac2d1449b89361aec30b83ca857f0afc4964ac984362aba563c51106f12b1611282d914461a4a561cab50aa92a3e47d890314e519f61e6867d0195204654788110af6202a560c12f01952ab619c8aac91fb27b447e830e957f198c183410187f2040255ec22504392aee47881b89437286c1884ab985420a4c3e24ab7861a156c55ac6150cc9083e106820f0b492a0e4ea86c09233289448c8a6a845708d411549018b0e133c26f834489b716dc5414215842a2ad2266c40107a50e4e2008a4e842b15ec45784db10b608543028aa1072508562bf86290af622bc26d885b006a133445b8901117a12ac3ef8215106608940dc819104b61ff205dc11d0175179e514824e821303bc07881090092179c2f545f3893a126c0c785f28263181435681308be717cc19d4ab58f3e13745184ab386a622ba558c20f0a910256014809501a102ae05780ab11d92abe0b789eb0b9a1882556c4bb03222aae24f86bd155319344f64a6585ee2992539c191093a14ac539824a954f18043554aa589760ce41a883a10ac614ac24d4aa382f21a8a23fc3b3081211fa550c099025a27fa48cc6170c95048e112891881af035c09180ee926b156c2aa83ad074a24d254fc2e3137a2a7648a8a2495370b8c54cc9ed152f24540294a9589021214390410f92d61f5a082c105021e11aa170c0ad05c12a4e2a085a2944311645104a91842e0b6c1844a8f890a1c1a546c29305321f1a366c6cd11392a2e29d859a9513088c09b83108d9b12143664a87848a060c3d2471d90d620fc38e8932803b049c4c7801c94430ffc23c4a1f84421dfa4fdc03101a106d60da85cb12c300a44fd494b81be09f20dac165031206d218ec24b063a093229fc02902e606ea260c4c1097214fc4574151837605440dc4127803a049c48dc57111150ff60b181ba85c30b8412643ed90f60de2093c01d024e202c1f684c1098a220c4c3888687db1d1c2c883ed110e0ff436e88eb0ae60a2c15d82c3058a20943d8891b0ed90ff62c183fd07ba0fec426894b11010fb62b983ed05760b0c16288250f621db41698a0f143e04b44b0865f11020f744928479088616721f6c88d0ae60a2c15d82c3058a20943d8876d143e04b44408a2107ba0fb423c845910fd2a162408884950704ec18545738ae61f42540c2d3044a0a341844a7f90c20de233fca7d0cfd04ae017812b01a129ee28d852514f529f6289851f14f721cc1bc467f915621b433f49c58a36271253cc3b308f529de3dd85130f6d29d63bb85130ee529ce16585a494e311ac22185a2824f15c400e410d824e043436d4a6f805e04dc0684a6d81d6028a172c55b05ca0eb42f54a5d8522290609a830a941f0b4c1d54a05884e11aa4fcc019002e033a4f3c16304890e461c883970ab1278e1be837b0789271e16182c50eb5271629088aa92c3131411289610b0526d61c8839508d925164f6820088a3171c34e84508ac3049408780ca85cf113417342e58ab615541d28560805b0b9429b859a803b00743cf879d128a16444c9823f05860b1401649a98f1e0de24c9c98d0f2126464c88670930b275c3218a08928f02c422486c68c3f0b34185865f11f6193c49289d7049609ec13e80330b3a166c05480ad0406055420d80df0336187c3064945936a096c3c0403385a6014a00ec01d00661ff444588c1125715fc12d87de9203135c51843c1844a04ec1e0831091ab22bc24286c0919705e4360486f82fa1b0241ac57f0fbd20862048a00806700cc402481d88da153c2cf44678ab2119c2cf48178a5e13ec2aa42e785ce1672409c51312e9201644487a9812225d2364c53300a61b242aa47a78912243a3c2c02701a11d5e2868594812312144874033803a00cc3f7825b012209744124743857e1db2048c80b0e8e024427f888681f70b4c50540918fa2266c11287430f6205ac14680910b0e24fc50084ab110a2134316821d111a175c312858d0cca1b2c27c83090aaa0b2c29585a48123)))) (q (q (ReplayFast.packedGroup 6 0x17c470406780be019a469c05f11a528ae02f804d0011278602f804d0d8126fe21b8511167924462c88ad10b1e26dc21a876b0a221d6a43ec87d0f7923fe1f883f310a104761a0811c918f15ec448486590ca22aa43ec591087210d45a18b4490f7017c026890e90ef135c1a748738a562b0a438c8c1114a100444c486d8b6a2aa445e4869890e2d12432c57b110d21864e287bf0a2e22f2425ca7b0b1d208e0d580ce86fb11ac1be846c8fdb100c1ec465785a60a34185405f80be195a1cfc44915d1057e0af830e80bf218402f8267073d1f3e007890a8f1f0c7c1af4745853a231a2a9c13d044e0c42281c9110aa91336006890a80bf017c3c74467844a0c2202fc05f0cad0e7e2bf87ce873b288c18443998dd6119a0d0c1ed0489017e28187cf04b60684434839910ca017c43688230b82089428187cf0fda154c16c839b04d21d121cdca2b159d0e6602f886d1046140c3e7839d073e218447f8403080e212c3a286df059616a443e82d904b61fb20d0c39b073a068426688648343140c3e782690e8a21b412d85530fda208c0d283990812161442581a1079e21c21ccc05f0b6a0b641128399073a11f40908a2b061d21b628182630f9d1566240899a8a0715fc43042bb853a140c4904239856e25620afcab50ab101963728b0a80bf21dc436857510f6057c02f882310ee21b42c782bb137d017e32b815f10e60e641cf805f09c2158a02fc30310ee21b44f0887b137e057c439806500be0e641cf856715be08e24f0cb6710ef195c0af887307320e7c26b85628caf21dc2b7865710d923fe1cd839d07a51ebe1668a5c86eb0a7c5204373830628f21b6c21b14a50c5e09e85d0847b0644128415f82be2cb443b415f847a0694439837306ea2cbc436867f0a2e0fb426b87af06da1fb418b887d11fe057a18bc06500be0e641ce839f0b5215a418b823891ff1204438819111fe098c41148ff84360a9416c88ff13c10db626b81a500ca017c12e82391495057e2bc87ce8047057c01141a180ca295424481a0836f05c40db423d90e60dcc1b6851714f608f45b3c57510d90db61b6878e965b0dcc1ba856d0ade19fc43d436d965a0dd41b685290caf121432b4b2d86e60dd433f857d0f9e099c5964b65825a28ba596c56f10ed26fe2be87ce9243086c0b581e68db710dc49046cb8afa2cb22a9c39f073a168c43e42b5881210041a141d5874e154a0bdc5751105056e2bf87da809b056c15a89bf03aa01340bd8b168a1f029436d435d88060d72233c6630d96119c187415b82b60ad44df81d5009a05ec0fb848b1462222a0bdc17b0a1e07da5b1c7db044a1e025b0c795044a2282563c22515c901364df804c89171494563404d809a122a5acc7950f161e4c5ac879896bf1f6c02987d88c8319043f94b5d96ba2d7c45484b511552d7e25884bf11652d763cb879b095a1e625adcb5b097e131c4294b5b9156130c42b4957812e04b44ab4ad195a2163a5acc79b09361e825abc2e3049526fe15a80e5137d2d563ab85950a3e1b825a9c569070e159201ec03d010d2d46122817d0d5d2d3e09c802f019d2d360b086ae969703941424b4989e20a0a57ec4370b2117ee2c78941086e142437040b78bde17ec05b4af991620b643fa45ad89b616b432f4af79372221a218c6cf05050f96218813508920f9449d43ed8a2a141c1f64aeb8c86093255fc625157d2aae0c884b115551b9e26186e695c7033c32182509553161c26f84cf068a2b8c3ef826904b604720b9c191006a05cc5544ae38b0e135c2be88ae847b147428583ec828b01740a2423b8476017411e49358b662baa172c5b305c90516012814487230e4449a461f8b6a187a40ec5b310392b6e2248ada95970ddc5654a83872e2bda23fc39515f10fee00d847e81570064055410d87f60432080c5c1020109e61ca82788d1f0fcc34745c38636170a540c2b515051b7e2e086de878317041e046f58b6a2a02093c1a5024d04ce09986f48db31be436c43e187c22bf253ec5b515c5007e26f801e92030094480471b8b6e1c6a019c5b5006529ee2888a7a94ef143453e49c5938a29da5a3c7af06f12d1643b837895cf00945734347804a0d1a1a2c02506892d0e288858e958302c41f48ac0968327bc0654b3f856616421e7c19109760f3a59ec87d06f11106331830e828b15241a283b508fa11d40a284409677112448c4b39812222b259bc7a711692cd614181d5121d0d661ed835907a92cce2b887dc868700941a14593887a164a598c4dd1335126e259853309351a3e097842d0d1e026450343a9875204f42374b2f8af621821b8c5a70b4608442a4837106ee13b42c6858f058a10fa55bc5c102760e9c55b4b2d8af61f42595c4a30b452ca61e885a2964f168c08f8460964b13cc2a44b2393421f42590c57f110114f616d853d0b352c7e17189bc839f15ec197827b0cde073a58ec2b305092c6e212842d13621d7a58cc82504421ec258bc5750aee220a58ac5770fbd23462bc85750fad0bc617888d0962715dc3fe4b118ffa15dc3f74b0d961a2c3c44083e910fd2c3e1f883e3111d2c363a3874b07be1d22585c5b71379252e2f7860d12952c2609d865c839f1a0c0e785d2960f16ec2e088bc8143028404b87468ed71dac1bc449b86720f94224849a8c5b16d4316491390ee244a4eec87713b9) (q (ReplayFast.packedGroup 6 0xce425d8363176901960c283dd12ee16dc03287830f221d6416c842d026a304c20380d30f2501960c283dd12ee027c203840d00ca0c5c58882d90b6e233443f83e51099233609a85b7085a15dc0698898862f2f5c3b64065881a101c1ee831700ca0b643f187ef0fe215fc3e182b3119a1c52032c5b7155a21fc0328a18955b04d42db842d0afe24ec22482690fa5286609a830f0616086c112828b0f622594443491b977225945b14317881a101c3af876d0ede1d9c16c8aad0eea1204384412982520c5a04fc09f1235034e224893a813f06145e48779026a26045df85b712d2027c3de82c301a6286204fc2d9043623f404f4bc9977e0b642db83dd0ae215bc441848116a12efe4bb8c0c974322dc5c6c48114612c562bf8b14919b1fa424087f7093624b43fc4831919a1dfa2d8c5b70b6220c25a8c889181e2212543c57f0fb9263e5c68590830b0614440898f04d2264e2bf87d4931f06144d740fd81ca03f2244c2d913d906164bb8185080e10341348bc90912264a4a7c59115a2163c21b85091351122624487ef10fe213416c8aad1287156444244898ab21222202c4050f5919ae28887a48913122416c840e89130e742078bdb155a23a2207c57f0f850e762bf87d282fb0ac4122817d0d4506161ce81850f4d09ce0bc890e830b0e744bb8273090206141628bd4830b034c0c24405809a19aa0c2c2450ae22a8c2448184873b23944b98977080a304c1ce8a8707ba250c4b4439d92ee0f742028c1304e6034c4c783c7081e25dc54385b701a60f744a1894f0ff615dc46082c517fe0e724c7c28b16a209140be890f131e250e2db8ba11775101620288e5916a1b762b88884880b1b744728405177e250a36ac2d90da91b764bb827301a60f74603897312ee1b7460984bb0b6e300c2c187fb05b23042601cc0b05b2302236ec97704e61b743ce856d0f3e0b146014c058586286236ec4bb0db91f8e16c82d30fc51b762db8a870dba160c4448c05058a2f2a543c2d918191b7636e88eb0b6e0c2436a821b150e0b043d24c07980e25ca608c4bb0b6e302c2c18968980f301c6088c13932e1e42608c5b712ee30344b482d9181f1b545dd4c0d8ff615c43f74c0b8daa302660487fa8dab173436a4c098ade1fd2603c28b180b09140be86a30ae2243a601c245180305f43384bff843628643de4b5185160b645a84bfd8cf2206a5fdc56f110525c64b888ac97f30ae42c8858f16922e0a1efc3df124d2fde15b87a297eb15f44554bf38afa1dca4bbc26112ed2fc6112862c97df11244494bed85a620425f5c7c50e361f4a5f4c2af0f7d1c863dc804d0e412ede5db87d8935f26bc4514be78aea22b248dc91b17cb2f2c4444573847e15cc11f853c92ef2f94444825912ed2f9612c853c8d33121434c4a05888e28125f1c02304a92f8629981f497bf15d44454bdd8afe256a5edc7d90afe22125ecc291051a1d724b9c97310612f5e2bb877a97ab15b42b788ae930314f42b9c8890ae614f62b8898084f316dc2cd853d0a7209e25e9c57111852f46440857b0d992f3e2b888a2979b15c45e5c57711812f2603c87c6978f0b1c4b24bc58a122cb25e1c577116d2a362848a8c860b1674182846a97830d141ed4ba197421b525dfc57110fd248614e89209777160c2b884b91109057612a815d05050a5e09a8a5d06160a5c3e24bb997722eec3d18bbd85461d725ddcbbb053e1d6a07ec43701f92eee14e821b0611246e2b6891a97730c24185821b026a1d6a5dbc48912b52ed622483ca97672494585883a830f174c0c38217061d2ec602686a2933b26743ef82a50f45269e4d387c5051e1e8a55cc12908d5200655c88010fbd0f961f2888a975f2dac4404bad8aee22925d5c17b11152ea62bb885a974f120433a4ba58aee1e7a5d1c9e10f7d2e864928b0a8e7b15dc2ba873c973f2974372871a8a6b086c29a4b9d95a20de2243c48706f11326243876287ef13241fb4b9b876e29625ccc81110f721ec3de4b9788ba16aa43dc87b0ef128760e48a1c972b11742d14b93856e163a5c8cb8b0f692e3e2ca8b8d89062e0a042c563010a15925c5c51106f1293e2008901149d2e262008459069e168c2518a4e970f11842d54a8d886e2cf226ac4d509c60d124dfc59115a2163c3be89bf0f81164e292859290671a045a24801847e20cc54682a1100120ce5c38832852f0a5c14f828d0ec10a66445829910152e1e1468818970b2094146880a8ec710dc21e86e0852f200414b8762970710dc21e8b4483e309fc0e081f097030bdc12a4b7f89e62d125bec3ff08f92de621c8b7896f715041bc4b798a3e16325bbc48106892dd62a184d10ac52dce28988e0898b08942624b7189062d12262c4c511e52dbe52085a70b4a117c2a2806696db0d141e94145828a019a5b5c57b11392da6440843b0ed92d9e2c88511086e29fa506c5c114192cbe4b287ac965b10dc1bc4b038b760c2a55ac22114d304ec2e0831094ab29543c584af0f31295626184b110a91b8e4c1854304a612a218cc3190dc61dfa529c34114d1293602686ae919b01343384679809a19e202fc05f1199013602f804c8917017c24549db80be276a09fc05f027d292e02f8b028457017c115437980be0de2041c05f0105290602f8a4c9387017c4e149a580be2692156c05f055908b602f822c91c3) (ReplayFast.packedGroup 6 0xacc14181610d710c2614582c30612086c39a45e385b2096c39c451f80f20e6403287370a3e15ce13387328a3f0e6403284318baa01943a580790e6e16dc12d87390252258a1ccc06512a50dd627180b4802b00a400a42418a3e165204dc3f1078a11bc068807513c60d341d780370bc61a2a03cc09b00f108d630485ea82eb166c414859c8137026c4d0414b8052034204dc57300ca15fc3a38881027616dc04d88870296204416986570cbe199c49286ad0b3614ac4bf84d70a26161c2b183dd074211bc2128986829722042db813b047e03fc3b68097053e052c15b87b10a6a1e44270825f0fde0b641ba865f13362494585859b0a26261c43f852b0ac60e1405a8565046a0eea0a5c0ff0eda0a7c04b85b7027624b44b288830f6205d429a82410f2218fc12f86630fde0b6426d40ff857219ea04dc57f110216dc0328747027608fc2b9809b01fe204432b865f124a00cc4a140ff851616dc15b82b901fe1ec458c876d05b2255c3f7816b03b5026e2bf888100ca08fc2b9809b0eda052c40882d30732250a0a5c76d110216dc3a380ff05960b643f78431053e025c09d87b10a6a076a07fc76d0b6e08fc1ba865f124a246a07ec2bb0bd9026e2bf80650e8e026c4088881027616dc32b865f124a00cc39d404b81ca03f407f804b0295026e04d857f17610aee25a85f2813715fc44085b700ca1d1c2b987b1163224d416582d905a60b7416d87ef1022274c142828301ca026c0edc25f0f21026e0e0829d11022ad4330862f01d604ec42f871302d614d449082bb03ca026c27c80470b2a01a421e894d03b629fa49ac0650afe1d1c11f87b1053a220455a865f124a16dc48dc99b00a62a12473c59115a2239a0ecc51103b207ca473ca5b087d233625e84bf12150e9621583a508dd20ae2db836a903b16dc187836b089a2072414c44d150514e64a08591178a163a143c0e501fa03fc02581ef0296044c143419b91f62494125859b0a72066a3dcc7b90b350c162db8447060919e633c87c080cb019441387e104d2019451988c2904f019451b481f8572164440f8ad11659207e58088a089371fdc3fc87f109361fa2402c9ab0ef1167e2b888c080cb0194137859e900712f428083a710051f9621b848314fd1f1e2268ab88f730c3c23781ff00ad1e1e09e830f00ee11ba2cfc0650ae6167c13287d08e4b10f4241870e861b0884506891706191bbe48b83de8b3f15c44024397872e0e542cf40fd857203f236bc13505460c2a2fdc50906f117c64b288a082530b6454c40658be204a441480650dae16d413485fb13351b5e094888116d617c4094897700ca17ec41487950fe619a616c8a99148d17ee49788a08be304a44d741178506045c14442978eba0a5c3ae813517720c3c15b891a897304d4153830a835b16dc5cf4129825206b425c82690f8d12e603c81ad825206b43c8857f04d21e021ccc5b70be229721b5ca830b3506b60948065073206b41b584890ddd0dae1b586d70b6e0b6450c865f11f627b439d436b86d611242218135085a15fc2fd866904d20b642db87d90fa612e45b1830f0cbe199c1ec86ad0f961bd61f78a0c8cd30b642db8a990e3517ee2bf836b0e2209a43ec84490fa6161c26f85fa86d70b642db836b0cd228621b5c57f0dea1c6c16c81350b6e08941b5471b84d21f6a37ac57f085a0b6409a85b70e2209a42c387d909be17343e586a707de11aa08bc11701d117ce2998225089211342db830f02be197c1d383ad120617ca339c2690f8517b611285330bda0c3a1ccc12907321db42bf82690eb90e6609483990ce61bbe4d086d6891315fc2444673873215fc09484898aee09a43ef4407927e19ca1ccc1ad05b216dc094806509120e6440886ef0de2167438d844310fe09a43e88407110e2bdc38885fb1109101e20386f48ddf0b64475864d13da221438888870dea1b5e13487d08733122409481ad05720e64443867b8b222b442c784370b07142453f439984d20e644a14489825206b42db80650afe1224408867b05b2160c47d865f141e09a436ac4650f461abe4b287da8b0727b42c1467b8cf609a44cd467b902216dc54d826912bd19ce13487d8891315fc09481ad05b216dc15c826907ee1f6c2448a97176d12261348489176d001604580048c731ee44b288b28bf7110c24c8b6c8b6322ac4b287b6809b01343924399844a0b642db89ed0a6612d432383988b0709a425cc7d90e221f6a232c2c5058e1e8a206c04d12b50fde4a085910b1e10dc284870e87cf013433d41ad825225dc0d687ee87cb25943fc42298bf616420d6c97704d2103a094c9730252304a02bc07700ae24d431c8228825304a40d68968867b11241ef41ad812204a65df85b10ae204a40d68bfa8253217c38982d9025221fa0d6c3c709020f92094c9bd07ce112416c86f10dde1bac475864d0c2e1b5c5dd83f70b0612641e5824b067a06340d6867302520c3a203c65f11f6290c4eb43d991f60f621f2c85f0e260b64442819109721b545a883f70496192447d86470bf2197c375849f0b3a0cec22684650ca20c3c111818687b3239c1ec436393ee093218bc07508dd06163d289d50d5d027e1128ad515dd0196032809f164209a43ea40d3925a228204fc9af00cb0f744bb80650fca1e1c4128973080e1034413881f0af620ac240882d0322))) (q (ReplayFast.packedGroup 6 0x29343af401590621d62001c13b07e216dc001801500a22764155878680a3198c33386010d5a0c5c06840158b6e0fc409d800f00a2160412d8267103a00bc111830f0cc6199c31286ad07520f940e084ca801f089c1d68a15061d000e09d83f10006006c12d87028007005440885b7027601d418783f1127611342238395000601dc35386b10d5223ec49285db11c6166c06883c503fe003c18d85d30bc2096c085863705361afa085c31b001e08945418321006d01de13383f1027616dc23780150006204403a830f127611341ca825b00ee042c3c1863703fe07ec2cd891516ad042e2db813b00ea0fc449d844d072a16dc09d830f042e17bc30680fb088e0fc441f89850152037c085802901a217f447d864f124a251203bc5b702760c3c1f8893b072a08943c18731130a1bc437480a90bb6238c03b80d1001e0f12001c8110b6e04ec03a80fb061e0fc449d844d088e0e5404e809304b6099c0c386a711f6193c492859b03fe000c2f782250c1a1e0c36c80df16ae055413f418787e204ec2db846f04b6024c04e881100ea24ec03b810b903a07042db813b061e20fc10980fb089a111c1ca8217030e17bc30680df021507063d589651085042e3288449089a0e542db882907f6191432486470c3217e4375820104fe09e40e083a30676127c25885b1138a24b449a81f30f7501de2db846f061e24ec2268447072a086411283a50a9e15442e886d90f121cc434286e903a213aa03ac3f11276113422383950cbe198c33388fb0c9e249430086ad0b3627e43a08099013a024c03982670007096c1f28b57040620a4001836903a501ce2cd893b089a111c1ca8537074a14bc0ba80578006074a00ac13b07e216dc03a87850c7e015c00a807700e6042a155caa701a1015e37e826712ca1be41128722802b01d43c2827704b6099c09d83f10b6e20fc00a86a70d621aa447d89250bb6238c1cb80d1078a0c6c483401582760fc42db89b508de1d0426d80150efe25943cd82190dea015c37886e90bb6238c06887cf0789005641f813b07e2162410b82250bde196415583af06ce278c1bd837f0d1a1a4400a863991f60c721d7c5d10d160fc434483af01a20d4c30185b10bae12044f48638920f003c49d859b088e07fc48385d30642178418e8036926b24b40c187ba8e830fc42378a050cbe1984331892511c618043a0478582760fc412d8267107e248400d87850446089c40e401b8032005c00d8ae2924304ec31fc5b70c7d1e16133809904ee04ec2db858912421a9c358892511d60e5c2f1878510392486047826704ee04ec1f885b7136a1e1448dc9910efd1e16047826704b6027404c8589042e08942f7865905560c2c32f88fb0f0a20a241fc7830d7f08941f240758b0204ec1f885b7061e197c33086630cce23ec49288e30c02189435689f90f8e11bc41f83a9075a01d4068808f04b61e141f28267103a132e0dd81b3032206242f386bf0af6132a41fc3f108de28144fc883f0e81241e1cb836b10511d061f889f9072e03441e289e306361d0241fc3f1140a0e5c047809d04b6099c3c28829074a0daa414c3e5063a20763bf89650f350f961f287a4818306340d980c104a11e163d58c050af620fa39fc2570f39010602082d305961cfc21685710f0a20423dcc00b008d1cfe39f81350b6e04ec02082d305b20b2c1cc85710ff6204458e80d504ae1e7410d8bf90ef202643a4478597f21de23a4c2a30622241c077473f80820b4c16583990ae220443de8a57163a164420f8b8315a210fa344c5d10d1618dc01a83ae80831a242b88779085a04d404c8727108a21d409d83f10b6e1cfc15186d70cbe19843318667124a184447186010d5a03c41e280d1140a1f1c237838100821d061a681750d0d1cfe2b887bd12b225a239dc59116862e0a398c5b70f8e1ee2344c57112d215c44c74687875e1a24343863515161762392c21b0dcd0d962b88896867b15c4393409b85161e0409d85b706ca1d7404d87db067a1bce48b830a813710b404c813b07e2153418586610cc6199c30888e30c021ab4078809b07890d961458781027603ac15c846510220d943ed861f0cf7097c3e14365902204ec1f885b70f9a1f2437f830b04be197c33387c311f6193c49286ad05c2275c5ab80a90b362fac502827d04f6080c1b080df03921f2c306860f0c620ea42f7433d885a026409d83f10b6e281419e87c708de0e9450687d3075a1f2c20184e30c6617f43c283648caf23ec201825f06c61f0a2b9c4430fb615cc40889510f46269c110862d12bd15ce36d85728c7f113449d46338b6e1f2437f892506d5178e09d85b709b60c3c53e82210c6515ce0ce87250b29026e008809a8a7316dc18782271039147e3e585b710222fac169840316be294c2ce4109813217fc300861111c6198c07883c506220c2c5488a8900220e0410d8108857701e43ea813b07e20aec4cd43ef925a266a07ec5b701f90e6603c896b13350aee3ed87d50b6e1f3437f893b0576257a09ac06500f21cdc28f8751073215cc1f7874b035a1cc4216813487df1d2c58683ef06c21d020d6c2c50a7104d62f1874b0b6e1bcc39f85890c7e0b14159830902921cc440881270cbe199c09a81ad0b162494356893b0e92166c23783610a560e843a0856307520e8c26782790e9d18fe49685d48be7) (q (ReplayFast.packedGroup 6 0x96c13380f50aee000c2db83030b3201943aa87330e72015c18482c30cbe1cd447d816f13da262a07cc0f9086e017c24581d703ed015e181859900ca099c39985770eaa000c02b87510606166403284310e65015e4b2892d065500062128057084e10ac000415582aa16dc14584db0cbe249417386630c4a193c47d88470ef61ff406082c113ae2d5c3df827d015206a40da880681eb0b4c40883030b3201940018577030a0b6407a899704ae30321b4c7fd06cf095c3cf40f58b3216dc001857705960c0c032818506ce167c1598571159a058c1598245011e2c7406a813b06d21ef410d87490ef203d42c8436985662cd21b3c30300ca17cc3aa432b8e9a05bc39a418585b20b4c0b185991022099c12d87fd0f060acc12280a302c60acc12282cb163a039407a818516aa05bc57c41f98a2e135c0fc40b787e216dc0c381af005a2b3a001c599060615dc0014019803202da190c77307ce1eda001c00302950c5e170891505cd080e1f881fb8cbe198c31c86010269052e2bd88d4818316dc11180c0826b02740a540c989ae1f5a063c40d0eb9030e4f0877a817f21bc122400380ca04d41cc800303f602fc06182670f2a04b412d87f301921ed4151821b060e04b404c86630c0227fc32f88fb107a219c0638a6f012a0c72064c795013204b4161820301920b962da85f0840725945b040c9861e198c30089ff10a2031c1148203016222841b0888e818f0b9458640bf83f6000c1cc80c304ce02fa061c2d904b61fca05fc00307321dc416281fb026a0194063825b017e16d40698b6a817f1fcc3ca821b0ee202fc58683f305ca0c3c1d580c301922044362881f0c4204a40dd889f097e2912172c8510cbe198c31286c5014a03140d98191055728fc44f40bf8fe61e5410d8771058a1c6441e88670b120aac0908137024a02fc172880f003a0a3c1d58425086e10f432f866106f223ec327892511c6139c4fa829b04fa16741e285d108360cac34242e58f2a1fcc3b88201103d090621e8240855720f4433830f0cbe198c47d86010c4a0aac017802906390aae06781bb036602940588191111e227c51f8851043a130c069889c84532d0418740c78f2a1dc43da8bc71142096c10187f2817f027404980c7017e0fec12889390365080e2da82018252227c2408b6a83f72f3c001c399026a000c15981fb102205540ffc42d01320b4c09d83f10b6e02bc5054155858a1bdc3b28769138e0acc40882d3051604ec1f885b70616197c33388fb0c9e249435682e70b36281412d875f13ae2d5c054827b04fa080c0aa81c901be182c306860f0b9617bc318809d00a107ee1cc8003026a0b141598041058625b45f681d3885a026409d83f10b6e074a020c5710ef1006e1d3868e8007010409a83990006006c16582d905a62044141825b1699006e09d83f10b6e006c04c842d03a71b5c057c05100590156133878280370fc42db801b011e02bc0e9826703a2061c1f8813b0b6e086c02a41d38036023c057894702760fc42db8221061e198c30080d1019602940e9800f075a061c01884250b2a13e4572853304ce07ce3c9878b147e1e620e9c08f03e102be057825b038102be00d808f02760fc42db8221061e01dc0c3826704b61e0a03bc13b07e2023c3318601019616dc33386ad074a28144fc865f124a099c05285b7072e04ec12d87e70f0603f441586df0fee02bc3f48a3f0fe100b633386ad02760fc42db863f0e81006e09d83f10b6e096c133802d00ee006c0e8821b030e015618786630cce180435680cb015a074a00dc3f10276006c4a38267048a16dc2a68221061e197c33186650cce249430086150d5a0e5c06880cb140a029405681f100aa003c0c38031084a1e243c9878b0b2a100c4bc84f918022d7417241f182760fc43318601019602b42db86670d5a074e566874080ef099c09d83f10b6e1c0c3f387830382086c0c3830f0cbe199c49286ad140a0e940ba402d84ce096c01681c103a22b3403b40c1872e0c7203bc13b0b6e0fc410d830f0cce1ab433186250c02006c2c080c1005e2d3c0d983a9014a02c40c88077099507463cd894f0eb103061f88921027602742db821b061e197c331866711f6249431286ad072e0304502831d06ce0da4421892d0af61c720e0c7f904521d7a016c267044207041e185b707e204ec18786670d5a0e9450286630c0227e432f8925001e1f1c23586f508861124016878902e900b6492812906d620ec41b802d108107062db83f10276088418786670d5a0e9450286630c0227e432f8925072e099c12d875f0f0603f43fb84c90b2a13e41e187830fce16dc18786670d5a199430a800f0f8e2a0c2aa84bf1491000e020839900060b2c16c82d31022061612d8184830f04ec10f822301ef1804220405782760fc42db8227061e197c33189250c0226f4019859d08860f0c06880cb043e00c405282670f161e643f68792805b100c1ec4003826a0e640208079159a000a000c13b07e216dc0168001027616dc2c4830f14fa084c112825b04ce09dc2db801d0df21e0c3ac877f0f121e3407b8985015a02a40ba85ef0ce21bc430681790caa037c0f8402d82760fc42db8267030e000632f86630c9e2494300839705ce166c01689f906d614bc0008056830f04ec2db830f044a246a03bc841107628fc41b40758f4a) (ReplayFast.packedGroup 6 0x15e09b85ea80970b0c5d6400380022f3c0008003009605bc44e80570b5e16d406988a480af0004001804b02de22742cc830300f21f5412d87f30aee229433480d2809700043da8577114a0b940008577114a1ed42cc830300f21f5412d87f312ca0804450402d8aea1b32009c6450bfe208c128400d8b320c0c03c80010faa0b643f9825b179d0006000898106061664032807900021cdc1f8813b0f921bfc2bb87df000616dc009802d0f02026c1f787db001a0554110865f0cc6199433389250c0218543568a05074a012c21289cf00ae034403983ad006201c42ab87cb089214cc3e986570fb101ce2db817480af0c0c2cc806500f2000439b809d012604ec1f8857700061f7c009802d01360fbc3ed800d02aa197c33386ad009610943328615044201dc3ae87cd0f921bfc2db8057075a155c236852f0ae618c43eb81690b9d015e181859900ca01e4000873702760fc42bb80030fbe004c016809b07de1f6c00681550cbe199c35685b7074a281449287c90dfe05d2025c5b7074a281400780a6801b00042cc830300f201942bb87df0e6e00b4001801301360fbc3ed83f102761f343e486ff0b6e1e8c02580731022015c2128427085625443eb800d0cbe198c49286010a3e27ec0ba400d8f0204ec3e687c90dfe16dc1878a7d044e05d437886ed0bb6193430a80d1001a02bc170867a815f24cc541890b119a13ec0ea405787e204ec02b4073809600042cc830300f21e8c00180650e6e15dc3ef8013005a026c1f787db00ee1f3437f827700e610944a8899a80e70fc409d85b70c7e02bc00785e2809700042cc830300f21e8c00180650e6e15dc3ef8013005a026c1f787db00ee1f343e486ff011e012c40883c301260fc409d85b7001e02dc32f86670c9e24943568072816f0fc42db813b1276111c226800f012629f42f586090bce037c0a9827f0ca6186435686e90e61012e0008599060601e400180650e6e15dc3ef8013005a026c1f787db00ee1d742c9804b084a165428882870e1d012e2bb8599060601e400087df0006019439b8013005a026c1f787db00ee1d742c983f10276058c2db800f0096197c33386ad140a0e94053c7c70c65012e13b875d0e6e04ec3e686ff0fbe16dc181830f0bc6084c08181d90e1e10dc025407787e204ec3e687c90dfe026421680578c7e0302016c3030b32019403c8003000215dc3ef80130e6e0fc409d87c90dfe16dc016875d00ae119414582b902da05bc0b2815510221f5c32f86630cce193c49286010d5a2fac1738a0500ee197416f87ca80ef024c2e4827c80af00042cc830300f215dc3ef80650e6e000c009802d0eba06941f8813b0f9a1f2437f85b707ee1f6c5b180fd159e1f6432f86630cca0aec49286010c2a1094213842b026a165424084f90fae059c25f8817029a18c441585cf0126029c114402d834a0fc42db830301d602642168297030e00b2009c73700260b643e1825f0f01004e16987c505ba0b6c16c83f102761f343e486ff0b6e004c14582b9056e1d743d18099085a04240b6821b02ca1d2410f80cb011602ac00c4013802605bc087404182760264216874880270b2c16987c50f4627544ad40018aee03d400080130b3e02dc02089e7000501062bb80f50002004c2cf857100ae01dc162881103fe010202bc10b011e000c2bb80f50002004c02b859f0b6e04ec19e83f1108a21d43ce8779121e053c12b87fb0e761ef40aa865f0cc602bc4928601084e10ac06580d1015200342e385cb0c3a1a0c2cd853b033502be1f8813b0b6e02ba0aac13b0b6e136c0f1830e82170c0c2cc806514d9015e009800101ea15dc2cf8057016f0b0c16285710f7a074c0204057800603d4000801302c615dc2cf8245011e2b342db83f1030e04ec19e80b70c7e00b406884db159e17f42ff8601044a249447186ab072e0c141e2846f08d615c418d89e30d0e09e4192829480270c0c2cc806512a6000607a857704ce015c009879f000201dc162881103fe1d62000c00302c60914009826700ae042c40881ff0b6e096c3c183170f1a1e2437c85770f3e04ec07a800306061664032808f03a2187c060828f0001042e2db805701ea096c13380130f062cec2bb879f07e204ec0018163048a023c08581d1002a0884114830f014a198c0f8860100a20eb40688425006216540f984f90a662b92085c78d0f121be41f881d3085a1dfc49089650f3603062db83f10276003c0168a7d0bb2177c187893b088e030435386b10d5224942ed88e30b36034408583c4818304ec2db83f1001e00b453e86f5074a14e437885db099a0342009c05707e204ec12d80f50aee000c2db80130516136c33186670c021ab44fc8135140a01dc40881ff02a901de15982af05621efc0e9877a8027030402b80f50006058c122808f00ee2b341f8813b016e004c068831b0cee17fa03bc0570b6e0fc407a800302c6091404781870182096c1338185005a10b403b81c0830b16dc26d8acf03c620fa060c05704b603d42bb800302c6211c43c87fd0182204446e813b0b6e0fc40c38203159e06bc0d380d10c862d5a060c5770b6e015c07a825b0ffa04ec1f8884710f2000c0b18245011e061c009842d0ef6080c4f084db159e078c3df40138b6e0fc40c3813b016e00b40688acf0bfa17fc47d892511c6030400983c480af))))) (q (q (q (ReplayFast.packedGroup 6 0x179c02b40d581aa01bc16d87fa81ab15c406a80e980de1e9a06ac2e1000201bc0f8822503aa162405e85b5116a035440880330c5a1bc414888eb0ef20c3c21d8121024d035603788b5000207540f882b30452035417a897501d21de421d85951226115436d40e9856612d429987290b6a03ac16e8595087210d45a280e903ba002206ac1d5056601bc06a422983aa0acc03788b5096a0b8400082250b6a225c11487790876165427c86c8845307c41f184b5044a16d40968099061e08a42f6865f07922f8206acb1d01aa0aec4ba42e185c201bc2b887a685c30b4c40882cb000201bc0ea82b3163a0354170857105750b86037857112e90aee0ea81f1044a16d445a8533096a0aec3bc812d05ba02642ca8425087210d43a48b4514ae1ef216ec22509f214842aa87bd0da20a8c4758122857710ec5a582410eae2d120f8c5710afe01bc0f887fb05760b6e0848b3685771e743a982650fb904f62db82da801f04f40074017802e0aea0b9c4c302e50b6e1f48afe82731704186400f8b82003a028c13900a10b06174841882eb08e40ba42bb80d61ee215ac29d0a690aae2de84c4852f0a7c4ab40f9858e03e214ac2c70e750a1e2dd84b884ff17042a9427985222d9212cc5af10d9089e163859284070c0c4004201891e21820ffc51307d907ce15a890083e307cc0f841f985662fda0fbc45508ed07ce12c806f130107c6037895283c712d425f829483b304b404c80ca83af04dc113830e809b0a9c0268776814f0a94053404d854a0a4c3dd804d102907560378bcc837f06fc2b5406f8afe01ba0e8c5b50e89068629088e080df01bc0d0826712d506862bd81a10afe1f5a0d0c26700dd061e28d8b9281fb10243134077825a02641144057824a015a037c00100ee03f45b9806f000201dc07e898d034220443cd81b50902061c3cc41a1856616442c78ad1086a14344d441878c5a08843bf811785862562057c10f015e1d643bf83190442255a07ec06f132902be15b8b93035e14442c88435135101be000806f104215fc03b800100de03f405e801f015e20440c380010812189c2bd810b91522fc445540af821e02bc2c8858f15a210d40e8810b0382045c05181a083a710d45c581c083a307840e0c52709e2045a057c2b3133501be2bf80fd000201dc03780890f962dcc24087db16c61f64057828b034e25644d340af8b6a18b4057814f102102260da8b730902022442a8857158a07420dac28b12b205d44db872e82eb0a2c0878174811312040da81c11022256404489b702a50706087858f0b222b44286843514ee1dac2da80ae836b0b1415982c3102202240a9c77717e21dd2044c2d3025a2a8407d86010b6a198c56e87ba80df03f4000807700de054c3e5819b10220b4c044828b051e2cba044c19b102206d40e08b2f0336204404481d184b61fa2044c12d043624f45b28088836b0b1416187670f5a04b410d83070cbe23ec12d87e916ca27b4044c84f011221520a9c00100ee266c0cd881102a6061e148828b136e06d20a9c19b10220b4c2bd8187058a0b0c3b987b7025a2a8410d89f080df000403b81530f9601bc145818910220a440e0c9b70ecd0626145810f0b22163c3b384350546122c3d6406f90ae08942da88530e1a20dc5ad80fd000201dc231825b0fd20b64349865f0cc2198c33288fb0c9e249430886250c2a14fc037881105c22d5c4eb859d144a09f40c480a908361142037c225106e2124159810f0b22163c3b3842509f204b404c855b01e201bc18e415396b603f403b80010382054c3eb41c1800201dc2bd88ab03820a2c0e88811052226dc3b941d18516043c2c8858f15a21dcc21a82a306f214443db41c18b6a000405789b30ee506d6145872f02d306bc2c881690b1d06be21c8aec81f72a844f780fa83530a2c08785910b1e2b443af84350dc20a8c335415585961f8c58e82830b22163c568841f09e21b820a9c7db16c616d40aa828b034e054c40841a78516043c5de810a82ab00d405e8589015e1d7421d89bb003a048450d816f08ca164207ec57f01fa00040d3840b125e05520d3c0fd000201dc5b985d483370acc0c3c58f0b222b442848185886a0de207ec57f01f905b6145829f053a24420b4c511025310d43b540fd81fa05a4240812902d905d62c7859115a2143421a876b05462d1a094c673025216d438d41298e3600042058129080d05b63a8873902121d3a0b4c5d502ab09a44cc4153936e2f62085c7a302162e4a0a7c75d021f10ec4dd410b8a4a14442c884350e1d04262da812881fb09842f440778afe01da07ac3cf116d01de00080770aee034c24487550f3e1f7c00f885b04b61ff406fc3cf1741034e2c0846310e22aa444c401f8812240400f40c783060b040fc40c18e421dd203bc0770aee2e3205bc0c70f4501de03b85770f3e22f445b812912561ff200ac015102102be55089ef0245029e149809b854e2e6203bc5af0b6a22f2039c9dd168a01c621c858c809710e421a8868805b0884569400d916a12bc25988ad16e622ea001c2b317d100060008bcf0b320c0c03c80010faa000c1338794800700045e7800106061664032874b00f21f54006800300961ed410d828b005a229415982c510221dc437d83070cbe198c47d86011542214412d87f313ae2d9449e80a50556223a016c0010059) (q (ReplayFast.packedGroup 6 0xb0c408848100de22043f787b1110a16dc02940fb8066025407680050112055418281b500de221c4408225098e0e9c09d815f0a662a12044c8770902022412d809f910a221c08487ee800b0b9c0a6809f000a15340768155012a00cc1818187175e04ec2db810110220dfc07d857f05c104060c38baf0b6e04041458122829b027c0028155012a00cc0c3814d10220dac0c3803500de220c44084c3027605f40e0827992ca1ec20e0c28f065505f614582c303ba1ec20a6c2b30203259403780351106220407f87b10eda04ec151832a813f266c04a80ed069e12ac00284010e2200cc12d806f15c221340cd88850fde1ec401a88110436284a002c03302aa00141828b5b036a219401a8001044a220c389883911022b3c09d83f9074e04043328a11013e057c19184910c2a1134223814d150500160768155012a00cc0be88111336096c03788870b6a01bc5ad81b50fde220c443871310720014148830c800b0b0411280350d26197c3318665014623ec32786250c2a275c13d827d0a7e054440b800482fb05f40b681b5024616d443241b5909a000442b416d82da069a0bec10f05661644568858f00de10d453f8511038103b60aa809500660b4c0be881105ce0c0c076806f06fe03b40be8b73020f01bc18187d1063612045c282e481db06d408382f509ae144c496825b05160b0c16282790b6e136c076865f006a00bc01488fb1766212414d87e884f3223c3b887b50fe6086c13c40ed8df60c2c57a865f0cc6199c32789250c021ab42cd864101a214ac058856304fa223c3b783a101da11ba17ac1b5060a041c17a8186836b2dcc044831b090206d4172cbf1110905f617382b5056624b418b830502fa213c42b885104b608941cd87e882fb24b418b830504b612040be849b05ca22541e788b2862f02242c88ad10b1e10d42868a7e85a7055404a803305a60c5c40842e186f60a3c170437f8b3201e43e8437b8daa1d7218bc31713350dce448832b0f650cf63b7875f079e1dd218bc187062e0cf41b5c5b7069b01bc440433d80de21fc4408a9f04c10bd618d806f0f2221fc17a8880862f0c5c2da831b00de1e44441803515c21ec4147832b025a0c32195c21b157e1b9a18dc06f110d0c5e037879110fe00d41f589b30eda04b41488af501620982186c9b30ed90c2604b863c860b16dc2da88a085eb112409d809e85cb041c2cc8b5902fa042409d8bef013d0b4e4cd80bd04b601bc3c8887f0fde21341e783eb016200d444282d308222204388813b0b6e112404f888685a71e444d9819b0eda221c09685b5044a03da0aac2d902aa01bc16d415580660254169881105ca055415ac06f0b320c0c3c887d100f22dcc0878239110e1db43d885b5025a025c15a42db84be1fba0c3c06f1099048e2cc830305b601e4037810f069e220c3c8876d095605c401a812d0246077443281870f610b6e3e882db00021e8c0fc86ae85d30a743e842e582aa266a16dc2db02760b863c087d7098600d40ee42db8f021f5c3ea84c3006a0774087812d0eb9055616c825b05660552137c3db022a108a04dc2a50135025604a8091012a2f9c46041dd82de077204ac095043b01bc4454107820e214408383e9109d05f6428888f0fe60f3c44f413382661e642638854826712cc25a878a812b1664181821d00f20b9410e85af00ca00cc04a881105a60a4c03787d111021e4409d830b0cbe23ec12d87ef13da2a1204ac26f00de21343e888810f22096c3f782db1072217c26d865f0cc6199c47d86011612023c1b987b1012a05f43b6409584360fe409d8035012a04cc18e426184b61fba10ec06500660874408829313420b94130806f109a1e443f782bb110e21dc24082e0843b268410e82e584ce07da10ec21d05ca0b9e037879085cb0b7443b848100de21343f782e190fe0f3c44242dd80de1fbc44382bb05b70a94153812685772b14542421d8aee0872137c2d904c201bc3f7421d84b61f42091c001044a048c42688f10439098612d81f780de1f420f8c51d0ad503de07b80ce83bb086c50d41ab873e2892074c0e9073e0e6c0d5825083ab0b640588ada827b13842c3410787f20fac44740e985b202c409e406580de2eaa019c06500660242032c033115a00cc07489a280670c0c2cc810700ca00cc413806f04c21fbc0ea8579111624fc442826f0f222dcc084888683ab01bc0bfc57d1105049e3d88bb10ed900ce07480330fa101962058064820f01bc3a340e98066222406ac2690e8d028e280816f0cc2198c33286b30c4a185424981bb069a156a029ca23141d00ce03787a88033041c0458018800301bc29e85710001003627b81610919000607481d5024e01bc05187790ff6000421d88b50b6a1534006881100661bc447588c912d20b144a8400d83aa049c03787fb0002028c3bc843b058a22d429981dd05b216d42ca84f910f6088402986f10dda23ac30a830f0aaa155c090800d095a0e8442c88ad07fe07dc48940a3824e01bc45a87fb05b207c42da80a3102200cc3728a0a814707c409680eb024e01bc45a87fb05b203543ce80bd0b6a05fc37888eb014505fe093806f05761fea051c30f04421ef40bf80a314790aee16c85b500a508a657581d883bb01bc3d3806f112e049c03787fb03e216d416c88b5153a014a093c06f0e7e03562b880d480af) (ReplayFast.packedGroup 6 0x163c52f870e8007204400f805f00060104447813b04ae096c3c982ab112d010602f82cb021a15dc452813b04b623041558366800715dc165800311320acc14185a515a2164427a8a5b06f1000e00f82cb021a017c2a685770e5621e43fe88a505aa0b5c09d8b070212000c1588ab504421dec3318667013210b402086010d5a2824028846b0116106c11a80e0821315342bb88a5160e04ec3fe82d705aa21e439582cb017a0a1408a859f04ce1e7c1e082250212216c53485d3147e197c32888b712060cec25a89f280bf15dc165805f030322641598ad10b1e164414184f10309017e16589c0803f15dc1658187003e0fc458788110faa066c450401f859615dc0c3801f00be22f43ed8895102a0436159810c82b310b4077410d8506169c2d28ad108ba042e27a837880bf15dc16581b51022017c12d83610b4e169412f87df0faa1f2c22e85430a821e0401a87d90e1e12ec568851907160ae40fc875d0436285c1a986030fae175c26b83fd092d017e2bb82cb00be023c04c810b0fbe1d7415c8b4b03a21692085c1970ef60ac4141824502b21b0202fc2cb0aee06044c085770596066c0d98091048e15dc460836910f21cac09d810b00be0bac0fe84c111e5017e260810c803f0b2c2bb8187003e22f43ed8895102a0acc14185a515a220bc2c884f508ba017a00fc2cb0aee061c18181b5003e20440d585a70b4a117422f85450a8207c40e0808f013207542d285410a8a1dec1588283048a058446581de83e302f43ef87010e1e019c28c83b102be09c20e0c5a50a82150c29585a708ba066c133813b038207561598b9c83830d8442d88b70f3e19740c884bb124617f200fc2cb0aee06d40e088190f8a007c2d280990a821d8440489b083830b2c2bb81b5030e007c04c81c10fbe1d7415c85a70b4a11740e8c54112821c3a0e0c5770596167c0d9c2b30b4e16942c88ad1036506d644c87d3101a0acc2c88ad10b1e296c2fd401f859615dc0c388110aee0b2c00f818183021f742df87d4830316942a085a708ba066c2df88c103022d120d5c7fd0f860acc2d385a50b222b4422e85410ec610fa00fc303017a09d44c0857b059615dc0cd813b003e06ac45782b30b4e16942c881b388ba150402fc05f087d06ae5e682b31259007e00f88af03030acc568401f86de02f40c084d903fe120424b83890662007c42d8415068a230445b84b70a1e0f5a0cdc8a5032f0acc2d385a515a211745bd4187938222643e98895033620320bec3b1046607c20afc22b09c215aa0aec6970af617dc2fc87f50a2a055626b8aa48073084c10d8039010d054e19e8766829b0a142d3811988420462004c15d0011049e09385aa82531694141812782c21a52084c02f0622198c312810b1472023c0844123912e099c3c9410b94de27bc54441098492279c0d940af8b1e1644568810f015d02de15380b6818726740618202820f121436082930e0d03a621a8986816f0a7c3ef40af8a1204a204fc00117f602462b88000811326740f082030fbe0a9c05b4079849609340cc8197145101be10d879c80cb0fa448e403980721e72019c2250e7d007e159859480030004048800112d1001600c80ee8003001400084e3016a007c0378033017a1fbc43f82d9016201941a68b0d03550196002800109c6262200fc25f0003007c181800104b60222000c01f000a00041b08305080600cc173806f013e22043f78af705b20894567865f11f60d8a000c03300020b9c00f8065069a01e42db825b00de21fc3f782d90736089410d8279063501365b48590803f0014204862700de00cc05e801f05ce0c6c44281090fde096c500817f03ed000610e8001000a03a416f88d0800300041498811054e0a940378126800300cc00280e90806000412d825900de1e4444087ef02760b64083830a8003042c01980bd000a03ec057804d00020a4c408879104b60b7458b40af80de00cc05e800501f61e4444380af158a0982074c0e9021726840fb40e9806602f410e85af04b601bc43f87910fde0b64058810b161a03a41a6410b80de1fbc3c88033000a02f407d831b021202be39e888480cb0014057837502160c0c03280888217096c057800505ce0d84193809f80de027a03cc599060601e40fb41078b5a197c22183d90b9a2212057c065051600cc181806f10fe22041bf81d504c101960028821000a102408380af000a019401980bd003e2fd2057c0051042001420480af020f138c2c340af800a102409186270066019414580af1022041c16389670b6a1534112810b02e20a5c0a94107820e15f445440af8b6a0a2c15b82b9015e0c64112829717e5048e4d08064820f2fc450f862c812b1ff42ee889880cb0014204828b006602f404a881103ee03ec03282c300de1ec43138887044218b44424065806602f400281f701f60a2c0378065110e096c3f782bb0203099c3c840fb84ce007a04ac095056607da04ac00510420192029c0350381001602980050121014e4b48005800a0c0c029809500de0dfc598834e812b014c0028155012a00cc181806f06fe21fc3e8899b05b6068451287b111f6197c0e88b73063503b60968097126d014e133800585ce0014076809500660c0c02982b5102203ec43b808881f70ad4083408980de0dfa029c033000a03b40aa8095011203ec496825b0566))) (q (ReplayFast.packedGroup 6 0x1b843fa850702a9062e38884cf0a862ca4106418190422dda0a2c58104ce048c5278794804b27041a7840108b20e4c17d82f90b460094251814482f329e4209847882cb0f741ea414b87ea0fc445140ef84b61ffa072c0270f1d01c6096809901dd000e0488003146a024400180710ae2096c46140bb85160a3c14889be803302642ed80d1013204b42ed861303b203bc078806b003101c604880030ffe0b2c2bb88c5059a206c0a58a35163a0acc03880e515a202ec2c7414b800602443ff82cd103615dc46282cb146a0acc2c88ad10b1e10d405dcb491679000e2bf80028047169c05d85a51702097c011412b887214942c64127817a0f741f883f30b0e09c427184d5109e0e4c42840f387ea0fc444b89c11145038e146829d053e2e6200bcaef0062005a011c4a700450386145877911460a8c43e408d963a2d2c07180e0808316442c7843713b9001657e80408007000c00282cb0516045200ec08d121e05e407c8595003a122c07989d081c303845c340ab85060a145a58a8101c6118409340178d4a114a002c5770295000e0018005002e26040018005002e04ac3e183e30596169c22181810faa04ec12f80ab0eba02640c38165014a19f20c3c7db16c617043778a6882cb000c002801702561f0c12f82cb030d02ae0018005002e04ac3e1818104be1e043ea813b0596169c22183e3015605942e0822515b20c420b2c5a50fb615040c2870f086e13fa055c0eb0006001400b812b0f86060412f87810faa04ec16585a708861f243e683e30316170411283110cc2198c333862f0c021ab409a837d08d611b42128427075a26ec2c8858d0f8a119427c82cf0e2e0594055418b814a0b2c3ed81879306008a0c2c519087a16320c0c003000a005c165868113360674470417d95a2163c276870e8047008c12a414f8d0210ec227858c8257000c002801705960b343e2812b0faa02c42d384430d8e02643ae82b9137610dc020412b81620f8c2d3844314d61a6c2ed81d9029d005e2b88016822b16942c88a6702172b442c784ed06f103861628283169613d4105816103be089c1bc40718566239a00fc95112d1005e00b801f0596096c01983e300e2228c064c25b019101c62d280710ef204b42e08a69122e0422064c5a50d022dfc059cb7912d102be568858f09da2d12038c2c51362163c2768b82803f02bc1f182cb0b4e169422180b310220b3400f80710ebd02ce58e82b305061084568810a815f005c16580b10b4a169c221801f0ebe02bc3f985c107be15ec35887f511d62ad408b87a4815f02c416585a50d0213cc3708b790e29007e16289b10b1e13b43b140178596007c02d80a5002e096c45d401787c6096c00b85a70ef2110c038405b84b6095445d82571306008e1078022803f007c165805b015e1bec05988a10eee169c04c84430d8d02ce1f182cb1306169c22183cd0cfa1a6c04c864d0ebe1de43ba826702221d62057c2cb058a005c3fc82cd1362163c408843714f604a202dc2cb07c6169c4d9844300b601c609680990cf9016e3af8777059a204415980ae803f0b2c05887fb0ff216942a0857b0fea24b426b89870a26090c533849707161b82002c5710aee1f7c00180050aee007a002c5770ffa15dc166881901621cb41f182cb0b4e110c535869b0bb607643bd82b1145604a2001c2cb00060b3400283f507e2016c3e987f104b6225a02dc9c10fe61f5412d88a2800b000c16680050fa61fc412d836480a314640384017858a02ca002c0510006005c4c082cb00a2270400180170faa016c2e0813b059a1f0c3e682cf0b4a169c295844301921d7404c842d124e1ac447585db0c2609fc00240c98b82153409d825f0f022d8c1e08a690f96199433382df064e185435687d716ba00b423584651599016e16589c10faa0b343e1870104ee0c0c3ed8b6f0b4e169422e85410e1e26041d8851900b61c041b0815f15a216343e58781087a1d741648353019205f200bc2cb059a0b441678571002d001600281d8816725042c885a514ce2dea00bc9c10166038412d8033114621d4534813b0cc2198c308860104ae1e7400b8779013210b40ec80ef0256006200bc25b1382228c0198a690cc6180412b879d0782216409d81350b82199c35683a50cc218bc393884510ea03ac1628115014a032c51c8b4f011e024c00b85d3048a02342e581630f7a07140f2411584b6153412a811506ee11745cb89cd156104564b482c5021b09045b841098b4e110c2358927084a26c43bc40e193821fcc09d85c10b4a169c58d844308ba11ac35888eb156a1e941618ad10b1e13b437040b39382038435a825b114621d44228727117604ec4c18b6f0b4e22d4034805d08ba27742c7858d058a0b0c21287790f7a026412b879d17c602940ec85fd0bfe18444778165031602ca070c9c10ff21c143f987eb0fce1c0c3fd8361130604ec02a85a50b4e2c6c3f487f70a8a150422e845f006a12ec370806715a201a416282c30ebe1e9404c8a17043617fc30186110bae054447740518ae215dc3ef8003059a1ff400fc25b1181000e2bb82cb017a000c1f88811003e1f4c4e087d4803f007c08681811619007e44c89c11149000e00f80030fa601443e2405f88ba1b6a028c2cb0aee1f7c4e087d50b82169c221845d00820ae40fc875d156a245c493404195a2) (q (ReplayFast.packedGroup 6 0x2f421a80e908ae1a042c681790b4629042ae855f00fe11d4209833506bd0546028816508b2270454982ff00e610d40a8416594ca0bdc419415188b224120a7c3db06b20d12012c013004a15c4081c00303ee1fea012c5710026053c5e689c108b2168c108830303f220440a88301084a10e421a810302362d1405785470ff611645e68165116a211443a8099025a000c2bf87dd05861ef449e8221060e197c330866311f618444718601049603c41e280d1033201ac0088025121507e60fc819f015d0546063858c8287270422c85a30422050c0fe81b30602054408d8bc083fb014422c8a9313820de40fcc43508460a042c8414f8ae2004c00180bd0ff622ec5e5814f03ef225c1f181e5816208a20a7c45902862a4c03984350a460d140a7419f85662a1a0cec909060d066e18389ef1541065e01280d0831f029411440138afe004a011c2f7004500860038020828304ec2e0830a82272de40cf410f8876163408781850a12063c1bc814108ae1a0418085450b45031e4e08459018e044c2d182110601063e21d858d030a14241bc8457121a168a063c9c108b2288446f85a308f6157c0f24013832e1f2437f875d0026000c06387d502760fc40cd81f70b820c2c32f86670d5a0e944c0819d084a10f421b800f08d61c3c22184e70b46169c295817d0a8e0bdc23287d90f8a08840fc87d304be11fc3c081c3031e08120cec197018e1f541f8819b03ee000c4c0875d002616442c6846503f21f4c12f87811336088427c813b0b820c2c33286150cbe196c3e486ff033a105c4af84b50722112c38f41f98af61f5c12f82df0f020f043e541f78336065c06387d507e204ec3ae801300061f6c0c2898104be0dec1fb87810572086c3e283070cce1ab42968425086e1c3c2a08a930b4a110c17f846908c20e841b089e50f96135c02987d68337065c06387d507e204ec3e486ff0eba004c0018303017a1f0c2b887dd03361704185865f0cca199c47d86150d5a0e940fb8425087a10dc0078a0d08d61c3c3e5844309ce07c42d187d30a8e02c423f87d9033209420fbc5c10f8604ec18180bd0b2216344dd846509f21f141108a2f0fa607c43e583a70aae14ac56b41f186ea09c20cdc013032e1d743ed8185018e0c0c1fb82b90a5a10dc2c583790a822a4c2d2811f11be0c04230820706c20eec2b3414f88ba09ba063c1970eba004c063819b087616340a782fd0af61f5c0ce850d08ae168c0eac4810a91066e21d858d0e02066a063c19700261d74087843b0b1a26dc23281d50a9a088459987c50f861c040018303017a031c05587d3123228bc22181210b4e11ec46f81e5870e0ef20eac43b0b1a1c043ed819b830a142438784570b4615142af88d308f5065e0cb819b13561de412d80030ee21bec4d5877900261d7c0ea85c10616197c33388fb0d5a079415989c70ec20884517876f04ce1d641e080930ece0c9c3ba41e58a9a1dc41f886fb000616445688425087e283420e876706e20c9c512876e83ab20143af87770df6004c00182670eb2075415989c70ec2086c49e8a2f0eea062c3b741d58eee099c3ac858f0b222b444b28a75087e1d6c20e8ac90b46150c3ba41d194ee19fc28488aa81f309cc162824501f2243a0dac58f15a210dc27783788337065c0cd41b382260c020cdc013035a15ec0cd41b18fe62b2444f419b936210dc21282c515a2163c00181ab115622741bc813b07e21704276819a835726c421b82c515a2163c0cfc50d06f1066e18586670d5a29c20cbc0131366065c3bc825b030326cc13381810e1105a64e381690eb506063ac8821030212043b383930679054e133875903e60e4c0a94197802626cc4d5401380262c520c6c4cf0dc505461d9845916f9033638884cf0a862ca425440c791da09c2056c1f3010213842a182ed13062bcc46c819f13862bec18040ab8812161c27182708063197c32d857f0f961f641f087d2804b00c4015807880272f3412d8577179a000c3fe8025114a04ec0668013160e0c2c32f88fb1742024e00189ec802703342bb8bcd0ef6009445283f102761ff443c872b000602ac40c80ad06c222640588a2f12322894111821700261114225864b0c3218145048093129502b640c81a5114a0fc409d80bd031a216c01a87fd108e21e43958003116e064425d893d13da2b8c50987bf0c92192c05680a90426088c10b80c70bae18142f588af13d204d40b385c681572f3406685770ef60094452813b0ffa1cb400182b102a20d8444c80ab05f2065c4ed82131459065e44c80b107e204ec00188b7032208f457186490c9623ec2fc86170cbe29ac183844303621b0c2d141518aee2f3406681a5004a229409d8003017a216c0a8818d8e22062c2084151806a1dec3fe88b7032212ec07a821b174503d655d8306819b15dc5e682670f3d00963fe884710f21cac00182670f3e034c45e8225004a206406f889907c602c45178a250c92192c2eb860500ae03d442d4057844a000c01a84c70c560544066818d00ad037e3cf87fd069e11641c98337030222bc5558b2b116d009613380d3004a226406f80f5904228c206fc7fd0f3e037c42d40d38f3e1ff405e80d303e603ec04080f510b5054e0d280bd03e603ec040815282bb16e42334155834a07cc04087f70672110c22b83cb0d2e05742bd85f70bf2) (ReplayFast.packedGroup 6 0xc940b986910789013e005805506c20d140188bad1626002c26b803106c223fc0098099025a000c2bb804f0f3e07fc3038035097606442fe80f51206084c46b88ce80ab15fc02a4019893a0064348405580160d841338b1509c20d1401888ff002603ac3e1804f1332012e4c3804b087d013e001845d031e0f6a025c51307160e140df84968063002c01883dd07e60f8c2c3804b01fa213c22c8b2b0725012e005803107c60fcc025825b04be015402d404b801600c41ee858707c60fcc009812d060602f402a804b04e201bc02280130062002c1ee804e8097138c26a804a80ab07cc51d804b8726213a018c04b0ab200c2027c03f0b0d00c6025899b00aa00c4025800b002620844c688e90072056a018c04b1336002c51d804f009600c45b9800b09ae097c009898d175215340968003154200d42fe86030c02240c2fb8663060e086c2bb88b704022a92027c04b0016013c02a805b80b620844cd405b8016004c1a28393109e1e4c01c889480ab00c412f800a809f012c00581f307260e72025c03104b6002a01cc12d0006016a01bc00b09ae16040098099025a000c091884f11222a8401a83250bfe0dcc47183c5084a10cc2cb82148063012c2ac80bd0606002c02580ab006e00e400983450726103c0968003006215fc4cd83070fb6068411087a28097002c009804b09022e24027404b806e00e40058013025a0c0c02280551042099c025806f80061fc444a88930f260894183865f11f6024a02ac303001600e401b8045002604b4001805100aa010c3f487830ff2016e112819a80ab1fc444a884f11261e4c0998191044a00d407a405184ce002a027c8c70097010c38a404588b210041c9834f1382168c1a2821109d20d5c2c7847d056606ca01bc0390016004c01b8b73133500de18180ad0286014451d8463006e010c02a87e9006a0554549857b0dc203a43fa40438006079201bc037028900e658a800b002604b4001803904ce2e942bb8215117a2624112819b10b500fe2bb82148073099c2bb80d2806f000c3f88893109e2a8432189ec8067204406b85d8801715c40054025930e144c24b84251405002e181801301d602f401281490296026409680030e52228c2168bcb001600dc2a685c10616198433186650cce18442bf86010c2a1ab407887dd01a2249c237803f006604240138443074229042d180870a56095c3ce823b0586078c28140379176002c00980251796228c216884510ea1c9c0a58099025a000c01b83070cbe1984331864f0c22238c2bf860102b203c41e287dd03b2022c1c0801112d20294289805b0b1e0bdc16188110f7a036c50e827a806f22ec5e580370a2625a201bc00b1796163c2bf87dd0586095c03787bc8017004c01288a3085a211443a872702960264096800301221fec08183c7007222ec2e0800f0616197c33086630cce184447186010d5a056407883c503b20344506846b020a10bc00580a90836114c34f869d0d4219bc2f085cb0c6a17bc1978037039a064c0b381568073004c0128bcb0206228c39480eb008600e42a18afb09022e5445689dd087e0e145318b75045621641a9879c80731fec0098025114610b44228875029602640968003116a01c40098bcb020622d402285a30a8a169c181821300720c0408d83db029e0f541a28355102615aa01cc013004a2f2c08188b5008a012c2d185a7060603ac39480bd0292270c17d80730a36157c3de80b907b60d14027803880e72f2c0cf858e809722d402287fb002603ac0128bcb0206010c451842d108a21d40a58099025a000c5688519070a012c038c3070cbe198433188fb0c22180407880d1001601ac03c404b9796168c2a285a70606084c2b5819f0602046c0a740458606004c07580251796040c021845d08be277421f858f070a0e3c02285a10ace081c0cf8300808b1fec451842d108a21d4394814b013204b400185a50a8a019c03480450cbe198433188fb0c22180407880d1001601e2022c069114610b44228875060603ac05e8149029602640968003060e084c043802701a217f42ff88fb0c22238c07883c5002201e2021c5910b1a277422e84230b4e0a0407340258ae200945e6804b00e62f34012854d0b22163402185a30a8e02cc2bf87dd05860592021cbcd0b1a115c4898974804b211443a87290e4e004c0128073179a153404c812d01d6000c45a80af07ba0fcc1f180f310b2225c17e82f714820ed422c881100d2168c23e84750a56152427684f5010601ec21284e70b1e032418386610cca184406b807101e215fc06c80db0fba0b0c3de8045008624cc46d81c3032a17d2064c729060600cc11282c902ee1e72057c84510ea1ca43938013004a01cc5e68099025a000c05782f71482204403480c9084a10e421a8b4509ce15fc3ee8033060e197c330864f0c22238c06b807101e20f1406c80db00220e0446d827b039624ca064c025015e0bf40398bcd0a9a163405980c909d2168a064c45709de2d12059c0b3179902be0a88897002600940398bcd013204b407585a50b4e110c33e80a509e6169434080af0a9a0c0c2a48b45041e04ac0648b810591054601280730a9a05420b2c4810a4d05464e082fd08b22c942d1407f85861eea039c571004a004c07588bb179601cc22b89df00fd01ce039848312d101fe0a883470e52)))) (q (q (ReplayFast.packedGroup 6 0x64018c00b016e030a00cc00f0027002c15080890015003e2bd800b0026003c1ee83f1029624bc44e400f8016004c2bb88c1114a22bc12d87fd001e0d8444c800b0516005404780be802b02c41a58a08801f230412d87fd125e135c452813b0e5a002c007828b017a216c208801505220264151881103821efc4e1818300f900563cf803504b61ff4396800b05161dec0838a2b0f7e062c10d88b7097606440dc86290c0a23dc0684013801e004c460825b01a5004e18182a7054a0a4c40883210136208443b825b015a1a6400a807502a603041e78404801f099c05388c0801715c40058091146a002c04888c304b602440058013114e003c45f80190f420f0442e813b00061704185865f11f6230c05e87ff0126009651288b91136100c08e40198122002c461857f04ce1f82009c00b012228d40058091001e22fc46182670f4215dc2bd88c5116226cc410877d00722172008c591035e144421a8b3c801f024400588c300160244007825b1469003e048800b146a024400587ff0006003c453813b0aee23141338ae10f421f0410d83070cbe198c47d86010c4a289444d836110ba285c01a86e70efa06ac458400f8122002c3ff8a3b10ba099c3d0800f11360f3c5d388b8801f024443b8674801700942bf8559002604b40188019004a0044007800b00062c3c12f89930fa61f643ed8781030e2d8c2e084b508860c1c03b85a30cbe0f2429581f4803300c4007800b04b6264c2bf800b0032137c1a48031001e02f4008825b0aee004c216825f161e026409680030dfe1f343e487810fbe008c4088033060e197c33086630c9e1844471860102b203c406b83c5043e04d406d8381039d00ce380821304361e8c28d858d0aca15ac2a08385076e1c3c5208a66803300c400780bd0016004412d8411125e266a008c00f0062002c009801104be00640128033064e016a00cc18d0e2203342a183d104a616a2008c00f0016004c00880250032097c019c033080610b41f88099025a00dc333857f0fb617040984037825a000c01b4033885a0fc40968003006600de183857f16c500ce333857f0d5a013c3ed4019804a00c44c94011801e091c018800b002604b4001825f06c223fc01289930aee20d400883070cc615fc30087cb15421e02008c42d06c2026409680190c22238c2bf80f1078a1bfc3e687cb0f0201b40088381064a086c10b80490fae1e8c2f28239006500661b088e90bfe076405286a90d6e084c2168361068a0f1c04c812d15421e343cc803700a21e5c5038a5500310146289856b0742289c23440378f1a10b404c812d0956135c3cb8019140d0096005825b001f00c40058013013204b40758003060602f40128037001e2c544c9805102b6170418586630afe18043e98ac10f85014626787110a86260c57d841105da168c1388461045610745cd85650b22270c582400f806200dc58780250016004c028806f04ce18ec216812d0006010c431883b112a1e4c2e0800f03f60c2a028c031006e00940058013025a000c18180bd0e22150c133841101020d5452c8213060e197c2bb809513062bec2d1820708c20c0420e8b3e806f0094018800b002604b40018303017a0f1c01b812703e200fc4c9842d02b6170418586670afe1ab4027ca0d0f9500fe26780cd0a86062c0de8b9516a6121a01bc0250016004c01f803700a20c9c47a842d025a000c02a879b06a6294201fc0250062002c0098037064e099c02d4037804a002c133818a804b00c4009803f006e000c009812d013200c4012803f161e15dc037842d00e20dc4221804f0b8201ce3fc8043112901c609687fd11322c1c56089ef061501be58787f30086223a01fc03f004a00c40058013060602f40f8899311d210b4096800302b601562e086f30de900fe0128031002604b4001803f1166227c5e185c107e210b41b88443009d00fe0128031002604b40018051007e0fc43f9879511422d8425a8191060e03d432f80c511f608f201fc05500a20094018800b002604b4001806f06e20b7c221845d007e10b402785c10ff21e6c4558ac90f760b0c425403f8f2a00fc0d8889c80df000c0968577174a1ff445288bd044a2c1c47e405580a200940188013025a000c47f805506e2110c22e805b085a013c2e087f910ae1e6c01a84bb03220d4c07a81d1043601fc2c7405b90a21e5401c88a080ab000c2bb8ba51752229436f88bc809f24a4185403f8f6a0b0c2c78ad11721009602780250062004c01bc40f161e000c0f2839c804b00c40278b0f0016004c04c812d0006099c01b84df0b0e00fc01280551126010c3fb4055801600c458780130e2a2b842c080030086048c3d98ac9112100fe01f8bc2804b24b42898243004a125c348835b11d6067201fcb130132000c5d6857711321e7c0588ac10c8608f201bc00b04ce00c40278b0f002602f42088587125e00dc01f804315c201bc3f4404f860602f402a827100aa002c1b083450062004c001804f00b62b8403788550fd2214c3c58ac90f5901be037879911520d4c44f406f825a000c2bd87f50f2e1edc01a84bb0322086c07a405b86c223fc04c80eb09ae24b44c385130486009424b86910716176c21f81d908ba0cca027c0550062002c1b088ff00262f0c5d4804f00b615dc559879e80b7026441e8867114a1fcc44e87950866) (q (ReplayFast.packedGroup 6 0x741c2847306c210fc1dd88df14cd006e163822716ce163a00cc13b16050056331861b06a1004627e88828017000c00281db00061e44002800b002200540968003060602f43f7887f04ce1f4404b801707d62c34055884c802f02c400c40158b32000c1ba884d10be1c4c41c87b10fde099c3e88097002e22041a784d50725004600880148017002c0028011002a099c00187ef003600760968003110e1f4443f813d012e02c41ee80198032032c41785fd0886247a00dc3030006006c2318375110e21343e884e1027a00fc1fc8ae71336261c0258a67083a0f6c16580a501d9006e44381431101005e1518ab50cc6180456086670d5a19942e0812d07f2283421784290b820fe4577822101a2032c2b08017005602a422982d50d3e1a742e586350326071c29885f48017002c5f2401580061db2008c0110027000c3c840118022097c002401180061ec4001800502020ba400880030fdd0046001800f000a04043c887d10022004c0bf813b00060c0c26e858707ba005444385c1163224c4058887f06ea21341d3813915ae1094295858d09f22b9200ac987030a1f92009c2cb059a204415c89bb15a2163c21b8a5f14fd004600187d101d60c0c05e8b69110216344dd810f0156031c408888710fe2c6451781210afa220c5bc811308ae1a0423d88df0779003e00180050f22002e1338003164500164448003800a024400187e100160a7c3be829d0f820a345fe400381220014005800310360a4c05d88c48007000c048800517a5000e0028091001e1df400888a7085a0fc400582a30f820a9c4628099025a000c5708267117e1e842e086df044a217418780770cc2198c33388e30c021ab41e280d108de0c7c01383a101de000c0488005016200cc44d835d1171004604880050016003c3be82a7118a0a8c3e0828b00222e4a007c57101220014005828b1186003c13389b30026096c0488005114e04ec3d088bf044a000c2e0830f0cbe23ec36f885d017a1ffc0198024802725044d88a8d0b1d003e0028091001623141528678800b15c4002400985f20a0c10585aa800b0024009800f00160a2c2c784f90b222b44002800310221cbc5ec828f052225944ac851102d21d643b887770ee61dac37d85c1044a12fc20e830f10e6168a004c013001e002c145859115a2001418180bd001205b421f8a6705ee09c2004c013001e002c14580090b1e13e42c8842515a200140018303017a045417c82f7003a006c00f86fb087e2c3c1bb841d083e168c144852b02c2077c4b281ed09d228f426984a5011e008400a80730b82008c1128ac7061e0e84330866311c618041e280e501a1008e3c180430f250056009875f002a1dba010c06f0ee1007e2c7859115a203ec41081d280370c9c00d8361087e10741b8401d80160a2c0078009022a004c2c7859115a2001418180bd003a007c21f8411083a161c2d184950aba1284272401f817a0c0c005828b001e00140048013022a007417b8175031206040d483f30086231a00ec2f705f2163c2c88ad1078e006c0a4843f06ee107420f8289004205844e181df12ca07bc0f581a30079006e0fe8b890089004e007800b051606d42c84009800a003c005828b00060c0c3ce80130ef20a4415188110f7a259407088bb07e208942e08077014a008c17b87290011004e0058013053a1ef414a800e802700143ce800f00160a2c00187dd136e010445188bb027608942e0830f0cbe23ec0098897144a1fec00d8811051e1ef407c801e80370bdc0464013801e002c1458589136e228c02088bb0b8200143ee80bd00262044147801d0f79004e007805f00160a2c4db88a30276052c002879d008222ec2e08003044a0c3c33386ad0606004c1bc801b084a11ac22180230da613d401d4023817a09d200dc75712d1004e1208968800b15fc0078013001600140188037000602f4011801b09c6099c2c387c30eba1f4c1ee81e48063002c01880379022099c5ec403186ea006e005828b04ce069c3ea87cb0eba0a8c3d1896512b21f6c3eb85c100350016007801300160a2c2c889b7086e00c41ba8267000a05f45934031801e002c1458591086e163c5688b8b001e002c1458013136e23fc1338591086e26dc1fb87d502fa1f2c3d187db02760e9c11085c115ad004e00980e300150066058893680271f74009800b0ef20a8c3de828b017a272a009c00f0fba004c1a48875034a002c1458003136e010439f88a3029622ec3fd813b0b8200c444b80b1144a246432588fb0896181432f8a09019e0c3c0eb809d003100c60078031052a1ef2018c00f00160a2c147881100be04344b440138016038c007800b0516004c408828f05221ef43bc89750a422e3a009c00f10b2004c005828b0ef20a8c3de80e112ca22ec2e083a70d1e256445640138fba003c42c800b0516000c07589b7035a21ec45188bb044204ec2e0830f0cca18544018b38801f003c0188013001f15dc460825b0aee230400788bd0e56211c43c80030ffa099c3cf8225006e22641f180b1144a2464324864b11f6110c2eb85f90c0a197c01c885b009222945838ace8093208407e88af116e1aec5784039806a015c0674037917a1e7c11287fd0006037c452813b07e22c1c36f88fd10b622dc20184d312f20d04052833f01ed00ce11288fc80330864485400f801e) (ReplayFast.packedGroup 6 0xdc3f782cd0036008c4448adf11160a4c1338791162e2a54497826913da1d1c47d800f0cbe006201bc02304b62222011c9ad15be006e01b888b0a42220c2b7803f006e222c292851114fe0b0c2c88083083a146c443801b0b66170444688250b46014401c401b806e222c292851114fe006c3b682c30b22020c44482690e8e04bc01f84ab0a36221c004880b04c6096c13388250fde1e441668291044a015c55b8022807f00dc44585250a2229fc00d876d05861644041841d084a1484441851b110e0024405856f1112015401f80d480ab1704022c263104900fe097825b0fde011443f803f0cbe1a9c032888d0b4e0b2c1318a5d10490116097825b0fde02d4426826313fa0254412403f924a23ec58f888d0b4e0b2c5124037804e05ec28b888704b61fbc080802b8012202c131882505260b340ae865f11f601c2011c03f109900260118009104a098c013c56d1111008e0048825055e222c4ac800d9106098c4ae4009801a0024049888c801b002444680010ada0abc445802312b2164420f800d051100260048bfb0012045c4d64009804e0abc44485a30012169c0338aa30056220c01b848303a900de26b807c805722241578bb10eda09a43a38263104a099c3c880270b4e0bdc3f782cb0b4614ac41c802b110e01b44b28af111161af44758055050e213400789b8805722245d8876d04c620941338791004e169c16585a30a5612fc01b82a7005500de44482670f220abc1318825044a09a43a380270b4e0b2c2d1852b1116008c050859109f2020c2e08ac3159d00ae2dc822502ba13f425f8ac2804f009c15786cf0511008e1578022804f2ec408c40239116163c568851114fd007e28c8582801701dc1e9400784d61e4412e87ef004606441368747000e2234022802707ba002c201887f089202c4574824e8017009c2c28045004609ac3c8800b000e213400f816302d605c43d888830462120c5308517041215941c1803700ba023200fc0450046002c12e87ef04d61e441368747000e2234015801f0c520b8c302880b077e1db407f899e808b008c135879104ba1fbc1368747004e003e039806f001d009e005892f02fd008e005823f152a266a00fc09713d9001e003800b84c61f42003c0070afa220c189892d1341001e13587910096002c42689a104da1d1c0038361008a097443f87ef01620644127864b0c0a15f400f8883057e1db2005c2630fa209ac3c8825d0fde09b43a3800b1106008c145892d11160a6415480610ed9008e12e87ef04d61e44136874704c61f4401a800b1106001c1fc89a104c61f44135879104da1d1c013892d00461d0a005c035097606440db8a8f0c41001e1788007001601e405187b100fe01d2005c2f1000e169c2d1808700c6157c00580850149001e02c85a700da018c17982ef04da08dc04280810fde1d1c2b58089000e137c037800f0f21016603d807700be016443f808104ba159c2b580070fde00ec26f8791109a09b41e7874680eb0bc40f080751116002c043807b00be016404085690a8229fc28a8b16810f169c54985a300c629fc2af8085071a021a005c075001601e412e826b125e01b43f7826d0f2201cc0378747001f003c426407580ea14642848a7f010601e42c883130b4d01fe03f888b00ea157428c85090b4601e453f407f89ae2c5a03ac58f0b1a01d40418a7f0a822a4c2d2807f062a159a052c0870106222c28b8b16814714742858a7e81432e4c445409f80e601bc1a1405580aa05ca023c055008d027602a831c813701542e2409980aa176204bc9390055009e0b580270f61015602d8054812b245c3d7405580aa21aa049ca95013d024625e80a2805712ec015408f854a0db2046c4630775022e2318460811311f45e8408788f62f42042c14717a1020e21a8bd081030ee45e8407f88e22f4203dc45b17a101e622b8bd080ef11645e8407588722f42037c40117a1018603082f100dd01ce2048bd080ab15ec42f404f80aa013a038c9ed152900160d2800480db00ec2d1403d807a00ec2d285a30aca021408f8067040e01b41804007800e057a037c007027d0116003804480db001c5204067800e270a031c0071349018600382ac80bf001c116405b800e23e202cc00700cd0046008888680af0b3447e400780b2018c030894d000e016c35c805704d22f7202dc00700b2018c030894d0006252402b826317b9015e4bd8728801b126400640258c4e009202ac6e30049014624c8aca809f0834012404b93060092024c08100490116525802480871c440124041864e009201fc4d3004900f626880248077150c01240398942009201bc4990a9500ce24c83448063133c012402b806a25ba012c02517b5009e15e892c804b009441686dd116a221400182690e9d009613188e4804704bc18440218a0a07a41c08492803f025c560401d87a20d0a00bc8250e162722009c4850d45003e1e7887e80170dbc1bb8528800b004c002800f0016097c00e80030036007c010881104ce008c44087d1017a1db4050829107ba04b441c885f06061fbc16680170afa050443f88830cbe198c0f8848111f6180442681971109008e00187d1017a1db405083dd025a100443f801705b5008613382391335007e2c3826716610076001801b0eda0c0c44382db04ce259428d84e104be04f415b858d045e))) (q (ReplayFast.packedGroup 4 0xb345574011897e05bc14782210a02170409d8a6903ba197c3308665012200bc014864f0c5e1acc30a81e70042124c01681c50392070c2e1832d0a5619b42d2809b01320b2c06e827c801f2fec008400b801600044468889110e00243d88221001e1e440088747002a1db412d87ef00320a944458591009a045421b85c102760b2c17d810b061e024455785a3109a010404540198012221c00a825b0fde1ec400c82cb0251006611088390032057455a804d1115006625f816f0a02197c330866311f618bc31281e912c206ec035809c802b12fc3d88221107203ac151812d029a0b2c17b8067060e1fbc034865f0cc623ec3128961013900461348888801f0004446800504ca1d1a005c2b317bd002600d84f900122b7c4454009804e006c27c8009101616040088007104a00044468adf04ce222c3c8829304b61fbc166800b152a00c4021803b009209a444183dd0ac60cdc04f83550e8e0e844268019098600d400a400b84ce1e4406a8007104a27b447d865f0b0200044468019001e002c2c34011803613e456f888b0012202c0088263104a0a4c54a888704b61fbc16682670f22288c0ae400b8b0a137c018884d00660f3c005887e8037008c44480450036008c4448adf111600dc3f78039110e0404011888900562c5a01cc0091016) (q (ReplayFast.packedGroup 3 0x1e444418747001600243d8821b02de0d8443f825b0fde27ac058862111f60442005c0050b02001c4128001111a099c3c880090f6200c4021825b009e1fbc04f800b06c200f443f800d0596012a006c13b0436177432f808f060e222c14582a3003e164421b876c801700140218581000e2094000888d04ce00c4027801d00d90016002800d10490016007874717f600044468889000a1e444418887097e00243d8816f0016202c14782210a021c4c41c8011002a213455e86230c5e1acc0f381e90042124c0e183290032014c09b812d024a011a00cc88317f62224005880b059a098200ac0090f6201cc12d80250fde) (ReplayFast.packedGroup 2 0x16c001800112fa1f5a000c00112e1000e00386ca8003098c00b82690002000c00240078af60002002c74712aa1752000c01300022fec444400184d209842c08005000e209400080090f62223413387910e8e002c441800d109a00d43928621120623ec2588a72801b0014003882504ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h58 h66 h73 h92 h106 h113 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4050,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u7 Z1145 7),Z2255,Z3434⟩,⟨⟨(R u71 Z366 71),(R Z4133 u106 106),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1476,(R u121 (R u113 Z2516 113) 121),Z3663⟩,⟨Z704,Z1600,Z2766,Z3904⟩,⟨Z905,(R u37 Z1912 37),Z3052,Z3981⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4068,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1197,(R u101 Z2317 101),Z3508⟩,⟨⟨Z459,Z4149,Z459,Z459⟩,Z1513,(R u113 Z2621 113),Z3754⟩,⟨Z758,Z1723,Z2797,Z3930⟩,⟨Z964,Z2011,Z3257,Z3998⟩⟩,⟨⟨⟨Z261,Z4093,Z261,Z261⟩,(R (R Z1309 u25 25) u28 28),(R Z2380 u106 106),Z3568⟩,⟨⟨Z548,Z4165,Z548,Z548⟩,Z1543,Z2662,Z3803⟩,⟨Z788,Z1799,Z2834,Z3948⟩,⟨Z1023,Z2135,Z3284,Z4016⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4115 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u92 Z1430 92),Z2430,Z3615⟩,⟨(R Z625 u5 5),Z1565,Z2691,Z3868⟩,⟨(R u113 (R u65 Z856 65) 113),Z1868,Z2897,Z3964⟩,⟨Z1076,Z2225,Z3353,Z4033⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4055,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R u71 Z1165 71),Z2266,Z3443⟩,⟨⟨(R u1 Z392 1),(R Z4137 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1498 u89 89) u125 125),(R u121 (R u113 Z2529 113) 121),Z3690⟩,⟨(R u7 Z719 7),(R Z1628 u28 28),Z2781,Z3909⟩,⟨Z919,(R u101 Z1936 101),Z3158,Z3985⟩⟩,⟨⟨⟨Z155,Z4072,Z155,Z155⟩,Z1205,Z2333,Z3514⟩,⟨⟨Z496,Z4153,Z496,Z496⟩,Z1519,(R Z2645 u123 123),Z3759⟩,⟨Z768,Z1728,Z2804,Z3934⟩,⟨Z974,Z2029,(R (R Z3262 u123 123) u128 128),Z4002⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4103,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1358,Z2388,Z3577⟩,⟨Z564,Z1547,Z2667,Z3826⟩,⟨Z807,Z1818,Z2855,Z3952⟩,⟨Z1032,Z2188,Z3321,Z4020⟩⟩,⟨⟨⟨Z334,Z4119,Z334,Z334⟩,(R u92 Z1436 92),Z2457,Z3619⟩,⟨(R (R Z647 u69 69) u73 73),Z1571,(R u37 Z2716 37),Z3882⟩,⟨Z871,(R u37 Z1883 37),(R Z2910 u128 128),Z3969⟩,⟨Z1102,Z2230,Z3382,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4059,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1175 71),(R Z2271 u106 106),Z3452⟩,⟨⟨Z443,Z4141,Z443,Z443⟩,Z1503,Z2560,Z3715⟩,⟨Z728,(R Z1632 u28 28),Z2788,Z3920⟩,⟨Z926,(R u37 (R u7 Z1962 7) 37),(R (R (R Z3207 u122 122) u125 125) u128 128),(R Z3990 u106 106)⟩⟩,⟨⟨⟨Z159,Z4076,Z159,Z159⟩,Z1223,Z2345,Z3531⟩,⟨⟨Z503,Z4157,Z503,Z503⟩,Z1532,Z2651,Z3764⟩,⟨Z772,Z1750,Z2810,Z3939⟩,⟨Z989,Z2053,Z3270,(R Z4008 u106 106)⟩⟩,⟨⟨⟨(R u7 Z303 7),Z4107,(R u7 Z303 7),(R u7 Z303 7)⟩,(R (R Z1366 u28 28) u59 59),Z2404,Z3591⟩,⟨(R Z572 u28 28),Z1556,Z2679,Z3832⟩,⟨(R u1 Z814 1),Z1843,Z2875,Z3956⟩,⟨Z1041,Z2201,Z3328,(R Z4025 u106 106)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4123,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u92 Z1441 92),Z2463,Z3645⟩,⟨Z678,Z1588,(R u101 Z2736 101),Z3886⟩,⟨Z879,(R u101 Z1892 101),(R u58 (R u57 Z2949 57) 58),Z3973⟩,⟨Z1123,Z2236,Z3388,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4063,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1191,(R u37 Z2278 37),Z3479⟩,⟨⟨Z453,Z4145,Z453,Z453⟩,Z1507,Z2594,Z3722⟩,⟨(R u71 Z746 71),(R Z1656 u128 128),Z2793,Z3925⟩,⟨Z935,(R u101 (R u71 Z1988 71) 101),Z3211,Z3994⟩⟩,⟨⟨⟨Z186,(R Z4085 u106 106),Z186,Z186⟩,Z1229,Z2369,Z3550⟩,⟨⟨(R Z540 u73 73),Z4161,(R Z540 u73 73),(R Z540 u73 73)⟩,Z1536,Z2656,Z3789⟩,⟨Z776,Z1773,Z2817,Z3943⟩,⟨(R Z995 u28 28),Z2057,Z3279,Z4012⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4111,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u92 Z1423 92),Z2414,Z3602⟩,⟨Z605,Z1560,Z2686,Z3861⟩,⟨(R u65 Z843 65),Z1852,Z2884,Z3960⟩,⟨Z1058,(R Z2221 u123 123),Z3338,Z4029⟩⟩,⟨⟨⟨Z360,Z4128,Z360,Z360⟩,Z1461,(R Z2484 u128 128),Z3654⟩,⟨Z696,Z1594,Z2753,Z3899⟩,⟨Z895,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u58 (R u57 Z2953 57) 58),Z3977⟩,⟨Z1128,Z2241,Z3401,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4051,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1148 7),Z2257,Z3436⟩,⟨⟨(R u71 Z368 71),(R Z4134 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1495 u89 89) u125 125),(R u121 (R u113 Z2519 113) 121),Z3665⟩,⟨Z705,Z1606,Z2769,Z3905⟩,⟨Z908,(R u101 Z1932 101),(R (R Z3077 u28 28) u59 59),Z3982⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4069,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1199,(R (R Z2325 u105 105) u125 125),Z3509⟩,⟨⟨(R (R (R Z488 u66 66) u73 73) u106 106),Z4150,(R (R (R Z488 u66 66) u73 73) u106 106),(R (R (R Z488 u66 66) u73 73) u106 106)⟩,Z1514,Z2626,Z3756⟩,⟨Z759,Z1724,Z2798,Z3931⟩,⟨Z966,Z2022,(R (R (R Z3258 u123 123) u125 125) u128 128),Z3999⟩⟩,⟨⟨⟨Z264,Z4095,Z264,Z264⟩,(R u92 Z1325 92),Z2382,Z3572⟩,⟨⟨Z553,Z4166,Z553,Z553⟩,Z1544,Z2663,Z3820⟩,⟨Z798,(R Z1813 u97 97),Z2837,Z3949⟩,⟨Z1025,(R u58 Z2136 58),Z3317,Z4017⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4116,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u92 Z1433 92),Z2435,Z3616⟩,⟨Z628,Z1566,Z2693,Z3875⟩,⟨Z864,Z1869,(R Z2906 u128 128),Z3965⟩,⟨Z1087,Z2227,Z3359,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4056 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u71 Z1171 71),Z2268,Z3445⟩,⟨⟨(R u1 Z398 1),(R Z4138 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1500,(R u121 (R u113 Z2532 113) 121),Z3696⟩,⟨(R u7 Z720 7),(R Z1629 u28 28),Z2783,Z3910⟩,⟨Z921,(R u101 Z1937 101),Z3204,Z3987⟩⟩,⟨⟨⟨Z156,Z4073,Z156,Z156⟩,Z1215,Z2340,Z3515⟩,⟨⟨Z497,Z4154,Z497,Z497⟩,Z1525,Z2647,Z3760⟩,⟨Z769,Z1730,Z2806,Z3935⟩,⟨Z976,Z2030,(R (R Z3263 u123 123) u125 125),Z4003⟩⟩,⟨⟨⟨Z287,Z4104,Z287,Z287⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2389,Z3578⟩,⟨(R Z569 u28 28),Z1553,Z2668,Z3828⟩,⟨Z809,Z1830,Z2858,Z3953⟩,⟨Z1034,(R (R Z2191 u41 41) u59 59),Z3322,Z4022⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4120,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u92 Z1438 92),Z2458,Z3620⟩,⟨Z652,Z1579,(R (R Z2722 u49 49) u61 61),Z3883⟩,⟨Z875,(R u37 (R Z1888 u5 5) 37),(R Z2911 u128 128),Z3970⟩,⟨Z1106,Z2232,Z3384,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4060,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1182,(R Z2273 u106 106),Z3458⟩,⟨⟨Z444,Z4142,Z444,Z444⟩,Z1504,(R Z2564 u49 49),Z3716⟩,⟨(R u71 Z739 71),(R u92 Z1633 92),Z2790,(R Z3921 u106 106)⟩,⟨Z928,(R u37 (R u7 Z1971 7) 37),(R (R Z3208 u125 125) u128 128),Z3991⟩⟩,⟨⟨⟨Z160,Z4077,Z160,Z160⟩,Z1224,Z2348,Z3536⟩,⟨⟨Z509,Z4158,Z509,Z509⟩,Z1533,Z2653,Z3776⟩,⟨Z773,(R (R (R Z1760 u66 66) u97 97) u106 106),Z2811,Z3940⟩,⟨(R Z991 u28 28),Z2054,Z3272,Z4009⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4108,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u92 Z1372 92),Z2408,Z3595⟩,⟨(R u92 Z588 92),Z1557,Z2681,Z3854⟩,⟨(R u1 Z817 1),Z1844,Z2880,Z3957⟩,⟨(R Z1046 u5 5),(R (R Z2217 u105 105) u123 123),Z3330,Z4026⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4125,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u92 Z1442 92),Z2472,Z3651⟩,⟨Z679,Z1589,(R u113 (R u101 Z2738 101) 113),Z3895⟩,⟨Z880,(R u101 Z1895 101),(R u58 (R u57 Z2950 57) 58),Z3974⟩,⟨Z1124,Z2238,Z3390,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4064,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1193,(R u37 Z2291 37),Z3481⟩,⟨⟨Z454,Z4146,Z454,Z454⟩,Z1508,(R (R Z2615 u49 49) u59 59),Z3724⟩,⟨(R u71 Z748 71),(R u37 (R u1 Z1666 1) 37),Z2794,Z3926⟩,⟨Z940,(R u101 (R u71 Z1997 71) 101),(R (R Z3233 u59 59) u61 61),Z3995⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4087,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1230,Z2371,Z3563⟩,⟨⟨(R Z541 u73 73),Z4162,(R Z541 u73 73),(R Z541 u73 73)⟩,Z1539,Z2657,Z3791⟩,⟨Z777,Z1787,Z2821,Z3944⟩,⟨(R Z996 u28 28),Z2058,Z3280,Z4013⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4112,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u92 Z1424 92),Z2418,Z3610⟩,⟨Z609,Z1562,Z2687,Z3863⟩,⟨(R u113 (R u65 Z847 65) 113),Z1855,Z2885,Z3961⟩,⟨Z1064,(R (R Z2222 u105 105) u123 123),Z3339,Z4030⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4129,(R u71 Z362 71),(R u71 Z362 71)⟩,(R (R Z1469 u25 25) u61 61),(R Z2485 u128 128),Z3656⟩,⟨Z700,Z1595,Z2754,Z3900⟩,⟨Z897,(R u37 Z1906 37),(R u58 (R u57 Z2954 57) 58),Z3978⟩,⟨(R u7 Z1135 7),Z2242,Z3427,Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4053,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1151,Z2258,Z3437⟩,⟨⟨(R u71 Z370 71),(R Z4135 u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1496 u89 89) u125 125),(R u121 (R u113 Z2523 113) 121),Z3670⟩,⟨(R u7 Z710 7),Z1609,Z2772,Z3906⟩,⟨(R Z913 u66 66),(R u101 Z1933 101),(R u92 Z3098 92),Z3983⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4070 u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1200,Z2329,Z3510⟩,⟨⟨Z493,Z4151,Z493,Z493⟩,Z1515,(R u113 Z2632 113),Z3757⟩,⟨Z764,Z1726,Z2799,Z3932⟩,⟨Z970,Z2025,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4000⟩⟩,⟨⟨⟨Z267,Z4097,Z267,Z267⟩,(R (R Z1339 u89 89) u122 122),Z2383,Z3574⟩,⟨⟨Z555,Z4167,Z555,Z555⟩,Z1545,Z2665,Z3823⟩,⟨Z799,(R Z1814 u97 97),Z2841,Z3950⟩,⟨Z1028,(R Z2139 u41 41),Z3318,Z4018⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4117,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u92 Z1434 92),Z2442,Z3617⟩,⟨Z635,Z1568,Z2696,Z3880⟩,⟨Z865,Z1870,(R Z2907 u128 128),Z3966⟩,⟨Z1097,Z2228,Z3372,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4057,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1172 71),Z2269,Z3446⟩,⟨⟨(R (R Z410 u25 25) u41 41),(R Z4139 u106 106),(R (R Z410 u25 25) u41 41),(R (R Z410 u25 25) u41 41)⟩,Z1501,(R u113 (R Z2537 u97 97) 113),Z3707⟩,⟨(R u7 Z722 7),Z1630,Z2784,Z3915⟩,⟨Z922,(R u101 Z1939 101),(R (R (R Z3205 u122 122) u125 125) u128 128),Z3988⟩⟩,⟨⟨⟨Z157,Z4074,Z157,Z157⟩,Z1217,Z2342,Z3524⟩,⟨⟨Z499,Z4155,Z499,Z499⟩,Z1529,Z2648,Z3762⟩,⟨Z770,Z1734,Z2807,Z3936⟩,⟨Z977,Z2031,Z3267,Z4005⟩⟩,⟨⟨⟨Z293,(R Z4105 u106 106),Z293,Z293⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2392,Z3579⟩,⟨(R Z570 u28 28),Z1554,Z2675,Z3829⟩,⟨Z810,Z1831,Z2859,Z3954⟩,⟨Z1036,(R (R Z2193 u41 41) u59 59),Z3325,Z4023⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4121,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u92 Z1439 92),Z2460,Z3632⟩,⟨Z659,Z1583,(R u101 Z2729 101),Z3884⟩,⟨Z876,(R u101 Z1889 101),(R u58 (R u57 Z2947 57) 58),(R Z3971 u106 106)⟩,⟨Z1109,Z2233,Z3385,Z4040⟩⟩⟩,⟨⟨⟨⟨Z61,Z4061,Z61,Z61⟩,Z1183,(R Z2275 u106 106),Z3463⟩,⟨⟨Z451,Z4143,Z451,Z451⟩,Z1505,(R u113 Z2568 113),Z3719⟩,⟨(R u71 Z742 71),Z1634,Z2791,(R Z3922 u106 106)⟩,⟨Z930,(R u37 (R u7 Z1973 7) 37),(R (R Z3209 u122 122) u125 125),Z3992⟩⟩,⟨⟨⟨Z161,Z4078,Z161,Z161⟩,Z1227,Z2358,Z3540⟩,⟨⟨Z512,Z4159,Z512,Z512⟩,Z1534,Z2654,Z3784⟩,⟨Z774,(R (R (R Z1763 u66 66) u97 97) u106 106),Z2813,Z3941⟩,⟨(R Z992 u28 28),Z2055,Z3273,Z4010⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4109,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1393 u89 89) u123 123),Z2409,Z3596⟩,⟨Z599,Z1558,Z2682,Z3858⟩,⟨(R u1 Z823 1),Z1849,Z2881,Z3958⟩,⟨Z1054,(R (R Z2219 u105 105) u123 123),Z3333,Z4027⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4126,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u92 Z1445 92),(R Z2482 u128 128),Z3652⟩,⟨Z685,Z1591,(R u101 Z2742 101),Z3896⟩,⟨Z882,(R u101 Z1896 101),(R u58 (R u57 Z2951 57) 58),Z3975⟩,⟨Z1125,Z2239,Z3395,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4065,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1194,(R u101 Z2304 101),Z3500⟩,⟨⟨Z455,Z4147,Z455,Z455⟩,Z1511,(R (R Z2616 u49 49) u59 59),Z3752⟩,⟨(R u71 Z749 71),(R u37 (R u1 Z1672 1) 37),Z2795,Z3927⟩,⟨Z943,(R u101 (R u71 Z1999 71) 101),(R (R Z3234 u59 59) u61 61),Z3996⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4089,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1234,Z2375,Z3564⟩,⟨⟨Z546,Z4163,Z546,Z546⟩,Z1541,Z2659,Z3792⟩,⟨Z778,Z1788,Z2824,Z3945⟩,⟨(R u92 Z1001 92),Z2059,Z3282,Z4014⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4113,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u92 Z1427 92),Z2420,Z3613⟩,⟨Z612,Z1563,Z2688,Z3864⟩,⟨(R u65 Z849 65),Z1866,Z2886,Z3962⟩,⟨Z1067,Z2223,Z3341,Z4031⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4131,(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1470 u25 25) u61 61),(R Z2486 u128 128),Z3660⟩,⟨Z701,Z1597,Z2764,Z3901⟩,⟨Z899,(R u37 Z1907 37),(R u58 (R u57 Z2955 57) 58),Z3979⟩,⟨(R u7 Z1137 7),Z2243,Z3432,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4054,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1163 71),Z2259,Z3439⟩,⟨⟨Z386,(R Z4136 u106 106),Z386,Z386⟩,(R Z1497 u125 125),(R u121 (R u113 Z2525 113) 121),Z3689⟩,⟨(R u7 Z716 7),(R Z1627 u28 28),Z2780,Z3908⟩,⟨Z917,(R u101 Z1934 101),(R (R (R Z3099 u122 122) u123 123) u128 128),Z3984⟩⟩,⟨⟨⟨Z141,Z4071,Z141,Z141⟩,Z1202,Z2330,Z3512⟩,⟨⟨Z494,Z4152,Z494,Z494⟩,Z1516,(R u113 Z2633 113),Z3758⟩,⟨Z765,Z1727,Z2802,Z3933⟩,⟨Z971,Z2028,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4001⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4099,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1341,Z2385,Z3575⟩,⟨Z557,Z1546,Z2666,Z3824⟩,⟨Z804,(R Z1817 u97 97),Z2843,(R Z3951 u106 106)⟩,⟨Z1030,Z2170,Z3319,Z4019⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4118,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u92 Z1435 92),Z2444,Z3618⟩,⟨(R (R Z646 u69 69) u73 73),Z1569,Z2700,Z3881⟩,⟨Z868,(R u37 Z1874 37),(R Z2909 u128 128),Z3968⟩,⟨Z1098,Z2229,Z3373,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4058,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1174 71),(R Z2270 u106 106),Z3449⟩,⟨⟨Z440,Z4140,Z440,Z440⟩,Z1502,Z2541,Z3708⟩,⟨(R u7 Z723 7),(R Z1631 u28 28),Z2786,Z3916⟩,⟨Z924,(R u101 Z1940 101),(R (R (R Z3206 u122 122) u125 125) u128 128),Z3989⟩⟩,⟨⟨⟨Z158,Z4075,Z158,Z158⟩,Z1221,Z2344,Z3528⟩,⟨⟨Z500,Z4156,Z500,Z500⟩,Z1531,Z2650,Z3763⟩,⟨Z771,Z1735,Z2808,Z3938⟩,⟨Z982,Z2034,Z3268,Z4007⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4106,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2394,Z3589⟩,⟨(R Z571 u28 28),Z1555,Z2678,Z3830⟩,⟨Z811,Z1842,Z2869,Z3955⟩,⟨Z1038,(R (R Z2194 u41 41) u59 59),Z3327,Z4024⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4122,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u92 Z1440 92),Z2461,Z3635⟩,⟨Z675,Z1586,(R u113 (R u101 Z2732 101) 113),Z3885⟩,⟨Z877,(R u101 Z1891 101),(R u58 (R u57 Z2948 57) 58),Z3972⟩,⟨Z1112,Z2234,Z3386,(R Z4041 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4062,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1187,Z2276,Z3477⟩,⟨⟨Z452,Z4144,Z452,Z452⟩,Z1506,(R Z2593 u122 122),Z3721⟩,⟨(R u71 Z745 71),(R u92 Z1637 92),Z2792,Z3924⟩,⟨Z932,(R u37 (R u7 Z1974 7) 37),(R (R Z3210 u122 122) u128 128),Z3993⟩⟩,⟨⟨⟨Z164,Z4079,Z164,Z164⟩,Z1228,Z2365,Z3545⟩,⟨⟨Z519,Z4160,Z519,Z519⟩,Z1535,Z2655,Z3786⟩,⟨Z775,Z1765,Z2815,Z3942⟩,⟨(R Z994 u28 28),Z2056,Z3274,Z4011⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4110,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u92 Z1422 92),Z2411,Z3599⟩,⟨Z602,Z1559,Z2684,Z3860⟩,⟨(R (R Z833 u25 25) u49 49),Z1850,Z2883,Z3959⟩,⟨Z1056,(R (R Z2220 u105 105) u123 123),Z3335,Z4028⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4127,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1447,Z2483,Z3653⟩,⟨Z689,Z1592,(R u113 (R u101 Z2745 101) 113),Z3897⟩,⟨Z891,(R u101 Z1901 101),(R u58 (R u57 Z2952 57) 58),Z3976⟩,⟨Z1127,Z2240,Z3397,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4067,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1195,(R u101 Z2311 101),Z3503⟩,⟨⟨Z458,Z4148,Z458,Z458⟩,Z1512,(R (R Z2618 u49 49) u59 59),Z3753⟩,⟨(R u71 Z751 71),Z1712,Z2796,Z3928⟩,⟨Z950,(R u101 (R u71 Z2000 71) 101),(R Z3236 u59 59),Z3997⟩⟩,⟨⟨⟨Z247,Z4091,Z247,Z247⟩,Z1288,(R Z2377 u106 106),Z3566⟩,⟨⟨Z547,Z4164,Z547,Z547⟩,Z1542,Z2660,Z3794⟩,⟨Z787,Z1791,Z2829,Z3946⟩,⟨(R u92 Z1007 92),Z2060,Z3283,Z4015⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4114 u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u92 Z1429 92),Z2427,Z3614⟩,⟨(R Z621 u5 5),Z1564,Z2690,Z3866⟩,⟨(R u113 (R u65 Z853 65) 113),Z1867,Z2888,Z3963⟩,⟨(R Z1072 u69 69),Z2224,Z3351,Z4032⟩⟩,⟨⟨⟨(R u71 Z365 71),(R Z4132 u106 106),(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1473 u25 25) u61 61),(R Z2487 u128 128),Z3661⟩,⟨Z703,Z1598,Z2765,Z3903⟩,⟨Z901,(R u37 Z1909 37),(R u58 (R u57 Z2956 57) 58),Z3980⟩,⟨(R u7 Z1139 7),Z2254,Z3433,Z4049⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
