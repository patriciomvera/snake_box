import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2446751 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1105999) (lf 155653) (lf 155653)) (lf 96218878664867) (lf 1712209) (lf 139104396091565)) (node (node (lf 1695889) (lf 13892911144) (lf 1695889) (lf 1695889)) (lf 8855234388183685070992) (lf 119311441764553) (lf 7852564565)) (node (node (lf 10805780617) (lf 15435874371) (lf 10805780617) (lf 10805780617)) (lf 1548461) (lf 140202833862875) (lf 3244303)) (node (node (lf 55528357404707) (lf 139653278580836) (lf 55528357404707) (lf 55528357404707)) (lf 7822338331541218279556) (lf 66528037642341) (lf 3473751))) (node (node (node (lf 13221568645) (lf 16912449543) (lf 13221568645) (lf 13221568645)) (lf 59926403964965) (lf 5704933395) (lf 69826438324327)) (node (node (lf 11879456905) (lf 116559775957036) (lf 11879456905) (lf 11879456905)) (lf 11437260579666835849238) (lf 8265118743802991411352) (lf 8523849851)) (node (node (lf 14832345243) (lf 126457259802696) (lf 14832345243) (lf 14832345243)) (lf 11732696719070832476190) (lf 123709890961617) (lf 3211559)) (node (lf 8412490009117514285188) (lf 99135754527527676485877768) (lf 136904835915977) (lf 3408231))) (node (node (node (lf 1122313) (lf 123155503644696) (lf 1122313) (lf 1122313)) (lf 7449600047) (lf 1761367) (lf 62129856946257)) (node (node (lf 1286297) (lf 123157516910646) (lf 1286297) (lf 1286297)) (lf 1515673) (lf 68725987057749) (lf 69826438225983)) (node (node (lf 14966595743) (lf 16107823216) (lf 14966595743) (lf 14966595743)) (lf 12819308721) (lf 107598678076773038304280644) (lf 3359035)) (node (lf 8486285992611741450374) (lf 1695949) (lf 7449976939) (lf 3408249))) (node (node (node (lf 1155085) (lf 14228357204) (lf 1155085) (lf 1155085)) (lf 62125695639569) (lf 66526963769431) (lf 1007733)) (node (node (lf 47832447049751) (lf 126456320278586) (lf 47832447049751) (lf 47832447049751)) (lf 104466222637210) (lf 121510330736797) (lf 8121098337)) (node (node (lf 15100813469) (lf 125358687682646) (lf 15100813469) (lf 15100813469)) (lf 1630403) (lf 13208337187768711561254) (lf 3539273)) (node (lf 101716705222823) (lf 15906513101) (lf 68727060930605) (lf 10200743943)))) (node (node (node (node (lf 1335429) (lf 14362001415) (lf 1335429) (lf 1335429)) (lf 129204227498147) (lf 123709085556937) (lf 130307497500845)) (node (node (lf 1695903) (lf 125355600674856) (lf 1695903) (lf 1695903)) (lf 3959840803) (lf 136903762043081) (lf 2039991)) (node (node (lf 7969822190145161576584) (lf 16643981379) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16980091053) (lf 140202833862815) (lf 3211543)) (node (node (lf 55528357404677) (lf 139653412798566) (lf 55528357404677) (lf 55528357404677)) (lf 56630687899719) (lf 66527500738601) (lf 3162463))) (node (node (node (lf 1351813) (lf 10470227992) (lf 1351813) (lf 1351813)) (lf 90673421238059478307602444) (lf 1744981) (lf 132507192090855)) (node (node (lf 14027202705) (lf 126455380754476) (lf 14027202705) (lf 14027202705)) (lf 1515577) (lf 6241869907) (lf 8255135803)) (node (node (lf 12684861581) (lf 139651399532616) (lf 12684861581) (lf 12684861581)) (lf 17114325179) (lf 1013431976714764496) (lf 3506473)) (node (lf 30239724216359) (lf 128107132035209) (lf 132506789388457) (lf 3228009))) (node (node (node (lf 40134926016521) (lf 136349643374616) (lf 40134926016521) (lf 40134926016521)) (lf 16040468655) (lf 12617996333166656897046) (lf 132507192074449)) (node (node (lf 1745049) (lf 136351656640566) (lf 1745049) (lf 1745049)) (lf 16711622809) (lf 139103322218715) (lf 17114587327)) (node (node (lf 12819095703) (lf 16913129596) (lf 12819095703) (lf 12819095703)) (lf 855787295642878112) (lf 107598678076773038304034852) (lf 3244349)) (node (lf 57727112241189) (lf 1794255) (lf 16040960235) (lf 3506553))) (node (node (node (lf 95118293049477) (lf 15436316774) (lf 95118293049477) (lf 95118293049477)) (lf 11879702697) (lf 66526426882073) (lf 1007715)) (node (node (lf 118208171548823) (lf 139650460008506) (lf 118208171548823) (lf 118208171548823)) (lf 68723570860077) (lf 8265136760400524181660) (lf 3252619)) (node (node (lf 15100813457) (lf 138552827412566) (lf 15100813457) (lf 15100813457)) (lf 55531042054213) (lf 1071984270166769830) (lf 3260747)) (node (lf 128104447402121) (lf 13758931085) (lf 68726792233005) (lf 11274616839)))) (node (node (node (node (lf 1335443) (lf 15301640199) (lf 1335443) (lf 1335443)) (lf 129205167055019) (lf 132506252353737) (lf 8855504637150434525356)) (node (node (lf 2214731785) (lf 138549740404776) (lf 2214731785) (lf 2214731785)) (lf 1499191) (lf 123709622493337) (lf 1892567)) (node (node (lf 120407194837147) (lf 17046683715) (lf 120407194837147) (lf 120407194837147)) (lf 16980091037) (lf 9371950412022486253726) (lf 3490073)) (node (node (lf 15369281699) (lf 138555109113976) (lf 15369281699) (lf 15369281699)) (lf 127008023060679) (lf 62129453998121) (lf 3514795))) (node (node (node (lf 73735) (lf 102264782405656) (lf 73735) (lf 73735)) (lf 8707709976289488486564) (lf 12544308438262711230546) (lf 132507192058031)) (node (node (lf 1269907) (lf 139649520484396) (lf 1269907) (lf 1269907)) (lf 66524279021593) (lf 14967087323) (lf 16980476124)) (node (node (lf 2214846487) (lf 14362992726) (lf 2214846487) (lf 2214846487)) (lf 17114325167) (lf 1013430876934635680) (lf 3522861)) (node (lf 56628540203047) (lf 8560226109437932765320) (lf 136905372803273) (lf 3309935))) (node (node (node (lf 92919001391241) (lf 11544002604) (lf 92919001391241) (lf 92919001391241)) (lf 12819226791) (lf 14967054551) (lf 132507057856689)) (node (node (lf 954848893111255172) (lf 13087752250) (lf 954848893111255172) (lf 954848893111255172)) (lf 136901614182553) (lf 139103053766813) (lf 8523849841)) (node (node (lf 53328528744465) (lf 123159530176596) (lf 53328528744465) (lf 53328528744465)) (lf 104465954111648) (lf 129757943210148) (lf 3547567)) (node (lf 31339370061861) (lf 1925339) (lf 1941613) (lf 3375485))) (node (node (node (lf 918828892453707908) (lf 17046929534) (lf 918828892453707908) (lf 918828892453707908)) (lf 132503030833321) (lf 66526426865737) (lf 811059)) (node (node (lf 1253401) (lf 1695939) (lf 1253401) (lf 1253401)) (lf 12685107357) (lf 9298167940976408625308) (lf 3416479)) (node (node (lf 87650737709102135901454371) (lf 131956428636256) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 55531042021381) (lf 57731273498697) (lf 3375445)) (node (lf 8560081976655523119240) (lf 663631) (lf 132507057873069) (lf 12214255623)))) (node (node (node (node (lf 1089541) (lf 16107044871) (lf 1089541) (lf 1089541)) (lf 1053944579064422562) (lf 8265082710607389065360) (lf 1957999)) (node (node (lf 10805715085) (lf 11543273516) (lf 10805715085) (lf 10805715085)) (lf 34638307581975) (lf 123709622395033) (lf 8120901689)) (node (node (lf 981871590655615122) (lf 116561655005256) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638576148511) (lf 123710025212065) (lf 3178785)) (node (lf 125905424130181) (lf 1646665) (lf 128108608659657) (lf 3457381))) (node (node (node (lf 1122439) (lf 10201194520) (lf 1122439) (lf 1122439)) (lf 3288719399) (lf 14832836821) (lf 8855513644349823500462)) (node (node (lf 14295441555) (lf 12214460470) (lf 14295441555) (lf 14295441555)) (lf 12416639145) (lf 1810525) (lf 139104060407996)) (node (node (lf 4228112407) (lf 15302516836) (lf 4228112407) (lf 4228112407)) (lf 9371806279240076607646) (lf 7181492323) (lf 3424567)) (node (lf 100617059377319) (lf 647245) (lf 8855486620552901755048) (lf 3506547))) (node (node (node (lf 6198790635083801870468) (lf 1597596) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 26941189365801) (lf 48934106603593) (lf 1085498367919587504)) (node (node (lf 30238650343447) (lf 116560715481146) (lf 30238650343447) (lf 30238650343447)) (lf 105016045559963) (lf 139103322218701) (lf 8523751521)) (node (node (lf 15100813471) (lf 136353669906516) (lf 15100813471) (lf 15100813471)) (lf 581699) (lf 1892455) (lf 3375433)) (node (lf 89464347826474012186542088) (lf 7315628109) (lf 68726792478765) (lf 3473789))) (node (node (node (lf 9961593105864873607174) (lf 11274838056) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879653521) (lf 53332287234073) (lf 8121131109)) (node (node (lf 10330573028832560988168) (lf 15033172035) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 16980091067) (lf 69825364451415) (lf 3383707)) (node (node (lf 93469629776035) (lf 126459138850916) (lf 93469629776035) (lf 93469629776035)) (lf 117111478853765) (lf 62129454243881) (lf 3490133)) (node (lf 1400875) (lf 1712335) (lf 139104396091621) (lf 1597447))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1695879) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082665643) (lf 53331750395977) (lf 132507057627309)) (node (node (lf 1302663) (lf 116559507521576) (lf 1302663) (lf 1302663)) (lf 3959873587) (lf 123709622509769) (lf 2089209)) (node (node (lf 14563877001) (lf 15436636262) (lf 14563877001) (lf 14563877001)) (lf 1548445) (lf 123710025195679) (lf 3260687)) (node (node (lf 24741763391493) (lf 131956831289446) (lf 24741763391493) (lf 24741763391493)) (lf 8412634141899923931268) (lf 62129454227529) (lf 3490135))) (node (node (node (lf 1155205) (lf 16912539772) (lf 1155205) (lf 1155205)) (lf 33538393350181) (lf 6107619411) (lf 69826438291503)) (node (node (lf 14026940553) (lf 117659287601196) (lf 14026940553) (lf 14026940553)) (lf 11437260579116744491030) (lf 9150562459341049888920) (lf 8389615675)) (node (node (lf 121506572230797) (lf 131954818023496) (lf 121506572230797) (lf 121506572230797)) (lf 12819325111) (lf 123709890961569) (lf 3375401)) (node (lf 1368103) (lf 99135754527527676485861384) (lf 136904835915945) (lf 3457383))) (node (node (node (lf 22541666164741) (lf 125354526933016) (lf 22541666164741) (lf 22541666164741)) (lf 11879702699) (lf 48934106488855) (lf 62129856946225)) (node (node (lf 14295474329) (lf 125356540198966) (lf 14295474329) (lf 14295474329)) (lf 2039993) (lf 68725718556749) (lf 14093884496544365527102)) (node (node (lf 10671579287) (lf 16643981391) (lf 10671579287) (lf 10671579287)) (lf 12819308705) (lf 107598678076773038304280612) (lf 3391803)) (node (lf 8486322024707295297670) (lf 1679555) (lf 7315742819) (lf 3424633))) (node (node (node (lf 1207006482650996740) (lf 14362574934) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 11216124826914795126800) (lf 53332287348761) (lf 958563)) (node (node (lf 84023517438318590189256710) (lf 131953878499386) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 855787295844155546) (lf 139103053717661) (lf 3187075)) (node (node (lf 10805780625) (lf 126458199326806) (lf 10805780625) (lf 10805780625)) (lf 1613893) (lf 13208364209916567142438) (lf 3162443)) (node (lf 97318121824393) (lf 14027432077) (lf 68726792429645) (lf 10201653272)))) (node (node (node (node (lf 1597573) (lf 14362402902) (lf 1597573) (lf 1597573)) (lf 129205167038635) (lf 132505178579145) (lf 139104127393965)) (node (node (lf 1695919) (lf 126455112319016) (lf 1695919) (lf 1695919)) (lf 1515685) (lf 136903762043033) (lf 2089191)) (node (node (lf 1269787) (lf 16644595832) (lf 1269787) (lf 1269787)) (lf 16980091037) (lf 8265145767599913156766) (lf 3375385)) (node (node (lf 10773348923200854310916) (lf 136355548954736) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 98530627489893313900199942) (lf 57731139051561) (lf 3211615))) (node (node (node (lf 1613957) (lf 92369177608216) (lf 1613957) (lf 1613957)) (lf 130303739125925) (lf 51132995625029) (lf 140203907735787)) (node (node (lf 7674638256168252833928) (lf 131952938975276) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 31339772715033) (lf 6241869851) (lf 2072701)) (node (node (lf 14832345229) (lf 14227767375) (lf 14832345229) (lf 14832345229)) (lf 12819292335) (lf 1013431976714764448) (lf 3522857)) (node (lf 56628003282983) (lf 128107668906121) (lf 136904835899593) (lf 3309933))) (node (node (node (lf 40134926082057) (lf 138548666662936) (lf 40134926082057) (lf 40134926082057)) (lf 11745452199) (lf 12617969311018801217558) (lf 132507192074417)) (node (node (lf 1286277) (lf 138550679928886) (lf 1286277) (lf 1286277)) (lf 12416524441) (lf 123709890977949) (lf 140203773386943)) (node (node (lf 14966579351) (lf 17046683727) (lf 14966579351) (lf 14966579351)) (lf 104466222612656) (lf 130307766132901) (lf 3211583)) (node (lf 57727649128487) (lf 1925327) (lf 15906726059) (lf 3539321))) (node (node (node (lf 112711552966797) (lf 16107405424) (lf 112711552966797) (lf 112711552966797)) (lf 132503030849705) (lf 53332287332425) (lf 1007699)) (node (node (lf 6715326495144419672198) (lf 13422362691) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 173731159187514) (lf 9298167940976811344028) (lf 3285391)) (node (node (lf 8264866511433774596240) (lf 139652339056726) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 46734143692805) (lf 1908841) (lf 3293515)) (node (lf 128104984289445) (lf 15906611405) (lf 110016382146554406048989228) (lf 11275395112)))) (node (node (node (node (lf 1597587) (lf 15301927012) (lf 1597587) (lf 1597587)) (lf 129205167022243) (lf 123709085524113) (lf 9298240007368015970476)) (node (node (lf 3288473609) (lf 139649252048936) (lf 3288473609) (lf 3288473609)) (lf 31339772698647) (lf 136903762026697) (lf 1892535)) (node (node (lf 102814874558611) (lf 17047249022) (lf 102814874558611) (lf 102814874558611)) (lf 139100905906333) (lf 1843297) (lf 3522841)) (node (node (lf 11611218085) (lf 139654620758136) (lf 11611218085) (lf 11611218085)) (lf 7896134315035445444742) (lf 66527500509225) (lf 3375461))) (node (node (node (lf 188423) (lf 10201096216) (lf 188423) (lf 188423)) (lf 8707709976289488486540) (lf 12544308436063486623812) (lf 140203907735727)) (node (node (lf 10403111059) (lf 102266795671606) (lf 10403111059) (lf 10403111059)) (lf 1515703) (lf 14832853147) (lf 16980476092)) (node (node (lf 4228128799) (lf 15033172047) (lf 4228128799) (lf 4228128799)) (lf 17114325151) (lf 6913040483) (lf 3309873)) (node (lf 88858040197222780681601030) (lf 8560262138234951729288) (lf 136905372803241) (lf 3482023))) (node (node (node (lf 110511187435657) (lf 12215091254) (lf 110511187435657) (lf 110511187435657)) (lf 16040452263) (lf 999917878962077846) (lf 132507057660081)) (node (node (lf 1237015) (lf 109963645616186) (lf 1237015) (lf 1237015)) (lf 1531963) (lf 123709890928845) (lf 8523849825)) (node (node (lf 1297089471455674384) (lf 125358553464916) (lf 1297089471455674384) (lf 1297089471455674384)) (lf 103366442483872) (lf 127558718357668) (lf 3211591)) (node (lf 26940786647049) (lf 1053962173398220994) (lf 68727060930667) (lf 3391869))) (node (node (node (lf 647185) (lf 94569274638376) (lf 647185) (lf 647185)) (lf 11879686289) (lf 48933972287513) (lf 679987)) (node (node (lf 31337759301641) (lf 14227767363) (lf 31337759301641) (lf 31337759301641)) (lf 16980091067) (lf 1826911) (lf 3482023)) (node (node (lf 11208532131) (lf 136354475212896) (lf 11208532131) (lf 11208532131)) (lf 117111747322053) (lf 57731273498665) (lf 3391829)) (node (lf 8560118005452542083208) (lf 647239) (lf 139104127639781) (lf 12214919222)))) (node (node (node (node (lf 2483101701) (lf 16107233392) (lf 2483101701) (lf 2483101701)) (lf 1417261) (lf 8855446076609906966672) (lf 62129856929895)) (node (node (lf 11879456909) (lf 13087637548) (lf 11879456909) (lf 11879456909)) (lf 11437260579666835947558) (lf 136904298930329) (lf 13872496542763149099064)) (node (node (lf 981886983952621714) (lf 117661166649416) (lf 981886983952621714) (lf 981886983952621714)) (lf 69823216705591) (lf 123710025179345) (lf 3359011)) (node (lf 11611185285) (lf 40136939708425) (lf 136905372803303) (lf 3506533))) (node (node (node (lf 1237127) (lf 13892780056) (lf 1237127) (lf 1237127)) (lf 4228259887) (lf 14564368581) (lf 9372026984762365821102)) (node (node (lf 1286291) (lf 13893025846) (lf 1286291) (lf 1286291)) (lf 12416639129) (lf 53332555817045) (lf 2089087)) (node (node (lf 6375858207) (lf 15435874383) (lf 6375858207) (lf 6375858207)) (lf 12819341497) (lf 6913024035) (lf 3473719)) (node (lf 127005338443943) (lf 745551) (lf 9150634525732254580904) (lf 3539315))) (node (node (node (lf 7379382255801213173892) (lf 13423050824) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 62125695688745) (lf 66526426882133) (lf 1085498367919390896)) (node (node (lf 47830836387863) (lf 117660227125306) (lf 47830836387863) (lf 47830836387863)) (lf 105015911211163) (lf 123709890863261) (lf 8389599345)) (node (node (lf 10805813401) (lf 138552693194836) (lf 10805813401) (lf 10805813401)) (lf 680003) (lf 56631493189671) (lf 3408201)) (node (lf 89464347826477860678582280) (lf 7315496973) (lf 68727060930661) (lf 3383707))) (node (node (node (lf 1187975) (lf 13087604776) (lf 1187975) (lf 1187975)) (lf 16174686377) (lf 66526963769369) (lf 8121131093)) (node (node (lf 84628054252200188107210760) (lf 15033983072) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 103916399599773) (lf 69825364418591) (lf 3244301)) (node (node (lf 1351717) (lf 131956697071716) (lf 1351717) (lf 1351717)) (lf 125907571875973) (lf 66527500755017) (lf 3539285)) (node (lf 32438613270563) (lf 1695943) (lf 132507057823949) (lf 1105987))))) (node (node (node (node (node (lf 1106053) (lf 14227767303) (lf 1106053) (lf 1106053)) (lf 129204361732267) (lf 62127843418185) (lf 139104127590605)) (node (node (lf 1433735) (lf 117659019165736) (lf 1433735) (lf 1433735)) (lf 3691405347) (lf 136904298930391) (lf 2040039)) (node (node (lf 14564139161) (lf 16107044931) (lf 14564139161) (lf 14564139161)) (lf 2072765) (lf 140202833862871) (lf 3293455)) (node (node (lf 55528357437477) (lf 136354877866086) (lf 55528357437477) (lf 55528357437477)) (lf 8412670172895966150788) (lf 62129454227497) (lf 3539287))) (node (node (node (lf 11074117765) (lf 17046683655) (lf 11074117765) (lf 11074117765)) (lf 90671650296583557193433100) (lf 5839151123) (lf 110620845065368920025317422)) (node (node (lf 11879587985) (lf 123156845821996) (lf 11879587985) (lf 11879587985)) (lf 105015642742935) (lf 1794139) (lf 8523833403)) (node (node (lf 10805813389) (lf 136352864600136) (lf 10805813389) (lf 10805813389)) (lf 12819325103) (lf 123709890896033) (lf 3408169)) (node (lf 30239321546787) (lf 119311039013061) (lf 136905372803301) (lf 3506535))) (node (node (node (lf 40134925950981) (lf 126454038577176) (lf 40134925950981) (lf 40134925950981)) (lf 11879702695) (lf 52232641470535) (lf 132507192107217)) (node (node (lf 1253509) (lf 126456051843126) (lf 1253509) (lf 1253509)) (lf 12416524441) (lf 12839492374438441861196) (lf 17114718431)) (node (node (lf 12819095707) (lf 16644694136) (lf 12819095707) (lf 12819095707)) (lf 12819243169) (lf 107598382910851810972958756) (lf 3440955)) (node (lf 1384489) (lf 1794253) (lf 7315742763) (lf 3449251))) (node (node (node (lf 95118293082253) (lf 15033663584) (lf 95118293082253) (lf 95118293082253)) (lf 11879702701) (lf 66526426882121) (lf 958547)) (node (node (lf 118207768879251) (lf 136351925076026) (lf 118207768879251) (lf 118207768879251)) (lf 103366643761306) (lf 139103053652125) (lf 3195139)) (node (node (lf 123705863905425) (lf 131955757547606) (lf 123705863905425) (lf 123705863905425)) (lf 46734412161093) (lf 13208364209366475784230) (lf 3195211)) (node (lf 128104984289447) (lf 14832738501) (lf 68726792429613) (lf 1277959)))) (node (node (node (node (lf 1204359) (lf 15033171975) (lf 1204359) (lf 1204359)) (lf 102816082649251) (lf 132506252353741) (lf 9298240007368016167116)) (node (node (lf 927837191354318982) (lf 131952670539816) (lf 927837191354318982) (lf 927837191354318982)) (lf 1548453) (lf 123709622493385) (lf 2089175)) (node (node (lf 1270064574955216914) (lf 16912449603) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 12684992669) (lf 9371954918371161129118) (lf 3408153)) (node (node (lf 11342749859) (lf 138554572243056) (lf 11342749859) (lf 11342749859)) (lf 98531217785703672605851654) (lf 66528037642313) (lf 3277151))) (node (node (node (lf 13221798021) (lf 94568200896536) (lf 13221798021) (lf 13221798021)) (lf 130304812884139) (lf 102762974726248130400632900) (lf 132507192090799)) (node (node (lf 1204243) (lf 136350985551916) (lf 1204243) (lf 1204243)) (lf 66524279136297) (lf 6376087635) (lf 114852565098911132447113276)) (node (node (lf 8117414157133615939724) (lf 14228774996) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 12819292319) (lf 1013431976714698912) (lf 3244331)) (node (lf 56628540153895) (lf 8560262142083443769540) (lf 136904835899561) (lf 3211631))) (node (node (node (lf 92918464454789) (lf 139648178307096) (lf 92918464454789) (lf 92918464454789)) (lf 12819226795) (lf 12617996333166656798742) (lf 132507191877809)) (node (node (lf 1745053) (lf 139650191573046) (lf 1745053) (lf 1745053)) (lf 16711622825) (lf 139103053766869) (lf 140203706269886)) (node (node (lf 14966841503) (lf 17047347326) (lf 14966841503) (lf 14966841503)) (lf 104466222612640) (lf 130307497435301) (lf 3277119)) (node (lf 57728185999399) (lf 1794243) (lf 16040943787) (lf 3187075))) (node (node (node (lf 918820095555379332) (lf 16644276344) (lf 918820095555379332) (lf 918820095555379332)) (lf 16174686383) (lf 66526963769429) (lf 1007667)) (node (node (lf 7895918115861830975622) (lf 13423370312) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1548475) (lf 9298167940976811278492) (lf 3326211)) (node (node (lf 1335331) (lf 125359358771296) (lf 1335331) (lf 1335331)) (lf 55530236715013) (lf 62129454243941) (lf 3342667)) (node (lf 6789194545579406164104) (lf 14832738445) (lf 132507057873125) (lf 11543085063)))) (node (node (node (node (lf 1597603) (lf 15435874311) (lf 1597603) (lf 1597603)) (lf 1053937981860438178) (lf 132505178546321) (lf 9298226494919463764140)) (node (node (lf 5435957257) (lf 100067101294636) (lf 5435957257) (lf 5435957257)) (lf 34638307680279) (lf 136903762026649) (lf 1761463)) (node (node (lf 120409073885339) (lf 13422420040) (lf 120409073885339) (lf 120409073885339)) (lf 1564735) (lf 53332690051105) (lf 3277083)) (node (node (lf 11342749829) (lf 139654889193596) (lf 11342749829) (lf 11342749829)) (lf 8486430125394151096454) (lf 108807751488355205487820872) (lf 3391845))) (node (node (node (lf 319495) (lf 13087473688) (lf 319495) (lf 319495)) (lf 8707709974640019669132) (lf 12544308438262711230532) (lf 140203773485287)) (node (node (lf 10537345171) (lf 13087719478) (lf 10537345171) (lf 10537345171)) (lf 12416639145) (lf 14967070875) (lf 16980345020)) (node (node (lf 6375612447) (lf 15034081376) (lf 6375612447) (lf 6375612447)) (lf 140200551866543) (lf 7181475939) (lf 3359031)) (node (lf 96218610196643) (lf 8560262142083443769480) (lf 132506789159081) (lf 3359091))) (node (node (node (lf 110512261177481) (lf 12483526714) (lf 110512261177481) (lf 110512261177481)) (lf 16040583343) (lf 1777753) (lf 132506789224625)) (node (node (lf 30238247673875) (lf 12482895930) (lf 30238247673875) (lf 30238247673875)) (lf 94905178124558541550665770) (lf 139103322218709) (lf 8523817073)) (node (node (lf 10805829789) (lf 126458065109076) (lf 10805829789) (lf 10805829789)) (lf 1597507) (lf 129757741613220) (lf 3227975)) (node (lf 89464347826477860678582308) (lf 6241755205) (lf 68726792478821) (lf 3416479))) (node (node (node (lf 647199) (lf 100066832859176) (lf 647199) (lf 647199)) (lf 16174686381) (lf 66526426865689) (lf 13651140117477859147826)) (node (node (lf 48929945346057) (lf 14228676692) (lf 48929945346057) (lf 48929945346057)) (lf 12685107373) (lf 53332690034775) (lf 3514795)) (node (node (lf 11476967587) (lf 138553498501216) (lf 11476967587) (lf 11476967587)) (lf 125907840344261) (lf 66528037642343) (lf 3424597)) (node (lf 8560118009301034123400) (lf 778319) (lf 130307900350637) (lf 12482723847)))) (node (node (node (node (lf 1122437) (lf 16643981319) (lf 1122437) (lf 1122437)) (lf 26941055131685) (lf 5839167571) (lf 69826572574823)) (node (node (lf 14026940557) (lf 109962706092076) (lf 14026940557) (lf 14026940557)) (lf 11437260579666835947542) (lf 136903761928345) (lf 16712016089)) (node (node (lf 10805813403) (lf 123158724870216) (lf 10805813403) (lf 10805813403)) (lf 69823216672815) (lf 123710025179297) (lf 3391779)) (node (lf 15369347237) (lf 99135754527527676485877828) (lf 132506789404873) (lf 3539301))) (node (node (node (lf 1368199) (lf 116558433779736) (lf 1368199) (lf 1368199)) (lf 7449485359) (lf 14832804037) (lf 9372022478413690945710)) (node (node (lf 1745043) (lf 116560447045686) (lf 1745043) (lf 1745043)) (lf 101717107875993) (lf 68725718605909) (lf 8523735135)) (node (node (lf 10805829787) (lf 15436734566) (lf 10805829787) (lf 10805829787)) (lf 12819341489) (lf 1876069) (lf 3506487)) (node (lf 100617059360931) (lf 876623) (lf 9150666052579047833768) (lf 3252619))) (node (node (node (lf 7379454313395251101828) (lf 1278031) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 26941055115281) (lf 48934106603545) (lf 1085498367650955440)) (node (node (lf 47832447000599) (lf 123157785346106) (lf 47832447000599) (lf 47832447000599)) (lf 855787295844155546) (lf 139103322218653) (lf 8389599329)) (node (node (lf 123705863938201) (lf 139652204838996) (lf 123705863938201) (lf 123705863938201)) (lf 811075) (lf 13208364209916567371846) (lf 3457353)) (node (lf 89464347826477860678565896) (lf 14027432133) (lf 62129722662957) (lf 3441023))) (node (node (node (lf 1302673) (lf 109962437656616) (lf 1302673) (lf 1302673)) (lf 132503030800529) (lf 66526426767385) (lf 8389566565)) (node (node (lf 10330573028833030774792) (lf 15301640259) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 139100906021037) (lf 105785658228184424664121374) (lf 3162383)) (node (node (lf 24741763391523) (lf 136354743648356) (lf 24741763391523) (lf 24741763391523)) (lf 125908377247941) (lf 66527500754985) (lf 3359063)) (node (lf 58827831877675) (lf 1827023) (lf 132507057823917) (lf 1597575))))) (node (node (node (node (node (lf 1204357) (lf 14228185172) (lf 1204357) (lf 1204357)) (lf 102815948431523) (lf 53331750363153) (lf 139104127590573)) (node (node (lf 1433759) (lf 123156577386536) (lf 1433759) (lf 1433759)) (lf 3691405331) (lf 123709622509721) (lf 2040023)) (node (node (lf 119307817394313) (lf 16107724912) (lf 119307817394313) (lf 119307817394313)) (lf 12684992669) (lf 123710025162911) (lf 3326223)) (node (node (lf 55528088969221) (lf 138553901154406) (lf 55528088969221) (lf 55528088969221)) (lf 1630279) (lf 66527500738633) (lf 3277149))) (node (node (node (lf 13221601413) (lf 17046757502) (lf 13221601413) (lf 13221601413)) (lf 90673421238059478307651620) (lf 102157552558725185994768402) (lf 110621361578709332567638062)) (node (node (lf 14027071633) (lf 125355869110316) (lf 14027071633) (lf 14027071633)) (lf 855785096552431766) (lf 6376104027) (lf 8255266875)) (node (node (lf 14832378013) (lf 138551887888456) (lf 14832378013) (lf 14832378013)) (lf 12819325087) (lf 123709622460577) (lf 3457321)) (node (lf 56627600613411) (lf 119311039013001) (lf 132506789388489) (lf 3539303))) (node (node (node (lf 22541666230281) (lf 131951596797976) (lf 22541666230281) (lf 22541666230281)) (lf 12819243183) (lf 12617996333166656897094) (lf 132507192107185)) (node (node (lf 14295441541) (lf 131953610063926) (lf 14295441541) (lf 14295441541)) (lf 16711622825) (lf 123709890978005) (lf 17114718399)) (node (node (lf 14966579355) (lf 16912449615) (lf 14966579355) (lf 14966579355)) (lf 12685090993) (lf 107598678058756990325784612) (lf 3522875)) (node (lf 22542605918217) (lf 1925325) (lf 7181459499) (lf 3473785))) (node (node (node (lf 112711552868493) (lf 15302099044) (lf 112711552868493) (lf 112711552868493)) (lf 132503030849709) (lf 48934106505241) (lf 958515)) (node (node (lf 100615985504407) (lf 138550948364346) (lf 100615985504407) (lf 100615985504407)) (lf 1548349) (lf 9298167940976811344076) (lf 3227907)) (node (node (lf 15100813465) (lf 136353804124246) (lf 15100813465) (lf 15100813465)) (lf 55530505183301) (lf 131407143297191) (lf 3244363)) (node (lf 128105521160359) (lf 15906480325) (lf 59930162339885) (lf 1278087)))) (node (node (node (node (lf 1335431) (lf 15033491552) (lf 1335431) (lf 1335431)) (lf 129204361715875) (lf 132505178579089) (lf 9298240007368016167084)) (node (node (lf 1187857) (lf 136350717116456) (lf 1187857) (lf 1187857)) (lf 12617973924) (lf 136904298930389) (lf 2089143)) (node (node (lf 102815008792731) (lf 16913031292) (lf 102815008792731) (lf 102815008792731)) (lf 16980091053) (lf 9371954918370892693662) (lf 3473689)) (node (node (lf 11611185315) (lf 139654083887216) (lf 11611185315) (lf 11611185315)) (lf 98531217821735768159698950) (lf 66528037642281) (lf 3318163))) (node (node (node (lf 1105927) (lf 100065759117336) (lf 1105927) (lf 1105927)) (lf 6936768500368374268044) (lf 12544200349672429731908) (lf 140203907735783)) (node (node (lf 1237139) (lf 138550008840236) (lf 1237139) (lf 1237139)) (lf 66524279136281) (lf 6376087579) (lf 139104127525053)) (node (node (lf 1302559) (lf 14362001487) (lf 1302559) (lf 1302559)) (lf 17114325175) (lf 1013431976446263456) (lf 3375405)) (node (lf 56628540137507) (lf 7969930299079227113608) (lf 128108474212521) (lf 3285391))) (node (node (node (lf 110512261111941) (lf 11275567144) (lf 110512261111941) (lf 110512261111941)) (lf 16040452267) (lf 12617996332616565440534) (lf 132507057856721)) (node (node (lf 1745029) (lf 12482797626) (lf 1745029) (lf 1745029)) (lf 16711622809) (lf 121510733455517) (lf 8523849849)) (node (node (lf 1318945) (lf 117661971955796) (lf 1318945) (lf 1318945)) (lf 104466222547104) (lf 129757943210180) (lf 3350935)) (node (lf 57727112241161) (lf 1925315) (lf 130857723322538) (lf 3219847))) (node (node (node (lf 918828891648401540) (lf 16912711804) (lf 918828891648401540) (lf 918828891648401540)) (lf 11879686313) (lf 53332287332377) (lf 811091)) (node (node (lf 7896026205551422750854) (lf 1597519) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12685107373) (lf 9298154428528259072156) (lf 3350935)) (node (node (lf 2617548835) (lf 126458870415456) (lf 2617548835) (lf 2617548835)) (lf 46734412128261) (lf 66527500755045) (lf 3227987)) (node (lf 8560118009301034123428) (lf 15906480269) (lf 139104396091627) (lf 11543830572)))) (node (node (node (node (lf 873787397950718084) (lf 15436144742) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053944579064430763) (lf 132506252353681) (lf 9298240007367613317292)) (node (node (lf 3288604689) (lf 102266124582956) (lf 3288604689) (lf 3288604689)) (lf 30239992635415) (lf 136904298930377) (lf 2039929)) (node (node (lf 120409073868947) (lf 13893173320) (lf 120409073868947) (lf 120409073868947)) (lf 34638576148527) (lf 123710025212113) (lf 3326235)) (node (lf 15369314469) (lf 8486466157489704943750) (lf 132506789404901) (lf 3424613))) (node (node (node (lf 581639) (lf 109961363914776) (lf 581639) (lf 581639)) (lf 8707709976289488437388) (lf 121510599237829) (lf 140203773452463)) (node (node (lf 1253523) (lf 109963377180726) (lf 1253523) (lf 1253523)) (lf 12416639129) (lf 122060556427418) (lf 139104060407996)) (node (node (lf 6375596059) (lf 15301640271) (lf 6375596059) (lf 6375596059)) (lf 140200551866527) (lf 6778806307) (lf 3408183)) (node (lf 100616656707747) (lf 8560262142083443753096) (lf 136904835670185) (lf 3391859))) (node (node (node (lf 110512261243017) (lf 1278019) (lf 110512261243017) (lf 110512261243017)) (lf 1450033) (lf 53332287348821) (lf 1085498367919587536)) (node (node (lf 47830433718291) (lf 13893058618) (lf 47830433718291) (lf 47830433718291)) (lf 94905178124558541550665754) (lf 123709890928797) (lf 8523817057)) (node (node (lf 10805829785) (lf 131955623329876) (lf 10805829785) (lf 10805829785)) (lf 565315) (lf 1062977070777794724) (lf 3342663)) (node (lf 89464347790445215167578120) (lf 7315497029) (lf 59930565189677) (lf 3441021))) (node (node (node (lf 647215) (lf 102265856147496) (lf 647215) (lf 647215)) (lf 132503030833297) (lf 66526963769417) (lf 8389599349)) (node (node (lf 10330573028833030774806) (lf 14362894422) (lf 10330573028833030774806) (lf 10330573028833030774806)) (lf 12685107357) (lf 69825498701911) (lf 3547567)) (node (node (lf 11476983971) (lf 139653010145376) (lf 11476983971) (lf 11476983971)) (lf 125908377215173) (lf 62129454243913) (lf 3473749)) (node (lf 8560118009301034107016) (lf 909391) (lf 139104127639725) (lf 12483354682)))) (node (node (node (node (lf 11074084997) (lf 16644104312) (lf 11074084997) (lf 11074084997)) (lf 59926672416811) (lf 6107603027) (lf 62129856897071)) (node (node (lf 10805715081) (lf 13892943916) (lf 10805715081) (lf 10805715081)) (lf 11437233557518980268054) (lf 9150593986187843240136) (lf 136904768684216)) (node (node (lf 10537361549) (lf 125357748158536) (lf 10537361549) (lf 10537361549)) (lf 69823216672799) (lf 123710025113761) (lf 3178789)) (node (lf 15369281669) (lf 99135754527523827993837576) (lf 132506789404841) (lf 3359079))) (node (node (node (lf 1630343) (lf 117657945423896) (lf 1630343) (lf 1630343)) (lf 7449468967) (lf 120960776315076) (lf 1974385)) (node (node (lf 10537345157) (lf 117659958689846) (lf 10537345157) (lf 10537345157)) (lf 1515689) (lf 53332555767885) (lf 8523735103)) (node (node (lf 12819112095) (lf 16107044943) (lf 12819112095) (lf 12819112095)) (lf 12819341473) (lf 59930162520133) (lf 3522871)) (node (lf 6715398561535624495238) (lf 12175328519692063703106) (lf 1925227) (lf 3375481))) (node (node (node (lf 7379454317793297612932) (lf 1695900) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 62125695672361) (lf 53332287348809) (lf 1085497268139327664)) (node (node (lf 47832446984211) (lf 125356808634426) (lf 47832446984211) (lf 47832446984211)) (lf 104466222637226) (lf 139103053717709) (lf 8389533793)) (node (node (lf 10805813393) (lf 123159664394326) (lf 10805813393) (lf 10805813393)) (lf 1614019) (lf 13208364209916567371814) (lf 3490121)) (node (lf 128104447402149) (lf 14832771277) (lf 68727060930637) (lf 3473791))) (node (node (node (lf 1433745) (lf 11274936360) (lf 1433745) (lf 1433745)) (lf 16174686353) (lf 123709622509781) (lf 8389566549)) (node (node (lf 88520954929289) (lf 15302418532) (lf 88520954929289) (lf 88520954929289)) (lf 139100906021021) (lf 123710025195735) (lf 3211535)) (node (node (lf 55528088969251) (lf 138553766936676) (lf 55528088969251) (lf 55528088969251)) (lf 125908377182341) (lf 57731273269289) (lf 3408215)) (node (lf 10994736881380318601250) (lf 1958095) (lf 139104396091597) (lf 13422878792))))))
set_option maxRecDepth 524288 in
private def p2446751 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x104442c885f137a15ac3f385890ade213c4348a4b04f6197432f86310bfe0f4c01289dd0a59009642f87e70a0614740468055015601c401380250762159c0f84a8b93ae2a2c433856f0d1621a2545c9d70d6217e454649db93ae2a3454589d713a2219420889db0ad6217c42c87e704f629f442781590afa14bc29888690a1221c4367886f137a17bc314865693b715ac42f88590fce197432f85c913b621a41cb856f10ce17ec2fc83d310de13fc367852f10e22a3e0ac816914892a2e4eb89d110ca15ac42f88590fce2a1c54588690aea15f42b7886b109e219c20883ad076a0dd402a83d313fe09ec32f85f910de1b3c43886330a0202340ac852e95172a1c4eb89d110ca15ac5458411075a0ed401089db0cba2a3c3458870951f028442f88590fce1b3c43789bd04f62a0402c49db90be21643f386310c5e21c4367886f137a14a4298814113b52a2e545886a950f275c4e88865150e1044546c86b0aea21a4545c68b15092a1e4eb856b150e21a42ba857d0ade21ac42788670bda09ec32f4a8793ae15ac543868b10e21b54367886b10de2a262f78656950f18a431a886b150b1b544384a8381922182540c1670a6109ae135808c94f317b42a749d18dc221ac4e886dd10dd27464eb89d10dae21c24e8c9d10c5e21a42b789b310cd27462b5868b10d215f42b7884f13a2219a4ebc85f10b21a6c4eb88710dae1b54367886510d621bc5408a83105211d42348a7895072a0c42d84111502115442f88590fce059c29884d5137a136443085ef08b6218c2838a7d0cb618b404680530156008c4d2807095072a0442f885908e2119453cc86110c613fc53c4a8188aa2a0443084d50a5614a40b38411105211f442d4a8188aa11d423888291506216a4ebc69b08aa1a34431846108d2119422d88651052216c43089d71502135443786db10d62a0e20881670a5d2a060b3852a94ff0dcc21f49d78d361a34431846110ca116c430846510b611a4414845513ae21ac36d886f09aa29ee18286b493af142442f88590fce10440b3853109a6275c53e862b14f6196a53ec27f04da023253dc85f0fce17c453d808d04da0cc4160835094f7217c42c87e704fe014c32e80ab0b3a01c41cb8027075d29e626a86b10bde17fc1e94763814a092404646e38dc61d8c1df4a778cf214cc2a14a75883a112204ac39f012a0e72539c6a505a929c6319826b0cb91f16129824903e91dd63eb87c50ee929be18d829c94db05841a84a6b86ee153a534c3031051299e066882894cb1d941df4a5185ea0b82518c325146104f609e82e105ca04fc52842ff85fe1ad2531c2d10b6e294a2e2c84f018220aa112c225045217140ff4a6189c6297e18586b494bb104424c853094b70d3452cc3310666023252bc1f502e607da52ac26b03e9294e24e869e94a309340464a4f807e28fa526c18f148d292e13886010cbd29261f383e50d61291e187828e948b18cc0464a4389361a7a520c6f30f8d27264e48560947f1a1434383968fb31ecc3ec4a3d86ee154a51dc4550d3528e6299856f0a8d28de0b3849b021128d61af8361076528ce117823107de01b2518c327011928be3cc87b30eed28ae0dc8a2a945b091c09f808c94570cac1534a2984d206e40fa4a2787f20fec1da49a993521e52512c2690119288e3ea8794944306341474a1f86520b8250ec305051d286e30086b294330ed41d983dd0709285e22d8a15883a10ca509c5fd04ea104432f4a1184de064c15f81ec941f09bc13d88aa941b181c3594a0b886626fc3e04a098326229a47ac8f5002d281e403892d01191e5e3e28796940b23443fb80169407059c4b64a0184f607d24ffc27b0cb9274613d85f90cb1273616385ad0d3d26764e889190cfe249c4e689d112321a0448f88ed122e19fc49386b30d6a17cc4ce49fd938e1c8a39ac7350fb61c2a4fdc079077e1bfc3e7876493f30c0c42d49f5817a27d239fc6f70e7d1f0e3e287c293ef1e7c3df40eb828602cc07549f58322067c00b47398f8a1ce24f9c0bb10b527c633189ef835a157a4f6c4db09960f4a4f5c46912351c363ea870c935b0cbc4d647b58f6a19d24efc2c113be0d424f4c2570c96191c0ea817b0aa1279e13d815706a127960a7804101f5278e08782e093c3157c338829e8e0f1d5c377c0790dde1c1a4efc15702c602324eec15913b705a404649ad85960ccc13d808d00a226b23bcc5fd033a154237ac6f50ef1276611b823302ea08624ebc4c709a60f4a3e9c7d50fa52756060885a93a7105c29649d1819a216a4e7c9c70f7d2736188885a939714cc0c281ad0a86157c4e4c7930f3f1f6c3cf49c78fb61cd24e2c00700220682374c00300f21b943e786fe8dcf000c37486e693871ecc3cc49c1899a137c1e9499d933a216a4dfc7d50ee526f626484d907a526ee25c84309373000c1df86e70f7a1d9a4dbc45b083a1a6c3e089b58de21dcc21849b38bf226c618286b2935f0f4427749ad83ea07dc0b981c29357105c13e865c8ddb000c37786ec93531f543e049a78e6a0a724d2c30f0d65268e17d82db0465268646988df11b20da4216499f82ea08541e7c3cf002d10d606e8463089510be21786650869267626884e507a5187e0d8861f0abd266e224867305392666230847b107d265e1bb843e8b0316044bc857512f516062c0856f1305) (q (ReplayFast.packedGroup 6 0x1d7e3c8875e8ed71ecc3d1475d8f661d720b8c7db02e119d63dc86748e3b1eec33a471b8f6e19d2213c76f084d0efe3b583be82e31c6c0b847058e3a05c203cc70500f11c06380807896230ff45894ae5960a2c4256cc03315b12a3603e8a8c955b1a04556462587ee189251ac68115c904f6044813c943328d450c49cb8ae6272a5b1c45d16c5160e3408582949f0d8452749e78596279a57ec5b515f929760b38a5c91a3235c4684a778ade29da54fc67b153d285e33d8a1694df0a0c5374a29857228a251bc2cf146d284e2d38a12947319e451c41b3806a06ca213c35b084d189e1fb862689fb0fd427e438f806e0e3a1c6c03707190e2e01b838a81c700cc071476387fe1d8a4dec3fd137928fe1b08a3e87030d7c1c0405d8072017202cc03900b1016e01c805a88330fe420c441b87f2106a076c03b01d903be01d80ee838300f40e0463987fe18e20dfc03d037d070e01e81c28a1b0ff4286438386be0e0a31dc3ff0c7514461fe85108a170ff4285450f87fa143a1cbc361072d0e4e1b083928c7b0ffc31e439586c20e5202fc03900bd2bfe1278afe95e700e45794101807204024edc12113b503ae01d80ea96d718745b4c5330abd2d9e470857b11a52d96282852a96c7107406e84488e071c0c03c4b6181ba0a7a372c3b1122d000e372800296bf0da41cf4b5d835a07625adc5890b1e25ea516c7c7138615223a3c7510e8d1d063ed8740814b02945164b598b261a6a5abc5050822120c2944b558a1214b43dac64d0d991eb63ed87b484cf09dc133808c8ecb081c16f4625877e18943b287cf0f590fb658383ed004601c25a9c45b08ea20fa5a8c3eb07da08ca5a7c6db0d9e263a5a6c6330cb52c0646b8b008417082c16f43df87be0fac32d4b4b8bfa155a5a4cb130d9a296413f84170cb527b62c3869a93c70bc44f189ec968f04641704b4586521b3227dc4fb09f227ea5a1c5d10cb5278e19482f113c629f25a0c62f0cb11bf603c86fd0f9a1c6259fc07f00fa0ce259ec3fd07f214ba59dc68d11b51ebe0d6861d0ac51d36190874d00f11c0e3d78702967311b423a8840966f12cc1704b3591ba23a427b88da963f180c32d4b1196222c7a1c2c35f07092cce18a834e93db0ca41a748d191a227b442a4b318b3a18bc32e4b0d84fe2c32597c14f069d2cb631585f10cb52cae28c816913ba296431986cc965329640468265069d2c9e0fe82d4964b10742184b23883a1dd2590c5a90aad2c7e32e865f07d617241e94b1d82b6059c2754ad585e22b5258dc3e507be0eb258cc32d0656023258bc36307592c561ff83fd1176220449e86cd062a2a42589c5170a1229f432d4b0f961e164c2bd888a96230d7c1b083ac961f21f42be8920961b29f4585ca590a121b32512c27914492c263be87be960f014405549af878e26ba582c3ff07f21972581c41d089517862f285e112f513c62d3854e89d713c41e284ea96031fdc0464aff8b9a085257ec27d00aa07d227ac42309ea111a57dc0d501f12be63be875895ef17fc3584a2b857228aa080c09f003a040402c4af584de0d2a579c09f003a040402d4af18b661a7a3b6c76d077d2bbe2998573150e2acc2a14aed85861a7a575c4cd096d2ba620383a095cf19f433686710d5a1e642a14ae5883a11641b48433145e1502571c67f15c313042184adf8b622b7624b869e95b719ac2184ad981b203543744ab186d22ac23bac67f0d5a1dd42184ad781ba0a7256ac32705bb043c16e4ad38b5a154a568c3890ac12b3e139826501191f6630c865a8f331f643cc471386020a3a37bc6f70e251bfe37f8078959b0e24565c5330ab92b26064895c958f2574066887094830a041a749a7828e046a37cc6f901ba269a393ca410e4d1bce3798726958b273c34d42438486085a561c3e107be1ae2560c197157f0afc14747738b2e1542378c6810ee61bc455ec7c10d352aee2a38a2f08651d9e3b383be95730c3c35c479589721ae23b9c6810ee61e545564ab7909a2ad606088708e1f1c9c3d9870e8e1b1c343b94ab394461c92558c5330a81145628a80f68b070da42c18548955f14cc2ee8542955b151c555c66f08652aa62358aa786d210ba552c363085d2a8e2398aa1809603f254fc471153b15ec34d40ff81fe07b254dc5b50cbd1da60c181dc8dd70efc3758768953301ac11b4a9783520c5c14d47118f221c4254ac37b0aa52a4e35686690a852a460d6829a951b01fc139833906a12a2e0198035053d2a1e2b981ad03a9292e0d6857f03b11df63ed877c93eb0c8c17049db816212cc08c49d782c609e4165835093a30b044e0c2ed051d1d3638187af0e9926f60a080a50119009642c87e7004a19e433d886710c227d4012867710de29ec012867b10c210f4012867910ce1554012867b10c219e4433867710de217c42c85f3138229ea2c6c3770b32154a012c85910be275c2b589d110ca009442d858d10d615ec434858710ce1a2c4388593109e1b3c13d886f0bf2196431489bd0d61159e367886e804b274443289d70ad6217c42c87e713b6120c012886f0db61b3c435887108221a2c43483970afa15bc427886704f629c4509865f0bf6159c046816900aa02ac1d8837b00e1159e0ac8333057e0d42012ca8713ae274443289db10be21644de8a8b10e21b54435802510ce07c62fc86b0804b) (ReplayFast.packedGroup 6 0x1a042998473071228d450a87710eee1e7c3ae855d0c820e7262bc02901a131563b5873a98a710fc628c02b070530862eb8c2081b7108c21289b881af036c06b86e8989f061412f85dd15dd2dee142828700052c7e0c28a8715de1c8c3338b7a881f037423482a10e7a271c3b787bf0892199434d427784ee103c58f4c4d8586307a57cc52b0a6213cc200844715f20e82625c275060e0d3a624c2c3188f09d41808352988b17945d74c4388661c3407c4c4186d2162c61fc5410cde10b261ec411092e14c261dc5ab15b9307e1808c1e98731dbc39e4c37914a0c1c4324c2590d2032c6124c3590a6032c3e74c3381961e8a50ac45d142930c63ae8776964b11745924c2f883a2b8a555caab0a8130b62378ae298570c6418b8700985317ec2f68b74984f02ec3db4c2590d202ec3de4c2386062152610c535175d307e1a6835304e6296260ec30310c1306e02180f89707032c5c14c19847e08f40ea4131826203e25f8c8ff066229645f889d2982f14d42a04c1592ca1a444c14a9785062a5a5f5c28301b22faa609c66f0ac130463b385370dcd2ab63f2885713f51c4e0ce87128f57288c4df8371030e2ab2399c2831521098e39982628bd717ac1df87aa981f025c07e4c0d883e10b2605c47d12313026181830110a1301e4328c058176032c4014c03808e03e2600c19f033a0644545c7a9017621423f8ca8b0fe12ffe20f843097a314dc5e84bc5976a2f144fd4bfd926e23f440889fa97830acc1a98bc106992fee5fc86e70ed3010c3b44b55869e2d5453e4bf982fa06940ea4bf785362dbc14e4bf586060d325f9c5050a590f6e2d3838080c70f6c0314bf18a121404046806516fd2fbe06587f897db0c0c4374beb86320a725f4c949002a002c00987f890f724b443d4b8f97c22e3a5f3c25d03b92f96206852c97c718043058bde97c317e43028bdf928200540058013002d2e3e4bd89390bfe00540058b8e8c0f18043034bdd882214b25edc8ab0bf2229a5ecc86b0bf2219a5ebc257069d2f56280852c97a70c7c18e86fe97a305fc2a14bcf85660a3a5e6c0bb01962812262c6eb0989006e0ea801b03b52f2e05d80cb0fb52f2629d8560978f0c3c18888508c0f181c4bd43d787ae10ba3c3c7830dd710c41ea8432898b1bac3c384c4970300a45c04bc586b60d5c21946fd8c0e1ada0a9c6fd02a52f0e4408bc28fbf1f7c3b5855c9787002c00a80130f652f061968a7c977f0c0445744bb883e12ec21844f186ea13c25decb8b10d921ee005887a97770c444304aaf912a230c55788c497731a2444a4b7380162dca5dbc6830d1223325dac033006203e25d9ca230eb52ec63bb89c30a8d2ebe0c28542975b172431c4bab9176005400580130f9d2ea63be870a974f0c4442a49f3937e10ba3a8c0110012034238cc9f30f4512fe25d84bf0ed9129e1888828826b037420e845d05561cdc39e89bf0e221dbc21880f901ee2d8c2538047026a054c27e87510e312e96380875507192e8e0d68573174314cc2b04b9f8b160da45564b7580162dd25cec3090d692e6e1848b998c021ae25b8c00b16e12e5e023815101f92e56025859103b905c60fd853b02e12e4e02181d89723227c45585ff16fb002c5be4b8f80261ee25c6c42108612e2e06580bb0fa92e262ee8582970f012c07c4b85831e0a3a5c1c0bb0fcd2e0605d801696bf162c5af4b7f825a02ec08d4b7d802600543d44b7b938e2a425bcca9113fa07525bbc31b05060aac5378b6f05352dd600a801314092dce00a80130f7521ee00a887a96df06a45b74b71802a004c3ea4b6f834a2b625b6c681162717744e5473581f21cd45374a6594f6239a527c73d147f1dbc22549eb834a05f40ec470787e61c1c1c749b78d0a1a1c4b149ad8aa61544489c3e70701243e03e8280921706140ee4907882e197a31ac6350b9d240e153869305be081c0e048ff84ea0d3a47dc20b002523de48b8477126923d63ed84690f9923c6426847d125123be47789eb106d23be232847d107d23b622986910729014e0298415015522d644d82e085bb0bbc132827314620b74046489b822e0f3243dc0130fcd216619889ac906b19ec4db413d810604f2403c3fb149d005e40d80169007203c41a47f990461fe23edc7e30fb51f5640f87d48f9f1fcc3e747e7900e23d23e6c80b0f991ef640b87bc8f771f9c3dd47b990261ee23dbc8270f6d1ece3f587b28f531fbc3d447a38ffe1e8a1e9c80307a51e3e400878e8e9f00bc3a74361807e0d821aac7fb06a91ff61fd8a3e872f0fec1cb439387f60e4a1cac3fb07291e464018790871f0fcc1c7438d87e60e321c5c3f307150e3e1ac838e871b0d641c6438b86b20e2a1e9c7fd07a5005600a83d28017002c1e9401380260f4a00bc907002d20d647d80168ff3243c00b47db906a005a3eac90b002d1f3e45a80168f9b23dc00b47bd9206005a3ddc859002d1ee647f80168f6f244c00b47b390f6005a3d4c89b002d1e8e47680168f2323c400b478f91de005a3a7c7f9002d0f361e6801686c30d8400b435586aa005a1e1c3c3002d0d7e1af80168e2f1d3c38b43bf8f1e0efa03cc78f00f1109e3de84268f131ef43d447558f7a1d523c1c7cf14c9000e3e780028ea31f343c4472b8ea21caa398c7510e611c6e3ea871a8e0b1f5438247438faa1d0a3b7c7910f05))) (q (q (ReplayFast.packedGroup 6 0x169c46f84111662238429985b510ee15ac6388b0d09e61424280850511b6116c06b865b0356225c6228a230f821a6c15482b106a2059c41841ab91ae2cb457c40d7812a239422d85330fee235c325856b18e21fd446788d50c3218cc4ee808d06a2023c15482c10d3620c43df87c10efa1e7c5118a750abe2f4453b81ab030e035a586c8d70fee1b34585c62b0c6627744688bdc8c9709fc53e864b161529b604a88e50dba237453688310582059c63c4a6d94da0aa404a88e508e215ac36788e90db6238c63882b3057e22cc43b869b0f7e1f043be89bf14462c3446f859711c231f459d4b0d812a239423886cf11d21b6c47186dd11ba31c446b87f706d231042a484b9030a215444b8c0902c22fc2536c09511ca1b7446e86db11c61b3c47488d70fee32dc3178b0d012a239436788e90dba237465d8a6d10a932ee46b87f70662277463c4cb7812a239436e88dd0db6238c36788e9196e21dc158804b08e215ac63888d70fee238454f87bf0f961f044e3877d0e561f4c34788b318fa06b446d81db0a0a095c54783150662296454889dd0cda32e64e984b90d592a3e1a88a8f0d9932de2b5809511ca31c42d4859f11be23845588a230f822a7c65ac2af19671a3c4594bcd8bca225a04acc23012a21dc1668855051e06345e64cb1803e016a657c16106a532860a78352990b179446f4c7998f22152639cc730f0931e6181835298cf0b3434f4b35866227724dac1a9034a1ba2244c363087d025664289b50d1222cc04a88e718f2328422a84970926122446e88d911b6107426080dd18ce1dc43be8b350891328663c868311d22bb465080950da2239a63cc689116606b44da82ab11a615fc6558c78985b26fc6164cab81ba119c1c48cab089619cc337829f195b31542b04cab8f0a1e0439f876b053e19c42b04c8185563202227c0dd15ae19cc2274ca996f61bfa61ec49708220eb41da802100b2027c0508c3d0a5e12c45724ca78ce6112a652c5d502fe26e263ec0dd07122c0a639c6f701f12be63018b74936b2be44da88d3012a239c63985b10da2238a639c831059e26d452988d2936b20c44da8c7310ed2ece2a08bb3073931ce34182d111d231f46394c9d834605ec0f74c73812a239c3688c730d3d31f604a88e70936327446e4c6798e210c24dac831059220c463c89b519092be634188e8936b31f465283890afe1a2445981ad0882107422c8ca711ba059c4da84b915f214ac42a8041146e02d40a580ee936b1a7c22c841d07120e646388c6711be1694471868311d218742b189b50f41329622a849b11ba125446c841d012a239c6528ae2994f025447386831939329620e838908821dc43be8447166b1a0c59a4c678a7a14cc633856119471dac3bb4c9782be055458c8c96994316c44714c9f804200b40f94c3198620e8a5b5c56d16d52b3630e8acc993b1b4c4744c9b86c6150264ccc6d0899325e567834a992b0f941c24a478326291a635cc6b0a9d324e1b1854e992310742234c8f873a15743cf8758991b034c2294c8b8cde1572644c79f0ab9321e2d2854f07ba092632f8657049218f20e9c1d301f932063398bf698d700b41c04b9d8ae214cc5ce4c639062030c42a4aa9899a1ad223cc479154110d606e82ab18d607740a787230e4a0d344e38a23062a150c3388ad6812b10d4471809511ba1a0c36c88e894cb26fc59245b98d0a16e221ac3050d0e236c04a88dd155220c42318a650ad616cc2d285b10b3621dc46f88d311c2012c1c48c6311b210741b48689073e22cc3ac877d0869318e35985ef18c52e763bf878114461d743b58547073e071c2b04aa9859e025434188e914ca23745ce8877060a0a3c53d86b3018a030406480b702f6152c25c83eb0ba2236450288df155213a40c788d307a216c43084b9d8b662e7263ac15f174f09e41a94b9d8db2238a589c41d086226842234a658d1222cc04a8c71060a2bb434184550d6a1a1434384b911c2236c59a843911b2107421887710efa2d8c22388310712127446949a1937e1dfa04ac2c3174e237c4d0869f092e1a1446980950ae223824d0c56b1342225c5d388df058631c434488b30d061a1447488e1012a16dc56f887711c6187458949a191ae2e7418484d9099231d435940958d0a238434188e9174e237c53288d90d0e236c20e8c710fea233c46a88d308b232041b485d10d661ac418484b9112e26842f3809496c306b45b04a658d5613545324c858d0a2382640c5711901320e517842c990314cc51a4c758bee2dd25cac79d0e562e5227dc1410a2102563bb89c30eba1dc43cf877d0a660e242a084470aba02542e0862309f531ce2d988e298cf10742148c7111a611644d04ba7974e319a638cc71179a2152638cc7318ea31c446c868111be06445d38c7f85860a3a631cc630d6931f606488d8975311245d480f698f715e40d6861d053e31542af4c798d0e236a639c8e50cf631ca63bc3051581318e46b84cd18c531d6473867f18e72364638c0cd10a931be2fc86b298db1dbc3d24c678d6a1acc2648c6698d7077438780fa98d30b1c5784c6791ae17cc3028b7498cb1a2c4704c6389be2dd2630c8b30d46232a62fc41d0842158462ec0030ea60e2a554c68106d2162c5548a2f0a9131661258c5898b72b5c61ccc3916c531660bb821484d709f4135464186d2) (ReplayFast.packedGroup 6 0x2dd602a81f68e2b1c0c38a89fb021a1a9c16b4143828603b25b9c05d02112d9e00e8108969b00841c24b3b92ee25d4368897083e707bc05081f290bf217c5b94b358daa25da586c47f09aa314a547c9450be618145b84a5d928a17fc2f78b70948b0224045833893bf064414748d595222b5c42248d18d1a1f323fbc32f0695192e338864b0d351c8629a8c108cdb0754393869a8c9726a42a1451b857a039c084444f8b2e153a14cc5970ef108fe27285ff0d6d071e11b822f0be208620d9c15f036505be13d816e83670554046416f857e07ba06bc09511ca235c3fb86dd0db61b3c46e88e311d2035c2e881b302de0aa40e3827b10ee0ab4659416f812a239436e88dd0db6238c36788e901ae06cc46b87f7053221dc0b78a7d02b21424366844f0c5623420b7c8770366174446b87f702de13cc284850511b608fc4838a450cb108fe3fb88d70ba208fc1a7856b0a36234c2d388df0bca0c0444b451b812a239463884650d361efc3be879f0d161a3c47088b3071206b4244cc13088d05be3fb88d7047e21dc04a86cd0c5618cc227852d0a5e05bc58689de889f025447286cd0c5e23842be861918e21044469868d11b61a3c1c4846511661a6c0d68af88533025447286cf11d21b6c47187f711ae1b7446e80d70ba206cc13d82bf038d08fe4ee86330cb6147c36641c786a22a3c4ee851f169906ce2e8809511ca31c446b87f7062a0cbc199833114b222cc53e89dd082e241c32d856b0c3218bc36588e10a5e11540d9869b0f7e271c3cf81ab10ee16a415f88df183e2f320d9c09511ca235c3fb82a9055a307c43b88970b5232120d5ca91035a19c42af416f91ae134c2638b7481af025447286cf11d2319406b88d9012a239436788e90db6238c36e88dd11ae1fdc0b782a9035606cc31989dd06a209ec53e864d10ee142429782b1092220c20d9c1ab0d9a06ac154809511ca235c3fb850914fa0d440b38cb5106106ae04a88e5065e22cc1578c6282df025447286dd11ba1b6c47186cf11d2035c46c85590d1a236c0d588d3071211945b38c710d361efc3e087c9138e1df43e9875f038e235433684f3088e19ac35684b902de100428d8489073905be34688db012a23942328c710d361efc3cf83890efa111c337855d0ac208fc212844d0f82288c4e387f5119e192c46f854114ee0db40b780030e4206cc14c844f18c519b606b88d9012a239436788e90db6238c36e88dd18e2235c3fb86cd062a0cbc1988a591166277420b89d30a5e12e424886ad106219b456b48d581ae23640d581c710ee1f243af87bf0f3e1df43fb88d7012a239436e88dd0db6238c36788e90ab21a3446d88d3071211945b38c710c3218cc2ae88d513ba19bc29984b9088e237c27985a90a5a10043228c930739071e3df879f012a239436788e90ab21a3446d88d307122d9c0e386190ac606b465941c78f921d7c3fb88d7012a239436e88dd0db6238c36788e90ab21a3446d88d3071211945b381c711be192c2008417073a29641b186cd0a2e146c21f464b91ae1fdc52e8a6d0cae192c32d4a6d91ae30a252ec501098e1b3459a852c838f07143e4875f0f82288c3df879f0ab202544728b6711a61b6c4718c710a7a14cc53b85bb188a15840e38897074209d4200865c83571fdc46b809511ca1b7446e86db11c61b3c47480d711b21a3446d8c71091a10445368a5d0a5214c441885090a0227742348a7d0c66197432d856b0b6a169c0d5887711be225c0c282b1162329dc573c9a90d3529b604a88e50db6238c36e88dd0822035c46c848d0fee235c36788e90d1a236c63884b909a6131c5958b750a5e18ac2848b1114fa17b40d58ae511be225c2b585b50a6621dc0c28c4515ce1e4c51189c70f3e1f04364868f06a222cc15481ad0d360a7c221856081af025447286cf11d21b6c47186dd11ba235c3fb80d704fe29f452c81590a121b34315864d11a123563df87c10f3e1f4c2ae86690d59035e06b809511ca1b3c47486db11c61b7446e8c7111ae1fdc53685090a02141446d845b16761044598865d0cbe23841cb862b0c661b2c0d58b7513ba02341a8889707ce17ec15483b111be01542b7853310ee235434d4b3b8a0a236c20e809511ca116c280850909e6235c3fb88d316761a2c32e88e10c661b2c1c489dd06a2111c154877d17671efc54f4b3b91a60254472845b18e2235c3fb8401082e10340468b750c6619642f6868b11be23845b383690a660e245d94a6d81ae025447286cf11d21b6c47186dd11ba235c3fb8a6d11a611c459d841714b22a3c366868d05521864317868f11b623845b388b307122a7c3df877d0f3e31f42b18831035a0b2c43b4b3b812a239436788e90db6238c36e88dd11ae1fdc32e862b0c662774468c8d10a592c2e1c48a9f15f327dc2b149df93be1a342514a6d81ae025447286cf11d21b6c47186dd11ba235c3fb84111616197206bc09511ca1b3c47486db11c61b7446e8c7111ae1fdc2b5864b14da234c2da84111662169c43b88e111be14cc06b8315065e0cc445989dd055a06b457c852f1676115424c869b10621efc06e89c705412be604a88e50d9e23a419788b3055a1b6c47186dd11ba31c428085050d96236c32d845b03561a6c44b88d58f82288c62240d7812a239436d88e30fee235c36e88dd0d9e23a43258a6d11a6)) (q (ReplayFast.packedGroup 6 0x1b744604d0d9a1a2eaa3bac8cb117a1fcc45d82c306a60d3453e8327066622cc63088cd05d21dd468ac6d31181344e67888cb0996230436e88c91a231b4c3fe4d0d919622f425c83d105ca139c4598c6105d21dd446484751a1a343e36788cc9a1b18ac2e7868d0ba22c8c45f477585861a1c56f89df117e22dc461841d08ce1dd2684c5ed0aa132de6848cb69a1702ec0c787ce9a130fac2f88bab0996230430088cb024e312436e88c8996f032c13a812b046608dc0ba8cb699f3172c16f4cf38012001c61a4cf194f61acc11f84d10bde2eaa663c5ef0d6532c606688bc99531b3c4644c99809603ea64bc5fb0bda2fa2643c6790a662b9c5d74c818c121552485c58b121531f639f879c98bf180c2f88be895e3126c1688af086b70d6c62f46178bf6321a207c2af081d045e00681168c1f0fec1ff85688aef183c1e38616880b15dc2024c5f8cde317a5fdc2ab17f52fde1558bf6985f115c6174031806232a21b3c35706cd31de2338c9895571a045554c45860e325a4dac035136930f61ad8c808c97199c3254bf588ce32c2514c2b91451036e1ad80da8c8315dc3204aad90ba2ab200fc2b9003d2b362b68acc97e3116463e4be38b6230f2144c67d188905c6144817097c30aac6794bdb8ae231da5e5cbf1144d13c62fd84f0976f116c53a4707806e1c1a5c8cb71172104f603e813c889f17e42274b83819a2e0a5bec0c117952dc62fb8be2964b17cc5f046078c0e2f6a55bc89f16f923964a28b70872f00fc1cb4395807e0e52009c09511c9002e4a6800b002507060bb81c08ffb1a0c3fe889310e20c0c67847fd8d0633e44ae8ab7176e1a144c482ab05861ff4632828f005221c405d87b70322063c4c088b10d02313a3fec68319f225745db8ab70d0e25ac1558685131206b44c78cf3125216c468488270ffa07140788c3d12ee0b0c22e841d17ea2b8c5928cc713292fd606e87710ef6271c37b82a101ee0c54438814f17e93426340867f130226cc4ca4ca9808e010c6544d0795ae341639f871c9a0702bc0844ab186d21acc35a85d10972320c5584d018a661a0420e838908b20da42b08ca3994610ca55dc459083a1a04299857106d22aea67fc72b03a909160fb824503852ade3418ab699fb1eb43c9461b8ee210ca202c3890f261e6c3be8ce90ebe112c30d839d080a036a67dc0a300b133e6066868310e133de2fb86b28f331e643564cf3835a33ca374c0450dd133d6077810899e715fc6554013929a005400987b699e30b1c677c0bb1442032c3db4ced8a6615c42a14ceb862617dc35c4cbf864a0b940ba8214916b13dc62d4117822e004400383d1116a32fc1724ce98aee0e24645c77d0f3e322c2254ce784f22dd2672c3690865326e2e88c9a99c71a540594a2999be31d458c41ef8be61aca00fca29037209a4671801f03dd0e4e01f839299c701fc02d8a28986330c42164ce18616139435c4af586122bd2026c279009a07da66fc34b069a09a40d949138b5a27340cb8cdd0aa6154421d891299bb00ac2a94ba18ae22e8266dc7d30d5933661b1855295a315c42998ad0880f101c1d14293852615821b3c36706da26e2658c5330ae20da43408c7d195a151a649c3690d02151a629c5b30d06013c154827b0d3e1a1434489ab18a6196432e83e1083201fc6494c5398a6197c66c807f04a632c266cc63d078e1064649c0a31925314e2e486450c7a314c03f8cb18f8a32c40f74cd78cb219741f080a7083126ae13d8cd703de07d400f805b00fe26ac20b863d0b92197a66bc27b18a6149c20b835104a2070c004805b14ad332643380cb1991334606787ba8e0b05a41a941fb850614cc0d781fb0302158438287a08ceb112c3b78674999f0d4c1a58331036533361e38cce995b1dbc3cd42a3995a0a8a64cc38901ba32642ae4c85817a033c3ed4c778d022ac2609cc6d0895050e609844a816702cc0a1404f8b6e0aa40278c85009e18fc15486870b6e1a7c3428493092e1a0c63b86d912be25444b78ccd167531de31f82a912ee1b7c4ca8a7b060a291c63b86b3051e00a41f5818d19a21eda669c5b719a533565c1886099a7125c6334ccd94f60c1463b84b9051e1acc4b685d10d0233345178b2499a3184405d8ccf87a213a2666c17b032e32cc4b64ccb831a301a664c7b90176219a614c2f905c12f3642980bb051e063461a4afd979620a2027c2a915fa30a45e6804e998f0c1425c86b4809f16dc34f849709261a24343804f12ca26344b888c712ae13dc53d8c7716c612e44bd877f0d022992614c04f108d2f361548afd179a013e2db86830d3e125c3428689009d2f362db82a90d3e125c369897095fb16dc341869f092e1a14344898f009f09ec027818d185207d457e83a70cba197c2e4863d010e09545e64c2998a6070c20a808704a22f361a8834b060605aa027c27b0b6e1a7c24b84930d0a1a240b78bcd03ee013c6144cc587ce0e12661c43f017a0d7a660c30310c932fe12682148eeb17943ba4cbd807200f40fa4cbb86460d2a65bc0bb0f9d32d633e85db196714cc2b68542992707d452b81c2990b1a7c24b88410d061b644264c7981762182632c30310e1318e181886a98a7197c32e82531883172431e4c29851e0c0c06880110386021c128816b06a13046141831b05452fc61e083f907f62d341d64bcd8b6e) (ReplayFast.packedGroup 6 0x2c5436e89c7126a1efc51d8b3c8113059c59e401d820625041e483cb003a24e45c78c970d1222ec341894d0b4a1a1449e81c507f61a1c49886d3126a2d24521883b17c2245a00ec10302ee25041e583c10a7a077c30a801d0ca21a2404447f794462f6a044c089060a0b0c1a540898d06022452283050d6a1b964ed82e4803b14f41e583c10c2a07142e883fb01020fe434488bb0d0a24f42b981ad05861a7c343893114f60c141478439005200744968cc50fee1b920efc94107922dc462f89f503bd1fde299838913922f6a0efc7fd07920f2c1e0827505861b4c49a8caf10bd040e440810303be1fdc4fac3c907960f04186885e8fef25140c982c7051d077e4a088810206077c0c98d1a83bf250408183c916e2317c440817703bd085e1fe83ff0d9e25340f0c32f0d99077e13881e1042e077a2cfc6951261085e367894d06021fda0efc27107fe0fe432e81df0b3e07840458081038600241808c47045e04945194103820622020f3c3c9079619dc33c8b8f1291040e10b894107960fe41e083ff03c209ec081865d0c2a077c50e41e183ce078458242179282085c1e583c102061852116c5a9032e05ba10bc94107920f2c10b8b8e84570c4442f4217845624f42e883f907fe27fc2b585b50b66251418289170a661ad425c867919e60afc147817b032a150c3c8879b016e02f437a883b125a11f455341778ba225041e4808b079605dc5b88b91171e085c10a8c59002205d4116888105e633ca116c185045a24f4307859d0b3615ac34986910d16245c4a288bb1262253433c86d7055a119449a869b0f820bcc51186b50a9213541b4892c845b0be42b98533030a0fec1e4808907f20ff41ff8b45129a31fc4a28a770dae1e4c49a89c70f3e342c08c82e113ea0c5445d82ad035a321c150856108aa034c2218453126108ae2cf860e82ef250404583cb078225240bb822b042a08b430a4d2b925a11d441d422d9a622534367894505da0b0c4ef41038b5209ec582401d8206007402c422b929225040bb822b045a31fc6958d3187fa0ffc5a24d2f850e035414f4d2d8d9e25125e5c92d08aa11c45e58916888b1b3c10cc68b129905de4a4808b0796235c10c821702ea05dc1168445127a183c2cd868b1a572514694c6cf129911164a485fd127219f42998d1b110215cc22282a9051d349e158883b1a4b030442f44458d460a3c16182c10566251441d88bb05061b3c4a68881117606b42ac83fd07fe1b3458a868d062a1cdc39d89310e361dac20784450ac1346e0b782bf142216d45798c469a2f1d0c39b4d0f89ca134400a4d0b82c213742964cf3857e2882678c2f118ea28c466f4cb1858e2882654c0c1108d326609c80f698c32f844914c3592c22f8448f4bd59106254c2c48958965319c414d42dd85f6003c1038b2905ba063c1174b2985f62ca43b24bcd846608bc2e8817b0a852e6e4d48a38876f0edc1d785a1072d2dfe06e8c989653003c0328a3095d3182c2fb801495ab2b5457489790af225ea574c5730b0a260a56ac889111a15b44454aaf955e16142c8891e955f25ec2c5892293a71acc1f586b48093012457449a386360a6a04dccb101760a3c61a817501361dd44668ad5023e231c17289db0d6a1b44465477586520b7a31ac32505c5026e08f88c70136058446089a30db2233204dc11f118e02ec147817b179a21d40658d0b112a30d44ef88c311661a042c285dd02ea0d4c1a68247050201f4054809b167e268c46089d3119631842bb82e9165212e43ba86ad0c6a1f5c3cb8aae96532f545bf49d389ba1ad24d1c6830dc2232208fc7f31176047c0b0815f1182268c52c88cd19e21b4c46549a399e2232c08f816113460b0c68b88c89347047c45d87f302aa29f41a54243824a08ba0a2c65d07c2196208fcca91896047c654827504861fcc45d8a3100ca04b44d181150c0617c45d5411f995209d43f988bb165233cc4e98d1b06922cfc0a2808d023e342c126822e965332a462488c904862e6c46587f3117604b401180651a160a3c6878d2693a732a462488c904862e6c46587f311762ca44e9812d00ca343e52c8d0e965332a41218b9b1a51274e6548c491192090c5cd88cb0fe622ec0a289d31652343a4e9c06516fe12d44e98d16995332a413f835319e2232c654827f04860b0c46486cf119a0d3c36e88c10d92274a109c21305c9348e2f6862b0cb534561b48471155532a66548cf1119532a645d87f31a4629644668ca91a29348e68a82430fe622ec1a78a7d1a4600246928d299196349e12187f311760b0c46486cf0dba23045aa88cc9a4b1ae468f85ff175601bc088812c9a4702ec61a4d21898210ba654c2c3195134561a988bb0fe6346c466824314fa0d340a2814d025a008c03783ef07c633842968d151195347e2f786b89a3b18ac3664d1b999e32dc0aa8a7c9a33054402380fa9a2701e43d84211864a084416f4d0d856221d265bc353069a09fc52c44e7859a139a521c2cf14852d2656f82cf17c51dd626584db1755139e13d83528487343465b8895024e12e43f988bb0196033406080bb19e220bc3e788cb0eea232468789e304860f1c1e885cb0b9a2d242734243842e090c126834e87b715542a883e507b5343665b8895024e048425c80cb019a030405d882f0f9e33c44658d130eea232468684db1a2f)))) (q (q (q (ReplayFast.packedGroup 6 0x92a641c53306d2320c2a34d3181822192696c0c110c12a0e0608a829a5703044374d298182218a5cec68112f9092e1b48b9c8383092c0e04d278712216a692c18f1a37066c4014d0f816e342e06287ba99e313dc6484ba587e62e92671c3e5089e17e41c0802d0ee5337e060886c999f02dc06287d4998b1b4c4374cbf831a06543ea4cb789be2f2a628c30914192f2e1e48015179531362fa8554988b05144724c2f82c6055c0464c1f915a180c2f888e4981717ec2f688e4967b2cf44364bcb81121f6a5e0c3c9011200543dc42fd85fa1aca5bfc3150c3213cc366446b96fe115c235891a96ff253c22f891896cb11fc0b084d716c92d5623a8c0a968b0c2c4a44b3d89a213944724b2b8be615521a2c4df15d108ae214822b06892c660dc808c962b134435a4b0d890614ba582c3c9011200543e64ae981120f2400a8802959f164c2c4891e954f0dfc1be8a7d87a6296e044801506bd2966044801507921ef2522c0150f4528ee2c9858f124528d601d803d054d28c64a884dd10c128b635a85f709a221ea514c13901f5289e490846712c52896512887d0ae2222a512c58b0ae6248200ec01d1a1d27d600e8cf085bb007416e49e3803a28924eec01d15d1272600e8cce9347007465b494d803a337a4a4c01d1451251600e8c44836700740d94941803a307a49ec01d189909ae00e826a927300745aa4935803a2f0247dc01d11f524c600e8ace802b007400a492d803a2c62052c01d0149245e00e8a5891ef007459548d7803a278a133c01d04cd22ee00e8a7c913f00744ee4881803a296a42cc01d146120ee00e8858811b00740464795805610fa3c8c43f14923142054c0a3015207d2240c481132d1bb62d8869e8ca32acc2a3460f88e624922cfc607115e17f44c644cf930a1a444b3434592b621bc27084cf17d108ae27184cd09be217a040c2af15ad007600e8081057e33cc147819504561e4200ec01d06890f063768756803b0f0400e84458da21ff2040c08111010ffe1c484468797122c22943c98196217a1e0c9450db60072115c3c907960f040444081803a02044a286db04550ff64da829e84570074040894504561b8449a43fb997e0b821fcc1ad16d50d161828948845725241e483cb07f20ff41e0865083bf338c153408b897220d2044c0bb10bd02060e2801d0c7e0f24045808107960f04161808910be0c0c65780bb05020fec63f4089926a02243fe41038db21ff2044c6d9003b040c0ef8935003a20ec24d8088803b250408183ff07f2007432b85b1122e166c49e8687126216cc4408be10d1222ea0efc01d03be26c44a441df9282040c1ff83f9003a195c2d98881045624e432d8275113e166c49e85330b62245c2b582890f261e7c0ef88bb035a15841c486871261077e0ef86d3129908ae00e894107f20ffc08185a50cad040e0818945068a0f041e483cb0cee08ac4a44345928a040c33b89490cf624b400e83c907960f0435b84e310bd040e1ff83f9003a25040818656842f0be435941e782f619b20f0c1ad0541040e00e894107f20ffc081888104f6196a081c945003a25041e483cb07f20ff41e083ff0c1e040c10b89350cb6079c13a889f04ae22ec0f089390bca06145778445127907860e2856b0b4e165c48b86cf129a1a340f08931138e11943df869a842f251410b8949068a0fe400e83ff1282196c1fe86cd067a1aca10cc2831345085e36e89448207183c2b581031076085c49a86951262086434d87c1137e00741e483cb0782217c18180cd125a30bc4a4879510690fee0c7819b0f210d1636b894c843311a42cf421787f20f241e583fd0782085c0f3c651129105de1828c57179d040e1e483cb0782349200ec9410792174408181c5003a25140f381770ad608642fe8b250b2e227c4a48345055a085c45d434587f20ff436786dd042e253449a8d3103c2235c39b89c70d460ba43e987bf0d5a1a6c25c84550a51086649c894102ee15ac00e894503ce040c2e883c9079608645c8834507f61a4c49e46519a16217a307c3c907960f0469343fb83be253429983fb07f20ff464386d708aa24d4294808909aa34aa1a2c939030a15ac4a281c511760ab41a2894d0ca2183c48b859d127a06b453b89cb190e1e4c3ce86bf08aa271c39580890542076407a883a8c1f0ab449c83c1073223dc4968b0d0c1e24c438884650f921a6a47bc47106d228b434d46518dae24d2307c4d50c1d0d16345893d03c231f453b421982ee15ac00e894503ce040c4a4821711760ab410c869b0d9e1b7422a894d126a022441d84690d1a24c210cc01d128a040c4a48217068a086400e8d2c8c1f0fe41fe85290a5a11fc2488455029e24c45bf883a868b1efc4e3894511760ab40e28d2903c322ec6988b150506235a0efc3fd07fe07820bbc01d128a079c081894102ee24e42c485d107960fe41e083ff0cba095c13a889f0c2a06141a2893d0a6629dc3ce8a230e561f041fd869b03ba11540ef8041144e23da1fdc58907920f04158883b0192030449683fb09d229ea1fdc0890932121c48b8a3512610d1649c85890d16183c4a681a30dae24d40ef866d055a1a4c45d41df87f20ff422a8bcb09aa14a20bbc01d128a079c081894107922c944a481c507f20ff41ff86cf129a1a2c698893d0cba1b3446b857d068a0cbc45d82ad0506) (ReplayFast.packedGroup 6 0x273c0404def84a2070a5c8c4db09960f4a5b8cb71172217bc4554ded8ffa264216ec2dd116137ae1b8854093ef27dc34d49dd913a182c4ee4a9b882a2a6a639c3ef11c931562798c5a971f2ba42f78970961b2c945c785ef12f51e2e2088505161912be33f84ae8f0f31cc5b146a9952231545d144af8d460d7622e841d01ba0a0c14e8c5b1a0e1cdc1fa835d095d09f613e81970b5207dc051865c8d4f17ec2d386568b8f28846bf44c58d4e1aa426244af8e8626fc16b82d5095e04dc2e384fd0f0e1e2a6f4cbdd094614aa68ac47508de25ca5f2c4db17c9292618886b2935319ec2c3869b13523452302ca490c0a153a6f3cd01124518e624b84130a61173635984d114b9093e2e6824f0c712cae26c8af6954b2a945954de58b0a06140ea417182fa069c0b84de390de136c4ba4de18d1a25926efc147096a142a64cc1331931377667289a11b2533fe2b98d45030a33fc3ce4ddb84122ef26ecc7fd132502c625a814701610b7616e8c278196309a6ebc0cb1b0e1f32058c0b1023136066c089729bab30144434dd389e62d8a6e8c0dd1751329654580cb10a131ae3468862848708041214721946a1c842a38ca50a810fa604480d0804f0fa40134c0d98d615423b6c3750ed928d625e8c0c9207003400287da856f0adc51a80c105f230a448180b71442031444d82b501ce0462644cc890f7d06c614d829d036206bc56c4dcf817a357a6b4c2091abe35a43ea4dcb8926372a53ec795087e0dcc53e4dcd802e063c4554dcb8b5637261bb83b3075a028c067805897c70c344304adf95be0b1c5f14dc78b960b926e2c28315ad370e431885317c221a26e0c69f086e153a3b6c5fb0aad17662f485d90ed936fe4ac8dbd819a21b248ec91d12be23045f0896e994f03746534dbb819a2142653c9c70efa329a6dcc0bd019e1fe2653cca715ad330e3ca8cc29acf033405e80cf1acd334605e8cd09b6f03344344db5819a21921b6c36d073d36ce4308db185ba2e0a0dec1bd054d00b6016835e9b4f18046d34add89aa2b743c84d058a663414548430f861e286a6d7c0c912b531662bd856f123d178e2f18540856b0be416f8c29056a31641478a21146a00a405883ce98b335f415a8c59054d337666e89ac86df0dbc2174117822e357a678c0c100492ac62b88ab0990715c4641466188ae33c2262c661098932361568c8c95631a045584c838d02320a643c573190d1c861ae8720803b0c4c00e4d558d0235525b4c57316d11ade18986b69b0f19ec6c34ba5806e2e9204dc30301352d266698b489af3144c6bc434589aa0d122cfc53d0b3d33ce1828cf298bf180462f4c978bf2325a6d6c8490b1e20aa4cfc05103d9240e06082f918520adc16f80b7146a35040628175079a046404380e71206267a6d5cb7b0539131633584c49a5734ac4254d679ace2142619cc3310b536a66bf886a85fb180417e4d399a72211256ec5b715b9339622c8ce49aaf365c4214ab78c0a2ada522c089079229124eec89d13ba355a1ecc4d907b1369e26e83130d71369634389689b4706b46804617878e185a5f1c80717c536865f088c2986702ec6194bef97de21ba6cfc04b03b536764278873061a02ec0c6828e85ef0bdc5c0cb81051d366e6c888469703277c5c04cdf8cba197c2f7863c96eb16d41358b750119327e66f8848848b091464f4d998336063c3ea4d978182219a651c68108b2328a6cac35906ba15726c9c41d08b20ffa6c8c0c110d5363e04682550cb934062b88d00968f0f445a34d8d818a1fe26c5c45907122c0c6368562997f32fc4474d53832e354a6c4c5330ae62eba6c3c41d08b610c20cac2f505ee21420c6cd87032606340ca87a89b0f21cc0cd818f0f6508d60908212841306442a8401d8256134400e89dd041208d2013c02707012e2e5c588ac97df02ec5f74b8b971621b26c2c04b0b2607725c5c2dd1715360e12789d8980b32c46024d818d12230256dcc73160513162628ada9ab322346ac884e9aff02ec06580169afb0ad45234adb8cc22b6a37ac79b0dea10ba4f9c9f30f812c5e58b842c9af7064457e40fd808603f2671c1f119c6113a11fc23f0d6a1acc26885ef17951ade27283d98c161ada1eac3d507b215126bcc47b167220f26bbc00b09a221c26bac75f074119d63a9838c85270e242b885330e3619d43d082929ae7331c4b84d71818a02dc3fc4d6f81822142565c56f159535b61628a211a6d15265268c068913117c2bf8389091115162a286630a9135ae2668aa69ad30dec2ab4b9986262e626b3c18f0f7535962f7887a991b06b42be856313c20e1c6464b69835a2da26b1c1ad0431358605b80c50f6535560c38d549abf06440cf87d49abb06440cf87bc868b13341a24d5b835a2b4201ac033006a0a821e0c3c10719356635a89d30d6613442f78bc29aaf17dc04483c90f4535561b885469aa7067c0c887b297372a7c1b48b9a973b2e744ac4d51873e1d743e34d4f8cf619e44a94d4d88c2115c4ac4d4b8ae224926a4ca75089a0e2448c4ce5883a1a046724d478db221aa0fcc1f902f1351629985730511350e1bb85a70759350617c828e9a7f13dc2244ca3883a0da46518acc9a7b02dc06288029a7706340ca87e69a7303044344d37816e03143f34d35816e03143e64d338cee19e44bf4b19946a2c64153424b8d02)) (q (ReplayFast.packedGroup 6 0x5d415f82c1108a0b0c4c2842f130610d42c089630bb6205c1818161069e24e413688bb0996136c68e8a5886bb1a8c14186770a26222c56b89c70f7e1a6c2c48b0f12f2104450988a905d20d744aa848d1a85176e33b888b0552205c18a83410686357436789890652245c470841705062b5c39b89c70fa61efc34d856b0b122c3c483865d12f2174450988a905d21b2c65c40eb81d6114a2c0c5810d1a26222c0c1750a6b0b0c3678984886b05d416189850582211423a8b72885f05d416186db13090ade09d844882eb2bc40ba41df839e03e20e0c78b11ee2d5a0bac2b70a6a260c2178985038226dc4b78a93115234e40ef889f0d0631fc0bd8db712aa32f40ba8cd3124228bc5c4417592aa1a04014817b1152260c2ee853d01e223144458ad5138a068412f80d102ea10d465781610096091c490828100fa18e43728b3e8a6b227c4628d39085e26140e089b701ba25bc3438a93115203c40ef881715be2484513858112aa1ef46f9888b144a262429a82ab030a012c4c3867d0bca1cd421a88e104ae1c1442c45819a7210bc4c281c112de03c456f8921136e2a4c454889f06d216044c385e50d0631fc0bd8ce50eee270c2a2856b135628922c0c1c112de1aac2194535965629ec35984c90bb507060e089870a6a260c53d86b313a617bc2c0423984721c1a2edc5ef14b114d62178103130907060ef86d313120cc436f8817130607044d1442f8a6a10bc53d89868a6b14d421789870d66176c4edc5ef0dc2260a480c66f0861176e217898713a6160652c84d110d114de6a0832713b6371c1fd4535885e25bc219c869130e137453d442f96e614f4434842f0b121604445827b195e356a217c8691a7211d444f88c5055e19e40ef869b0f8226fc511842f098225bc0b0843308562aac2f285db1152311c4c14433897a130c33c82af08ea1a6c3e089bf0f7e271c6ae83151276240440a8b7f0e360a7429b853501aa26e41b8843296ff0a0c470832916fd10be44f88c51a7221a40ef8679055e11d434d87c1137e205c218842f06e230f444586cf131231d448b4c3d8f7e271c18a893b102e30f4047891716fd357635186a111c20ca44c44cf580fa028467a4ba985562ea26adc6dd12dd32f622e89b683bf0d3465e81df12dd32f665e834d102e0d2c13681c0997b260c36c87fd0dc22612614c26d0695309633c89ec8f7b02f451087bc856f25e4434828f017635720efc16110d107060d9886881670adc61482df016607040ef489f85661a244c28817197a261c182868f13121b5c36a896f1306309449a832b113d335e1a9834d065a278a65ec689130a1b3c3478988984b0d2c1a6826d113d2dfe36789888f7b033c3de4b739b6e2552578c30310d12a4e5c28c24935726ac6334a438bda17ec1e449ab948626aa52dc2af0af60e245bf49a794461f4c549479982fa060c4dc4199896a269a026c19900990de633e87991a89075e1a9834b02c62162061c2cf06f2030c0648a5303ae254c34285a514861a0c3fe89510c2e30342fc8a8083af220c342895503ae296a540c6d312b5296e167868512aa1a0c4ae8a5312321a1c344894f117a0e246ad87a10f4a288c3b78a5b02ce254423584f70da6111c4ad8665060a0c3c35988a10fbf17446c441d784ea2284441868312ba0b3c52989190a66075c173830512b61a8433e82450da612e44a8849b1486195454041d784fe09b45038157025e020c13a88a104ae220c341895d059e294c48c8935069a22f442c814911b2075c374cb6716e5075e35281ad0a6606142c5880511e624ac22a849b091625444a7848909ee0e246ad8c110fbe07ec3d387a501be188c395875f03ae01243744a5b86a6312418288a11a8a256a529c5b114a5091612287998bca1e62061c0c312ad122627b873b0e7a1dac3b7848886f30de40648a5a8187030c43540db884a108c06d83670bc5296e4ab8af112a21a0c4ad86d312b90de61678a630192255c13d85b315e232f418283788fbf1f7c361437986960d4c617825519ad038e14f829b0272038a1b9c37906e6296a706c3d3002a0f24044835f087d098613081da8e3b14cc0d6871c8ca314cc1b486810b1619445254e0b8d461eb2601c0dd083a1efc3be844b16c61f2c37b89c7053e2b5c0d681a90276300c5d24e09809611bc5258b9f0e490ff61418beb07f92e7e51189bf173d381e20582489b3f15fc6cf4e058926125c666471d8e3a1cfc14f4bb1976233925bfc0dd0efa329c6458b7f089930b627b841d16c630b43bf4e0397c2253a700ccb70d69347603e85091a3a0a0265bc4cd196d18d642c8cf885f70bec0d982030c6937fe23d869a93db11f44f646438c862a1a6fec3c507a2184230ac3c507a21852517ca2f19c90f0622d841d078213e43b389b90eaa037c1c6844a8783116c20e8bb7088e037c1e04de584be37926fdc79f138e18742bc81ad13c109162c58288804300841224df98f7a15bc3dc43618b1a06440cf83609bef065c2d481f694530e242bd8560826704cc5144d1388ca19e44fb8ad0945b0fdc68986268d6f17ec32f431390c20c4c35b8a2d0d65159606e886289fb1e143c0873f0ed60a7c3388564895b112c22684ad09f937d610e82d49be71aec3fe49d993b201940464a8b9442032c54542b585060202059c2e10d2a02cc15a4df18d36) (ReplayFast.packedGroup 6 0x17fc41186830da6209a1eec105103e0f2e3828be10a1900f60078005001a0f2c40d803d10061eec670849c8303206c36c8826807b041440f868708121fac1e5881b101600f4082881f091e134c1e280831be6144421f83dd0a5100f6082881f001e001400687e70c76115424b849b120600be38280dd0ffe041440f803d00721fec400802f0d0a244c508817510261fbc5fa83690bba06240c0840517b518ee007800d000a1f9c082881f007200ec51b8cd318ce240c3ff85a30b5a05d432088128813041440f86830811127636f882288130f2c40d8105103e10242868827020a207c01c800f000a00ec006863b093a1f8a31dc827020a207c38282ab0f32204c2d587ff020a207c3a2870488130f2c40d8085078e18ec082881f0e0a00fc01e800f0ad205d420487ff0f16209c082881f0072003c002803b001a127651b878c881302141e583c70c7600fc01e856902ea209c40d8105103e1c1401c80050812204c3cc82ab0fc6032424e8a188f331c140d68b6b0f42288c3d3872b0e7e041440f8085010601ec0078005001a379410c87a91602085c1778823196a05ec63f4409879600fc413881b0072003c002800d06ea0ec4204878d8db2200a1e5c105103e1c14042808300f60fbc37e87eb0796281c3cc81750f6a1ffc343880b17c21e323ccc1050d0a207a1e5c105103e0f2c286c685102d0f2e082881f07de003400780050ab21ed43ff83c50106211420688030a1a0f2c30b881287971bf43f58705035a041440f803f007634043cc880b07961f8a422c3ef020a207c2ac87b50ffe0f1c37e87eb0e0a06b412485a510263404343880a8f6b0f1c2d88e068f331c14155800f000a003470487bb02f6061418187a904ea2a623c5c9030e8b1a1c5f0880a8dfb041440f85b3007a00e41668a0087df0414341881e87b3003c00287ba87a70bb450f42ff862a1cca082c005001a003c3dd800f000a003408288030dba208c18586e11036297c663821589a213941e941058e0a003c002800d020a2e4426e84d710461f9c33b86cf0db61edc40d80c10d1618ac48181750d1a0abc23a880b02361ffc20882150d3615ac6fc82718bda195a10ac105000a1374411800f001a1b3c3db84d70fce1a3425c87c1137e375a08dc475055e296c5d94105820a206c36d8a5f10450416006811b000a003c10a82710f6e1404468844102c214ac22a83030e0a1a5c5cc88ff04ea1a2c5ee8823062a0ca41a981750ffe19dc50282a9020a15ec141869b120637a43c587be84e31b54367881b1b4e208a08dc271042a0c0c0b08083001e001400683d307b201ac411812d0d9e1b6c08d87b710360ca447f4271842a0c0c0b08705001e00140068ceb104619dc36786db0f6e206c34588ff04ea17c4596862b02ea0ca41a984110d1a09c450282a90ffe202c14184650d361efc4e3888a842b0c0c0b0808300f60014006821507de046c17f812d078e01ba1f7ca5f10461b6c40d800f000a003436787b70fde085450282e90d460c0c0b0807b078a1404037852d11a204b408583ef062a1ed41a743ef8e0a0a0c16b87450e72020442242ff94be208c36d881b001e001400686cf0f6e1fbc10a8a0505d21c1418181610a26020c1e9811b081a2f940968bf307de202c17f83150d96196c13d86fd0fd50bfe0b0853108aa297c411800f000a003436787b717e6202c36d881b0cee1c1410a8a0505060c0c1a6834f0d160aa4082827b02ea240c3f58be10afa2e0c601869a842b085417f8822842b1fbc18181610a261c1404287fb100200bc0078005001a19dc36786db0f6e206c346832910160d341a7868b0552095c13d81750fd606b42be80c117061dd45be88f5026a20d410a866d1116130c25e85bf050e1e62454c27b0b52197a44fc4bd17fd222e382800f05520b0415f890316c21faa434c7bb108b003c5be40938cda024c0ec481588622b8c25c8a7b1045203e0258b5c8473012c1578d85149608e40ec47f3833a31320a8c801005e1d340a880f68a2b2d8c06e85148f1b03243f147058fe61a2440f878d10461a3c382478d8f1a0c2c3f9868f104e1a2440f86d70d6a137440747bd819a1e360078005001a1eea3c5c9c715ae202c5b287058d9e209a381c847111a259463088c68dfb2e0c5be82ab095d1b9616582f303ae0d3413c885884e315ac32c865704e21044587463984aa18f22edc4611a7d16061848cf685f70c2437e411d823a0bea139c353069a09cc42c453585e212b40af81b310b230a2256c34d06a609fc42c4435859e294a219c2cb03ad0e9e2da827b06960d4c1d38a571bde07d21d3c13f013e0e9c6c7442f882a01fc2da865d18822a6a1aec2cf092a1a7a18bc5a714d505d61ae8987062e25bc0ba82c30dba26121aec1750586261418b896f060a29ec35989d310d213444ed8a58863319e42c48dfe862f10cc0ba8535085e260c40b8989062e2384434816111ad0c5e4c4889f118a05d416088450b02258c06e8397086a10bc4c182c3130a19dc28982bf11160aa449d881506ba0c5c18c86e50d361efc3e5877d0dee176c5c384ac8bb7227c4628175057e0b0442282c3130a10bc4c184350b02258c2ed80dd11160aa402380fb10d2053c6258638895b1c0c5d2878d09591b960ba842f13060b0c4c282bf111616245878979142621a431cc89f118a))) (q (q (ReplayFast.packedGroup 6 0x34c44208db512a234542be867705621a6c3e08a231a8a25b46608c0703222f3c4df880312be1dcc50b85a719b1207e5fd81db008e1c0240ac6cf0039203600e82270d9e25ca401c01d0ed3089c4b986db12e11d261418e0a8e631dec1a5816307b91cb617681d68df70c541948a91050623722c1c00d0d9a1ecc4f483508a9314cc67e8cec844f20ec660822712da0b0c42c42279982089c452886505862e1405d8d1b18fd089e1138181003a1ff435d82c30d2e1aac6a28793138e219459d8535012a3604175c2ab1ac5089e4438865060630120bac0bd02e908960a6834c803b21944ba801d14bd07fe5ca8582803b00744b982c312ea152445283051baa138c27284d112a22ba46b986b30ba217cc4b6868103fe230411289cb0c3a1ff2112c01d030225ca0ffc01d0d1225ca00ec975060a0074422886509ca13445c786b283bb2054031c15704290076432801d11821a3c59a401d908a25d427284d115d216fc40f8887003a097c4138841056236d44a88b390972163c33d880d11f224cc03d87bf0f961f044e387310e5626fc5fc8769171a1b9c37d872d0e92018c0bd8185154a25b2031c2b10ed22fe433681dd0352011c5b783fd05d607fc1128063044d007643280bb114a34944528827108a36d44ba886910060074068486981962192413c9750582209c4528a4d1a79209e4138975060a211431f8db504361acc4e986110182333242cc9df180d209e4ba83050582209a422ca7b12e920ee6988840904f277c69e48238cf6282c34d481f92ea33cc6034345868a29f240dc0510211205e08282e0902b202c1a5832b0f6510ce179843290270fbc1a8480b85760d341a9827f07dd200607382a68fff0e245818cad17b5050e3be879f02851fee13981d702ae15623f7c0c5016e005a3f5c279160d088e0ec822303b515de10d85768fc7137c2668bde800b001466b47db800a2d12372c0050dc90476002811c84e700141394535800a14d2256c005095910ce0028432874f00141d341c1800a070231ac0050c690dce0028372805b001401641d7800a075a3e6c00513b11ef60028b748f6b001466147b3800a30ba3d4c00513e91e6600289e28f1b00144e4477b800a268a3b1c00512991c1600289488dfb00144a241b3800a06ca31dc005128118e6002893c84d7001413545a3800a24d22ccc00511351566002893086bf00141af43cd800a0f321e7c005079d0f0e00283c28813001447643ef800a24b2052c00501490f76002891687b3001446b4267800a099a1e5c0050ec5085600288ba82a300144de411f800a2202082c00510b1023600285a2810b0014046408388ca2a7203dc67b08ea1a6a01fc38b179100f64558307019602ec1618dcd051d00ee429811f118d00e617c86b4805f0c14007c2bf06a5003631983310d9900160078005001a00bc40180390812156201cc7bd001e00340028869000a003c00683ef001e0014006870500f602140418a07005e200c31c80390ffa30b43dd87f906161acc35a85f3042900e60078005001a00ec3d1807b010a020c50387050f6600bc4018639007a00fc01c87b9070a04141d887fd083630b43fc830f060a068463f41058c720034002800f005e200c3828681083a037423782ab0ad616c42cc8017035a14cc36c88150ee21dec4e3879f0dee0a7c150861f050632640a8403b801e00340028104805f18e40078005001a00ec242849709361f343d187db005e04161ee87b2805f18e4007800d000a00ec24d87db00f60214041848f140e125c24287cd08aa00bc2ac403b8076156431c800f000a00341668c6707b216b43e6863b1be62b743db86d10ff100ee0078005001a0fbc0078005001a00fc31c8105002e2d243d1803b007228dc3ed83cb0f6516e65f08180820b003c00680050c7200ec01c8a370fb61ecc38281050f4606045f083ef87b21f3217ac2c30b721a7a082c639000a003c00687b307de1edc17a87b9020a060217ac639058630ea082c705035a003c00680050c7200ec01c8a370fb60aac082879907f217443d387a10e7e1cac51182191bca004c3d482f50d0e31fc3e6817b01ba32cc333829e8c73041440f45598dfa206a217c5590c710e9e2ac83a686c3156421740b38ab202ca127c559049d05d61b0817480431564010478b8ab22eb23b9c55912391d162ac8dc28d27156466f469199c605d2345c55911a90a6614c81748493156412446858ee605d2227c44f02e9185e2ac86168c7b2d040ba4637966205d22c6c58d02e906ee0dd817487230e440ba46318c6205d2317c63702e918a631481748b7b1a2c0ba45bb8d2205d22d1c559107516862d181748b3b15642dd459b8d2605d22ccc5a102e9165e2cc81748ad316740ba41c38ab2070a286c56902e912763178174872f15641cb44058ab218f21cac55907290f9e2cb817487c3166c0ba43af8ab216f20c0c68502e900f60c086fd0fd60f8401e4181875e0604082881f001e0014006881b007a115424d848f090a240c3f3880b07c200bc3f543e1801e0604082881f0936240c242880b075e0f743ff43d9820a1a1c40f403d801a060401e83e107d614c40b083d8875f060401e83e107ce041440f803f0072125c1d74181801e00140068803020a207c20286830301102636c83ef0f6d1016082881f007a003c002800d1006) (ReplayFast.packedGroup 6 0x3cc4a386cf104d1e3600e8509042913f63b184fd12851d8e16180f3128e1ff436886d3127e1d8c48a8769892e1bb23b1c687125e1a2445c81810a9624ac1fa83f707e611646c987630f0221fc3b5857f035a158a3b1c3990a9624ac0c08913102906d62b781b48eb3067c2a9454b819a21720dac533036913f607986db128d118607986fa88af0ac45504447881a134c29443a18d9a105c1ee41758b2e12340ba83770b1a0ecc1d68197033e032467d43458a56029c29442c7868a17bc35840f381e60e84163893f0d0e2302163c2c7060a331c45d43a1859203ca163c2c701e61b5c164c68d12950b1e0798687128507ae34788b881e703cc1d0893e81e726cc0f5894301e624bc16485b1122a117c34482c6859307ac4a180f3125e1a24163845508c61a7c1648838858f22e4497883b01e60b1c49b8533036a1e943b7844712560fd41f9844d01ba221a223c3f507e6115c64842c783d6250c41d83a1127e1a2422389370ae215cc48a887f058e31a418283a6888f0e8449f83bd07760ee403b807500e6235c63743a181e607ac4a186830db2252a0f5c1eb12560c144d886b513a61e3a0f5c0f311aa0fcc1fa883b125e03cc2308c910f021dac1de83bb077201dc03a8073060a07ac0da853318de2ff20f5c83b077a0eec1dc807700ea01cc1d040f3925e03cc0f58942874315bc4d98bfc83d70fd41f98a7b09721354495867b08b62c4a079c92f01e60c1416183a11072126c05b81670d121a7c00e8353069a33d4123865518fe1acc45d81eb0bee0a021d0c83b077a0eec1dc807700ea01cc1d08455092e123c48a892b0f1a200c43f891317f90e86161830507ea0fcc34f8c7f0d6629ec2a584b909aa24dc495868108ba2c4a135c4d50a5210442fc879081e70e84079883b125e0c1413582a905820afc159883910fe22e423481ad09f90e860798943060a0b0c135c6b5044b132428c82250a2103ce35d80f30ffa250a079c5010a1220ec49783f507e603cc48a826b088e0e8433186650ec5111e22d846911350e861fa83f307421e843d28a230ede3244223892b0cde123426a89970d6210fc64d893684d720ec2b5857d0aea15bc43f893f161a09ac1ffc4110cbd0e8641d83bd07760ee403b807500e606d429983a081e720ec1de83bb077201dc03a807301e61e043b587fb07432ff418289b10be622ea079c3f1107615ec497846507e61da43ac83a10f7e0fd41ff844d1116199441c80f30105222e49783f507e63244445476987ea1df43cf876907fd235e1888aac91ab1b8449f478f89aa1334370878f0bde24fa468c2571941231626a8a7a91831b544a1483b907606044a1483b90760ef41dd83b900ee01d40398a7b09ba2ab245dc6b513a613243c748a589aa1ad244dc839111703244954887819220e2440c5290a6205040b48869810a0854318865c90cb12640b385308e4319f439040db8cfa036a42cc2ab18050ff615583fc898b1a8c262480f88ce296a122c67d04891fae2bf880e857719f44d340ff859603fa0eec2bb03b90d1624683448d4f15c4689452f82c61faa002c2b90009102e20586a68a271354518449f8a26127a0b5c51302d513b628984ec89d3144c27444a18a26128220cc5130831106e289841a8a17144c285450f8a26143a275c51309d50076297801c8a5b14b400e452b8a560072294c529003914c6298801c82cb059400e416982d200720acc159003913fe27f801c8997132c00e44c989920072263c4c70039148e291801c82cf059c00e451d8a3a007223fc47f0039121e243801c8907120c00e449989320072292c52500391486290801c8a4f149c00e4417882e007228fc51f0039104e209801c8823104400e45198a32007228bc5170039141e283801c8a13142400e45038a060072280c50100391416282801c881b103400e44d389a6007226dc4db0039136626c801c89af135c00e415d82ba007226ec4dd00391246248801c89ab135400e449b89360072242c4850039123e247801c82c3058400e448d891a00721ecc3d902c206cc00682f102be205c3468dde908318a4544478f802a02241e4878e90771b5c413c5bd1295125e24b801c902b200c49b44fd87ea0fdc1f980dd09fa11323d4c7a90025200e1fb83f307e214cc2b88369191d1fee299857103691e361fa83f307e2012c2bf83a10eb21df43cf84470ed319bc0da4763836a31b42234227844e2c2404141c188da2a7c22d801d122a070449746fb8d9e251a121c47d1539089e23283fe836b0fcc1fb855c82df0bbc3fd401d9b6a00743b48d310ec606d43b1816f102a25da0b7c16f043630dc13a88650f1a0acc46089511082089c12188870afa01ec3df877d138e05bc43286fb189606cc00684f316c61a344af477384ea0b043984227844e090c4438973056220ea3b1c22712e503fe3d981b901fe28aa121c86502de0c1c12182bf0ec5090e121816f060e09bc12681b3001d090e0b7830704de0afc0c98c0704860d241138973003a08bc03283dd104d090e1838243036506d600e86cf0b7a25da0b7c227003a25cc36789770b7a1dcc0da8ccb19821dcc15f880304f607b40b785b5101b2bcc1a941b599821dcc15f880310ca301c40681b512ee06cc3bd4845834605ba3b9c887003a089c4b987730d1a209e36789768ee7229400e822712e6)) (q (ReplayFast.packedGroup 6 0x30c40a869f03020c3c441827b0cba307427383a70942149a09ec81505861a7c341895d027a2364187888304f60d2c1a8865d060a2a04293430f85861a1c4a78689117a18fc341895d0636030c41e80dd0d3e11540c0874d0556078427b87370e7a1b4c511876f12b61124187830518de1acc33288a10fbe254a40ac2c30d0e253c34488bd0d3e0604341895d0c7e186446b88dd110604f446c831b0186235441e413d85da12b41a5813d04291d3640a84970e9a20f246ec2c30d3e115434488bd0d06257431f827b06960d4418282ed029e256c46c831b018620f462980dd14de1cf438880fb0da601040ac81690f8a021246bc61905861a1c4a78689117a1a7c341895d030218fc18a842f0186172441e80dd11aa220c13d8c530cbe235c48c891309420e244a984170a6615c4082855d11b21e9c39f8a6e91af09ec16186890d3e0604341895d07fe0e9c1828a8091ab037422a8be10556078448c873d0e72125c3b787dd09ee112433586c2917722ec43048c19c06246245dc161099614b245cc6030be221ea033c27502b20214319800d0a02147c596865b0c0621ea029c41708aa007429885050a02253c277846908ca019c41e80531231226e22a801c9117093404243a18c8a0e8241dc3dd0d990ffe2da83fe902b126c34f427385de09cc1a5816902091e2e234894e8c932eec35945178a261ad2107c4c910f5039624c81670f15031e05c81df109a2d3c63281dc81731b740ef884d0cee233415686db102a207c05c8981018e24a454f8ac8818f21340b38455131e104429880c710762572063c16708aa14c425c801d08b625ac28382c1042a1cb4623835311d222c417386a306f102e636e81df109a2334156881502ce19dc40f84550db6263c05c84110b4e14c400e84b115ca0854283896b072e116c6a1895c81731b740ef884d119a0ab440a81670cee207c22a86db131e24a454f808312ba25ac063888b1136193c2068649082e039429580b909fe141c3db820f0015039626385170016102407280e90f6e083e042820f0b9d226e22a8167107614c2445c167111614c400e84d3098e141c00582150bda197a445c167082e226c295843f09fe141c5538215010a17b4445489b882e10342638517001610242f680e9042a0214445c62d0cb1205646682ad03be213433b881512522d6449484711591205646682ad0db6263c36e81df109a19dc20884990ad2059c298801d09622b9410a850712d61e2c4c085890d36116c564478b882215a413888ba83bf1b740ef8b4f0562222c3678677102a1a6c5ac856b0b1224a44c0848d08221e2c2984815903e1a6c5ac856b1252104443441df85621b3c4ae81df1302162403d478f860605842d14391882215a4241839110d2205429883b516362d320efc6dd0cee0ac44458b4f0d9e077c5ac892883bf19dc158888b103e165c367895d01e2071420882710d36226c4b588690f1e14b427988b90a0608542cd88cd01ba2d8c3c286f70e7e21c4181834f062a077c15048b98b2e09c445c478f8f1e22e245dc411003a14c425888b989e2002a434c16902b221a244dc597082209c42418391102a0ed41ba837b0016016427f8838911711d442e82b1110f0334012487f898e265a42ec6cf12b920ee26b8870903f15f434d480b9366263a401c98f0ff70c1453d86b313a617bc6bb478f90e21b7426542718c5209c23c5c4d314d6131c2f6800a8f0705a413f834e8ecf214c181803a8ec7134c2638baa8e9b2f8448c40918122054a039c073103d036e03980da878301cc1e043fd80e60ff2390c0730e41176603985d88e2b01cc4dc41b180e606c2018c07300610d9e0398366897f01cc25f470180e61c5237fc07313691bf6039874c8df701cc615415380e6054a377c07317ed1b8e0398bd28d8f01cc4fd45eb80e617aa2d7c07317890efe03983be8ab701cc371454b80e61e0a29fc0730ddd145603986fe80f301cc03c44fd80e61d9a262c0730e0111860398b76887b01cc56c443b82d20fba1fac19117790fce141831b035a0aac5bc43f1860a2f3a1dec2ad158a0eee1568d628773021c487432d860a1ae20eec1dd10150a5e33882970ac10b261a782150c8e209a13ec6d1131507ce37e81eb869a0d4c1968558838301cc141841d08ea19ec41a882300f614fc3df87cb0f821c6c3be86f7137e145426241b58efa271c23a867b083a03743d6844b0ab60a7a0a8ca910b7901360cb83dd04f20cc419782bf009a07cc0fb81c3013e028c51083030aa626b421e843b0a621b1c13e86e110d503ce0cb8a0880ef0afc18289b106960d3413d826902a21e2c36640758136214a039c0f3128e1d8c4a186dd0ec6250c07986fb129601cc43f81c103d501ce3c783bd00e601dc1dc83bb00ea1d8c4a183f307ea152c49582c9125e116c64887810ed606d45fe80f30df6252c4a382bf032e0fc448a85af19ce0f7436d893f04f610441a88a7107ef056404243f1877a01cc03b83b9077601d42a5892b0ec6250c3c7847110062ff42bd83f707e60fc415f84fd127e08b413d81a31bee158c0208d750f4907063b189430f1e03cc4a3854b125619fc1fb83f30afa0ab40d684610ac6252c3cf87bf0d361b6c0e0893e85931fec1644839882605a400e48278a121b3240ac39109060eb23fdc76308c2250a3c7c7631286) (ReplayFast.packedGroup 6 0xb240f386cc861b06244ae830d183a1dea0f3c64d003a154422a81e6809b065c2d4827b06a20cc402683330f790c36186826d11c10c360c4895d0e62057c43041fb861a062601180a7136606244ac40db8046036c4d9895a81b7036c0c0895881a3085419e8826804723dc4ac802301a2036e36785bd12b903464ad80d1117629ea068c0d112b60c1446b86b2804734b441e88f712b2036c48c80d1004611542348d79129e083c4ae86cf03f50e960ac85070039083e2088505107200341fb801c83f7034469688f712b2008c6bc863f041d008e696883d11ee25640fd82b112a6008c4508c870ba217944d8895a83f734b441e88f712b207ec1d282af0d4d0e9638788831a5a036c48c88f712b2034423b841508221b741d244778e1e07ec06880db1232220c2da8d2d107a23dc4ac89530ade19e432f865d0ba218642af84770d35157e2b785330f7e1f043cf8a230abe29dc0bd88448e630f7460e834a8e1f220c13d80d08d4f1a3c45e447788d21a344a741fb9106034413d88f712b2220c4ae86d703f50e9615f895b060a00bc387834b027e05aa0fdc8f712b2034406d891912ba16d420883ff0cba172421781fb0c710b162da8a7082ef16d413d8ae481b7034431f817701b6083e4ad8305041d036e47b895901b623544a7417791ee256436e8177117a03441cc80db129e114c44182bf12b60c143f3417791ee2564068868f12ba0b144ad830503ba1b5c0bb42c591ee1b3c4ac40db81b60c3447b895901b6034436b878f10c105de068802312b60c142d1843b02ed07ee18281898d9e256a06dc8f712b2254c45e88f91106036c4ae8189107a1b3c42e4189871211941cc856f0cf20abc06e89ed0f7e1df46538c8b0d82352206dc95311ee256445e88f9110619e406d81a30312020c3df87c1101e288c41e82c511ee25644a9867901a2008c450827b10ba179467683a502f6267c23b4189917a23dc4ac80d105520abc41e827b183a1cc206dc95311ee256447c8883071211942b785330cf2034401188a1100a1a9c51482a9055e1e9c3d0883d0e8e288c13d885d0e621cb42f286dd05ce236467681670d460a0c0fd818906a20a4c18a8b2701b523e615681ad0d4d23de05380d09177134443040d180460c4c4ac88f712b60c1447c88bb120631fc4e28029060a0b0c341868901a22cfc1a982470501240e47b895b062625641618305004623e41a68c7f138a00a4068c30514f61acc4e981270c2203441e884e902cd22ee47b895b060a0c4c4ac82c30046085c45d89d319f2184247fc5b7092e1a7a47cc8f712b60c14189895905861f9a47bc95711ee1b444ae48f786261a0c4ac48bb8046256c10b853714f522e617683290c710c4e60e8312911705a41a947e78e1e21823e6c3ef02d20012387c28f017634ea189c95706261b6c28b895a8c730afc1a5834d02b21e620bbc2b3179e0d2c1a6816102b205dc3cc89c486271b844ab423187ca13ba033c6330109008e3f3802312b20c0405382c312ae019c4ae89a50c72256c36f806b82b205a42ac83dd0695019e36886b312b5014e34f86890ffa060445e86d90e1d008e035831312b619dc3f38db311b20c04445895704ea008c44186dd0d9e25743b9883d0562019c197833107ba0ccc45e8169082e0a0c1188b2d0cbe271c3e6856b0f7e014c34d406784ea0d3c3c1806684630c541ee8a91082e127432d4099846e08c404c818e804709d41808193057e08dc623802301320494036406b80d6222e18986db12b5063e09f888a80d72f8c4ab87e7117201ac32d83e3031e08da035c3c71b661f9c45d806b10c122ee6c18232917309d44ab47e78fce0c4c4ad47e7860222e44ac82c3170a31e43f3819b051d22e645c86db12ad0c36347895c83e70c3415981f2917322e4053895891731b3c4ae86dd117214041d088ba831f063c66a426784ce196a47acd37107923b60ac8169010923860d98860816336c405848dd89fe14a246bc5ff1ac9083e4ab86b30d6a274c2f7820e90bb256c1828d6c88ef0f7442e4453814e256415681ad0afa071448c839511ba254c2ce867911ae114c5ac87bf0f961f043cf872b14462da430c84770cb2095c13a81d5030a228223bc5d10c02362445044539232029c4ac845508ee2d5441e816708a6141c27f821511c214c432f84d91ac92386206841711c1114e0b38453003a14ac074840d082e132410a88e1810a21ec31685ef0cb1235e05388d712b1237605389591366235e4ad88d58d9e2052460c41700392056346895c874b0b041d283508fbf06b402587eb1b3e27ac0c1825904ba10f23a6c2c1016e03144ef87e6874b056c4304249874a0922387c497090a230223cc161069d04f620b85271025029e60e80a70b6224642d988830586060431f813d06960c54061883d0d1222f41f9cbe10d0e253a187c1ad05060aac3f589fd053504f609e88d9014e16944a985b3110615ac16181810d06257431f825704ea08544508185061e0d342d18315117a030c1f9883c861f095c0ab883d0d120fcc45e413d814e16c448c85b311061694161818105da31fc29a84ad02f600a409e8275042a27140ab80d0827b053c176834b0e5a32ec082883d117a05a415584790e1e1faa053c2c3102a04f418788d905da0414256827f014e1972187c2c30d0e1a2431f813d062a))))) (q (q (q (ReplayFast.packedGroup 6 0x12340ba83971a8513b622d86951145127e4288c091515100e2bc87ae87f3302414743ed879a22b434388a307f222bc1f683c3115a2ee461687fc87f3214445683ed060a1ff435980530db22dc21f6c8ad03020fb445789b1115a2ee42e888ad07f2123c4508497113a12144518455078603745f087ff10e6244c45343f9915a0f0c44c87ed0d12225434387fd1146037427685d1093e229c299851b114211743ff889d08061bb434f88ff115615ac43983f9055606b46fd87a70f4231ec391873f0f562dec13086e30541146e1f688c5115d127e1f688af09da127c27ac4c914f513b61f689b1115d127e2f98ab687db22b422283ec88070b0c45643ed87da22b434388a287db22ac1f68873115a21440b08c0909cd0fb645588ad0586060420183ed112a1e3c4284403915a0f0c5dc869f17c2125c44e43ed878622b41f085b117c222721e6cdbb11410e7606987a50dd204243b780a303c6364a022c57f071206b420e842d0ee21ddc3be879f02861d7427a856101be0e741cf853b0a72100c0228714878735bc41642bd89aa1e42152c5f90b4a185c60640c78daa031c4ca41e98c6623b40f283dd0d9623020f2c8ed06a106e632e865f0b9210ba095c1b9025632fa0f1c4f3003906e64478abf02cb0c0c436412b817621b2094c16500a202ac094812b0a6106de1f58b04827b3314438412987da14c2002c689038a001405b8cbe81ff268422440e78a6615c464940bf879e0f341e184ed1c19015e369897e800b0a940db80051a6a0af407380ff03c6042402b82a5036e122c667405780ae02d6347830c80af1b5c15e80ff054a06dc07381e3021200142438d34800b07a415281b70fde02d424f82bd01fe166c15280e70372015c0d180051a02216a002c1e3057a03fc002859b0d1e0a9407381090372015c24d849103ca0cf40fb85a910ce02d60f480ff000a0af42cd868f054a039c0f181090372015c24d849103ca0cf41f781b7017e04a405a852f027a005a24fc1e3057a03fc0738109037212440c441e983c60af407f82a501ce04240dc849b036e333c34786d5061907960d1835104f6079466e81e911c207a40c48d01124a0d8636a892883d3248c4ab8d0112f5078e15280ff057a01440f1881280af015c24c81088373166c07f80050d1e0af43ed81b914c607a41a8827b131e1b4c1f8898c83d30fbc19e836111ad06e63ed844101ce0a940d180ff000a166c15e80c9037207a418a83ef067a014408481f7093e16cc0618de712f507a607382a501fe0af44eb83511632078c344849f0a3506e607382a501fe0af4344849f02122d9c0f489ac81cf0a940dc80e6854b03fc00282bd11aa1e6419e880081cf039c15289d701091f6e34786d90dbe26543ed887081ff1edc07f49038962142a47cc8f5132623de368899091eb1b54479cb4f132923864be86d51301235e46b86e111b31b644c948d793161b5c4c748d5857a07b407f8051102522ee209808490bb13642648bde846b14d415f82f1046a0e4c20886570cba0d0467c42358a1a08d40df48458a5a14ac20884a2904f1234402c4110a611eee1e2840d0a5a05342884567881a0e0a1b8c3710acd1bae434852c86e30dc441480dd055e00943df89c714de21543e089bf0dae0be435a84b91b0e144a1b8c5670dae0c141608167016e0d4c12b83c1055a00943df87cb0f821df439589bf1446031406487bb10c229344ef867b08b61074147885110ce1bac0bd8589150e30841b843c1816e213c6798d0a86e31f9442b80c5016e285c3dd816d13be219c672837107811f9e20886568f9b109406f84488f7b0bb461147b784d21eca3a6c2f30d6a085c59b8b0c8e630b0415f882a8ce703243a642958ce60a54224470f82ce0d42382c0bd019e0f0a37ec84f0d1e21c436b86a7857200143e681590f320d2a324c2b904f61f341a5455f8d9e21c2048c0f7012203e2259c2ab030a351455987ea870310341c0403f81ba0364262843d0eaa00fa23bc9df184d114e5bd8dab053603540d2800285c70bbc275815902d21564082808504062d4417184b309dd0fde0558084830f061c5c943f3816e03145c287b684c3011c130415d82ba1264298434786061c12005c3050d6629ec4e985f30992002a189c6a305d21ab2186c87106060afc67741bb83762952164c9bf144630fa15bc4d50d6107ee2bd8083071232220f3cc990df9062601180db0625014e2688a5e8047079c47a8189117a07ec44189590302008c1f98918804707ec44189590586036c4ab80230b56014a0fdc9590586036c4ab80231226040c47f41e7804625641618c1d13bd0626344895881f7008c2fc864881b7036c01188f3014e26cc4ac895b0cee07ec45e830d05520afc1608883107a15f40d681e7029e06244a7846901ba1a6c3df87cb138e1df43cf86f7053e0a844f080fb0ce6090415b803083130c3406d81fb117a0afc44182c1107a0b240538959004626cc4ad818907ee25720f3c02301b607ec45e830d057e220c160883d0592169c15480a712b226cc4ad8677031225740f38347129e0fde36e820f8906083a1a3c1ad0afa11a406e869b0f7e271c0f0829f062a0a0c1a782ed11b10b2648c84531c05079e1868347068207ec45e80db057e220c0d680a712b215f415480231366256c33b818912ba1b7410a82570a12) (q (ReplayFast.packedGroup 6 0x28c080ca57038502fe5348cb115f901b6161830109721edc05f8189163a049c27582e30d121a1c0ac816911da149429180950ab20d2c0c087fd062a093463f87130d4a2d440bd8193033604041c2806d076e08cc2e8818d109620fc4178843106e19fc20e82830a910636161818f031a01d20c7c88510fa222420e845d19050636175830f0e6e2674532891a817f033416183010f6e1fb41a58315017a03245c2821b019e321421c8705017e0f3c34f868902d209cc3b18181031e01b451980950e2608cc0bd818d0c1a0c3c2d887a28fdb0b0c18080bd170a15640ac8155017f033c21c80be8f6f0b0c1808b850c76311c3db8d7f184e1f6e3688bee8f6f21ac43786d110e10ea624d81090dd200741d4869e8f631ec426c8de28f632fa426e885e8f1b10443c647af85961c3a3aac4110a511986141831b14e50b1e20888dd058d092e1c4824b0cc1088e0d6857f00961a94141831b1ac60c3c39b873b02f61d0c3798b4b1b3e02bc1118df4885b162c2398369137e288c3d5842c81e7012c2c5847306d230c41d1875b137e288c3d580f2885b03cc21644e9861613a237ec1ad138e1e7c4f789e10a7610f2372c275015d1946025865089bf137c57b414b80fa055c0a586e88dc7351405740318dee1cfc01842958ae613dc23180dd035a0a7c0f082950f0a1bdc3958d19030e2dec3714031835a0a7c0f0831d063e00c407c46a78eaa13122f5c9cb015d09a616585eb0f660cc4134834a87830d341a98b3f0292091c042409f860a0b040b3834c80470b4c04f886d00461114437413f94423342011c86d19e60c1466880230d6607141e0882903020c1416688670ba204fc47f86870d4e216c431885308e603743ff413f860a18fc35a8cf319a20fac2748dfd060a274c53d81c507820b341378d7d15ea1604341802f027e2cfc42f816b099118de2e885dd0c4f2f1c359409f813e178e36d886e813f0c140e285e310a6179c01287bf138e0a0c31f86d510e233cc53d89b113a6334415f85eb0c4e0d2c18a83dd053605a404f81a309d228446fe462784de1e646fe84e902b117ae1a6835306661e622f3c2af078220a22f1c1c5060a1bf2059c2b9064602cc2cd45df85de0c2447342f992a625fc530886681670be405945db819222f22aec5d70bce152a1dec57d07790e0620883808a17198c3328c130ab90fb62498a7c87b303340c443c38f6e1b92057c3d9115e0fb46dd88a1015e11d41e143d990a20f641f6830514f6134435986e116e10f661ec8a7a881f103c4e3877d052a0a7a25ac5890cf20abc0d68b69174634bc1c5875308a6000c5bd824102fe0a7c049803e877f12d40a3850a82831b84452407794f61754182868d00ee1b34481807d02820efa2eac08706621a3448186cc8b8723b429585310a1222ea276c48d10fd108626e8a5e87f3104400e43d989ba21421ebc56f15ce28e21dfc3dd1481070640787be82a7154c2aa83e70c25046e279822681e719bc21085e30e4102be1f686dd015e13b445540af815e0efc45840af87da02bc44a868d11461074079814f11da059c006882d09e60abc6e840f382a609ec07982a907ad03ce34688a302a610a41f68677015e225434b80f3105a046c34d88350f7e12e43be8dd31089046e416827b07da046c20886370ade229c15f804c8237228c057889507da227408d85bc81e7054c13d83ed05960d441ee84170252126444e80f3153e16f2079c89d02a607041f687c1137e26a415f80f307f1054e42883ed0d9e22c436e84ed115602bc44a8873055a19dc0b083d9112e30243bd82c1105a054c25c868d114620d42be85bc82a702bc44a828307da0ab43f685c3113a164c0258b590f7e1f2c4e386f70e562a5c5f5845702a6025c0ed85d3835a16f22e1c0af112a10441078771114613cc2848c5b042a2cca033c08d04f6275c4f380670cb117062be89f7093f15f44f743d798120d4a1e6c16705820bb43bd41c1878617441f68677015e225415783cd0382227c4df87c100f61b3c36e86db0ad622c41eb88aa879b0fb42e886770ba60f341b183bf11621b7445580af112a0fb4157849f137e1f0403d856b07ad127e50a868d11450efe36783ec854f05841a941c187da1b3c1f680af112a0abc33b849f054e226427685eb0b121a6c3e586f70f7e1e7c4e388b111560efc3d887ed0b82225c5f58a970382189c36388a316d2023c5cb8505093a20ea2e0c3d910a113b636d83ec893f21cc15f849e854f02bc44a83ed055e174433b85df054e22ac4df87c100f61b3c36e856b11620f5e1eb889d082216f432f857d141e21ca1ebc56b115602bc44a83ed055e164c1218873141e18f21e6c5d5114e174c45585c10b8602bc44a83ed055e174433b83cd0d361efc3cf83d710e627bc1f3854e87af03cc59043cd914e15ac2a740af856602ba153c4c307ad05ce10a834e815f0f0c40987db015e0a9c0b98ca4815f1f6c1e681c5015e06321e6c0d30d2a228c3d783ed10e60ac41e6841d07da13b433d859b0d1e207c45887bf0efa176a409c7af065e22c436b83ec8f5f30243d7834d02c22142400c34d10020d2a276c3cd09da0fb2400c15904291f6e6048bce8f5f0cbc458832b07da1b5c36a86cf11da22ac45783050b451e460b084d7104d1dc600688ed0a5917ce26e86b08a5f11fc21f451b8822) (ReplayFast.packedGroup 6 0x73c6378c510d1a01dc41f831506521a2c141883085cb15f4156869b0f7e1e7c18281cf16d2210c637829885c70ab42e042db86121604700423f90520c2c11f42998dc2211a0b5c07f010e05aa13bc4110ad221a211ac5ef1361073e0e784a70d69073e26e8828839b09dc05741c9833e165c54a41a9891a265a0bcc6b503de32da0b2c5fd015d057625f84bb06de16ba072c74d12fd017e0d681c50ad607340e7805f0b1205940728b5b159e174c4c086d7082221a40ae8179033b1b3c4bf417989b221042648bc082bb1b5c2088697022e209c296884303522f52072c05f01ca06b40ae85bd169d05d614c80ae81cb057402f86dd01ca017c367815c81cb06b40ce81750b7a05740b2805f039e073414880e50172257442681790f9506760d685bd02ba017c2c9819c836709d4177834e833b1b3c494415d835a0594220805f0b2615ac0d1815d1476249c1c9850d0c5206720aec1ad02ca017c2c781cf039a15ac0ae898d0392255c0d98d9a84530c140fec2c113be1fba0e4ca6b164a13b436b85bd131d06ce0e48a7a82bb05740d6856b0b7a059402f8697039e07344d989950dae05d4208895b10d206cc0e4c4b90391072e26587b08393361c38681368367256c0788441108a06a62798b630f0a05e637b813682bb06b42b585bd00be26cc42589950dae104413884f117d221bc265815c82cb017c2c781ad02f230540b285bb136625a20cec44f033a07c20bcc58902f106766b5869082f316ec4b04165835a017c2de86cf0465017e0d6818100bd04de06e845d01f10436053895682170c5418d834b05de004a02fc05f12fa16144c585d3021602bc2c58925039a15ac0d681a3038a2e2c08680b71092133c003899300261a9418d8283060209d414880f115ae1ce43ee81370a1a186436184f309ee1044434801d069e14b42468b3f192a01641d84137870e059405e8958821b174c0d681cd039e017c4be85851316162c492810b171602bc0d18d99021a1f540bc85bb040204dc4b34165883a037456b845d149d04de0098993060209d41488b850582212406e873508aa118c20888ed003a0d3c0a68338821b032c436410b80be25f42c589250b0a262c2e981cd0ad606b40d1810d021621b208bc41110c9042e1818117132603042dd89670d56086c42480dd021604dc0098a6f0da61cf40b08791108a1dbc6e98958826f0c0c40b82e504fe10540af865f025a18542e58c7282170c0c08581370026043c10a811502ca06cc31882111889059608782150a6a0c0c1a782db177a0a2c0bc41378d420a0c18d82e914de345c16b41178d6a2642086c05f12fa162c49285851316174c0e6856b035a21b4181810d0b9a2642086c9930972045c0868012822f0a4436983030f22132c26d839111ca18a41088234821b25f417480710fa2271c53786d30f220e444b380c101ba2122056c62911c901c633e86a10bca1ab2030c4c909b2239202fc1cf039a15ac0d681c502ca0f141e882e30d56017c4c58591099e2494030821b0c26376a030c98b015e21b42b5819d0aa61634060836312b216c46d6405f85c605940d681cf039a15ac0d181c5068e018412680130ad6086c056805f12b219fc038855306c6274442484cf083a037422e8c4280e3086c176811680bf13b402f837f0eb1017e26383c50b760e4c066850d00e218c4323864511da14c429684910a06017c1fb40ad84360bb408b855080c3174c4c981ad039a01844e383b714dd01862e9899306360a0c1a3863f05c61a840b284a5078a06b429e8909039607240e6856b0e5e1de405782e9076e29bc39b87390e861f7453982d703fa042c0568061045217442f4820909fa1e242ca8399181a131c3da406180c2058443640ad8ba6264c17186a105060c6c0d6856b0ef202bc17482d7021629cc0fe83470c7e059425281cb039206a4056822900c2149c43440ad8d4224242b585d10bb217a42a887170c4a357c36180ad026e0432030c06110da0c0c265812c876f133c06e8c9e868f174c4c986d305c726444d9899102ca174c4c981cf039a06b40e2898b099e36f44ac82e309ee35341db8dad01ba1e1a171c4f5132105962b581ad034605941718c0b14d61522171c16513161644492856b068d05962e9899302ca1b4c0b2856b13220b8c4c581f118de181427442e382ca174c46c4165839e07340d681c5087225642d085910ad6133c49283f511ca0b8c0b289250ad635a42a78363099e02dc6d685b10d6626422d8c45d01ba107433f8c4285c715ac0d185c90a1a0e1c43680c11b5a037417143f586ea0fd42a945a18ad6262c60585a111ca13c4206865f042a21a42a783e50a5a14c428384a30412333a2d0c3c704e2104460644398ad606b40d18439131605d460585498a9e2a9c31485258b760e4c28644398b2205d449243b785820c144ef8cce870b1b7c4c543479b9e28f2171c45d15b509363bc80ae846716ec4b541c384f6013c49381c309ee0b346c9877f0f02288c3b58233122625fa119cad1193a039a0e1c5b30db226320c7c42909ee013c49382cd031e232c22080f116c612843c089cd18d21a7c3b5897f131a2b342d0404f859a063c46586970b6e298c34f884b009e115424980dd12b61ff427b8a750f0a1cfc53787a910dd063e1a3886e831b1864054c65d028a028e20c80a900fe))) (q (q (ReplayFast.packedGroup 6 0x10c60740c784760364019872b0dee15f415687df00f202c604b845680f301e41314037800202c4071847d018e1efc3e5872b006d031e00080e308ea02c406b80c70312135407d81a911dd03ee26a84810d1a1b5447840c7818e02c2071c0b10c7e038c4b4868d11e9038e156857d000206b40ae82610c7e035c0e2869701c603ac3df879f006e36541cc8d9f0fd60ebc12d817b135a006437e40eb80f6062201bc2ad0afa06b413089c70f3e34bc6ca849f0ac6278429d803702720e2c06c825b0d4d038e26a80e30352246c346836081c706b41568d9f04be0bec05740b181ae14f400082ad038a0a4434b80fb02ba09d407183990fd60e540bd80b109aa07c44b283af08fe154458684ff01d62baa058c0d704ea038c1cc84290afa06b400080fb02ba0ab448689690d1a11fc4ca811d0cce27c43d3873f15220a7c10c831501a61f7c6388409015e02c4528411d8d1a265423f898d121a0ab40ae80010fd605ec06b81ad0afa1a6c1de87bf11ce271c3cf81ab13c2323418a87df0a0e13fc057859f0aaa177c0d9811d06fa2a9c47d8b4684eb15f40d6800101ae03ec0ae82ad04ea2434410895b00f619ec3df82e3138e1e7c29d8d2f0356158c18a813904ae21bc0b08303069d09d600080d701f609d416381f105ca19ec0c442e5897215f4156869b05c61f0433789bf08620622163c15d01ae00040d6857d055a071434b8957124624141d7807b0fd61efc0bd89c70f3e27842a887df0b3d09d606b815d0a7a00040d6857d055a062c4ab896500f619ec24187bf138e1e7c3468c8d101613fc1de8b0d042e238a0c5c5f90b4e104432b89e90cbd05762be82ad0e461bcc3cf87c713e21a6a07dc47d08ea038c4ab80fb12b5038e0ae84d503e2038a0aec92712d226342d3837709da120453c84d317d1038e4b284811245035e000857d055a062c3df807b03120ab42be818b0f7e035c00080e302ba01ec13a845508fa11a416386790f260b944b28969056e174430085ea85cb15f429982e5131a0bbc26b886e85df11f449384110cf2115441385290a0e13fc4768215087e0d8c1b985410c5a2d0a172c5330cf215f426a852f06c628e42a081850ba22ae405742c792f625fc4a9891f12c21354163418b8002035c0ae879f16d2038c0d682ad0afa271c0d58315093e27c40c5821901cb039446f4275835a15f4156807b0d36199c699867913e2254c3d3811909aa1cfc4b08039152231c418d868d13010576071857d055a05746ff807b063234cc0bcc95314f626c42668b0c82bb11ec07181ad0afa0ab40e286970f7e1f2c3e089c70f3e1bdc39589bf1a5e06ac4f08d95093e2da42b1803301ba036429d853912f625fc09c8257047605e41c583990fbe05742ce80af0c0e023c32f8309158610620bcc757172e14fa0aec79f035a271c4f080d900662da44f886f70dfa14fc0ae82f881c71b840d6857d055a038c33c853316d2313c171879f023202bc3df86d502f2031e4b4868d018d05e623a8309114a20544a740e38afa0ab44bf80e3093e1e7c3df807b118a254a08cc79f0f7e1e9c39f80dd08d20a7c333869a81c7198c2be82ad0d2e038c4e387bf0d362384234817881c719c40d682ad0d2e0a7c06e89610d1a238206bc6db0002035c17381190dba0ab407187bf138e15f43cf81ab035a1f2c3958d2f11fa127c29d881113c203742b1813904ae0c541a7816110cd038e33b857d03be37fc07141198cee0004156853316d20b8c3cf84750f7e221c0c440d78cee15f415686db0d9e1b740c582e3093e1e9c3d0879f0e7e1efc0ef80e303be11a436d8de11446351405782750602077c23a81890dba0b9414180cd01ae033c05e832903660f4c0ac87650b320462172c2ad15220c541a7816100490b6e07a81d881c7038c4bd418b835a15f415686710a6625ec4c080e30f7e271c14f80dd02f31a344b041399b3e006c62e40e38d36090c234891f041e258203bc5a71b9100060d6857d055a071403b884b0cee05e442182db0d360b8c3df879f0ac60e1c1a38001107a038c41b838905ca20fa071c48d1b92169c17740018afa19dc156869b0f7e271c3388a91035a0c5429c853b0cde1f844198001106e29a41b740018afa19dc156869b0f8226fc21883890afa19dc156869b0f7e271c54881ad053e04e43e5872b097a130c2a5855b0e121c7c071800110460e6c52581db031608ec12e86c686df0ab433b869b0f7e271c338829f0f961cac3f0883307320dbc25e84c30a9620a43a981610716037c38a8bd700350dbe33b82ad0d361f044df8900868f01dc425857d0cee0ab416d869b05c61f044df866f14ce2b8441e42db80ee212c36e807710960b6c177c6db108d0b6e0bc884300ee212c16d82e58d1a1b3c42642db96a623bc28d883c82f301dc42586770afa14cc5b482e30f42288c6a286db0d9e02bc36e8847109a05e441e8b5308e2083c41b417984ea115434688ef08222cb40bc865b0ba2180c2a08bcb06c6131c21f41798d8a18cc476801c80ef073c03b89990d1a1b5c4264077860a01dc33d8679107a05e442140778afa0ab4182869b0f7e1f044e389bf14460b9403b884305de21344d88a7b0d1a174425c883f1b1202bc16d8d8710790bbe156861d077a211c41882fd0d6602bc2e88c8680ef186403b884d0c3a26cc4234077860a) (ReplayFast.packedGroup 6 0x2cfc0f080d30dd102e61608167090e104408b801d074a13fc10a870f15ca1cb418a85a70e66237a02cc00101920ab40d6800116d21e9c39580db0cf214cc17182c10066059c0c4847100b2248c49486cf0776249c18284ad11a5016615681ad00022da43d3872b01b600cc0b38041090e02e4295801d0822021c264805881b70b0434b863f1bca23e436a80af060a0fca05cc033008213fc2838b690f42288c00082c102ce0ab402c8087188e0854057870f0e5a3514050c3150e66239a043cb4f131901661608167013e0c14359831506a617445b88257163d010602082c100010106000803302ce02e42be81ad055a047c07a81db0082036c05080590c7e00040e28291010e055c08480ef02920d441a683090771055e02c86d5006600040d6857d055a124424c8189161624a2043c0b90afa06b4156811f01ea076c02080db0142016431f803300020714148808701de04242488189011629ea08fc0db014202e402c86d50c7e00cc00081ad0afa0ab40e2829112d605740ed8041010e03bc08484550922055c33d894e810f01f40438309023d055e0508033000206b42be82ad05c61a6c3df89c702ae2ca20aec001006602842be82ad0e46271c3cf81ab02af0c5404f40f5835a15f4156872302ba271c3cf85630886278206dc0b70001028602c86d5014218fc0198001038a0a444ca80db0582021c07a80b701dd03d6156857d035a000401980a112d203d4160816701720424064804112b6076c22d815c81eb124424c895b1616249a043c08706660ee40f240db800200cc02c80a102ce1b5406d89948173016436a80a10066000412b825f015e02e44ca816701b70b0431d40b9815e059c18482c106a5028636d80598066016405c8179055a15f40d6867701ea000416080a108aa126434d82e30f7e19c44e38a91062a27e440040a182ae0004160803300b202e40bc86770d560e5c0c580db000200cc0b381ad0afa0ab40e2869b05c61efc33889c7053e2a44069831502121ba4050870e8317059c20885a7022e146c00e83ad0962030411841799b2200020abc0010066059c02c815712f60b045b487a1169e288c31d86e282af00cc0008167055a15f40d680590cee02e407a82c102ae127c5b485630cd2247c24c8117097205e43e887d7138e1f0c4f084430d3505e633b81790d9e26020bcc4110ef61e3417381e916861ab20abc001055a15f433b879f0f7e036c34d40b980b200cc0008965017225845b487a11446351408ec1670582046662380ae817315f40d68001006602e44e382ad0f3e06ac18a816705820d4440082150d9e25ac06881190a12193444d815c817319dc15682910e461efc34d86cf017211540b382c10ef6047410a833d0a12160a08ec35103d20f7420b801d0a62196c69184b1036d04664f480d081f710442d3865e81af17d43048bde80b301644c689690002035c699897f0a660b8c06dc45b01b5035e019800112d20e5c0d6857d055a035c06dc0c901b5035e33d845b083a03d434d89270f82126420881170b4e26fc25c8b1680b301644b2803300020c14114897b0cf214cc171845b0a2d031e0f7885c80b301640d682ad01ae03ec2998b6905c61e9c39f821900020464063821711b5046622d8a8281f700cc00081ad0afa0ab44d986bb12c203d448f84990822280c298801d060a0b0411240d7806606b42be82ad0cce19ec33c89f103121e9c26a873f03e22a4410c831501c90166019805912d603ec01981ad0afa0ab407a892902320adc4ae80d708b626040ae818a823317442fc86010bd6260207dc67b0cf206244c085f9056d01660008059136203ec33d8a8281f7180405785f90ba200cc00081ad0afa0ab407a89cb123e2c3424c84c90a021d5207ac38915f2020a06bc6790a660b8c22d818880b300040198059129e19ec06385f310c5031e2e885f90c0217ac4b0405989220adc13585ef0bfe14045824033806611b45418000806700cc36e830517d900ce36e80330f7e1e7c02c89c7055a15f40d5831500021a5c16080b713be363401b86b30bf2235a02cc0330f7e1e7c5b48d97000100de1828a7b05820d341a587b302ae0f2c2ea4033800215f415686dd0d3619ec33c86e1006605e44bf4033806626cc11440338cf636ba00cc7b306a100060d6857d055a0a4400080d70066006423d815d006e37fc36e80eb0cce27c437086d70f4e1e9437b873f0ebe1fc4548829f00b2031c071c9690d1a2652063c9b312ca248c240830503de1f8a03bc9051366243202cc0d9035a012c6cf823b00b21f7c1ac8357073d01665cb8078806f0ab43df879f035a15f44e389e100023654019801908f6158c3e58d2f093e14ec0d586e1018d00ce0d6857d055a0374234811913c227c4562401981ae00042be82ad038a00dc33b86db0032077c03d869b00662d544ab820f129d00ce019868d072d00ce22a868d11de01dc4b24019800200dc36d80d7035a15f415681c50f7e1f2c4e3879f0e5634bc4f08d95093e158c0d5803301b214ec1c381390476031c22a847d01ea0e2c0ec87530eae05ec001853f0032060c04780af00b2038c08e8377190203ea08ec8ef0d1a1b3c47840fb86ee13b403b87f317bd038e23a845516aa255c20885a70769031e156857d035a1cac01981390476036437b80c707161d4c3ab80030a7e)) (q (ReplayFast.packedGroup 6 0x2de1578df081630b0c604823b01622df468782c3181208ec57e80b1858602c434387fd016e055c0c4846f18121b4c36c809703020464376814f044a1a241d389691196224427b841d01ba2ea2085c6d9012d02c60ab816f0a7a1ff405b80f10586302411d86870216128405882f5044a1b4c5f7416f85861a243438181021607cc4618c35180202c444441579ace042e6048c7e815f232c057884a81cf216c3a28828816f1a0c03640af92d22f84493409986d2012c239867f0e4a1ca44df8a23085a1eac3888a3517a2305c2618afb0e2901b61618c0902ae0a4463f80b100da02640b3816f069a0f041a981b703d205341d4406d858602bc604823b114a01b43da4099815e0b0c04c86ed181231fc01487fd047602dc3ed8092816f302411886b513a6108426483e881330b0c60480af18fe02c40bd80b7030214cc3fe868702ae08ec29e869704020bd4372822504ca042c036801301ce1a9414181890d0209ac04c883f061e2212135c837123621f4155841d1a0d02be1618c090476125c63f80290e32302463f80b102f6060424781890936125c0ab8687016e02bc41f888504370aac32841d58da200f20abc2c301ef1a2403a40e7891e1ed205bc2c3181208ec34380e711fe125c0c086ed0d3e1a242b585ab0ffa230c4b0888912f631fc0d6817b00521ee405e80b70312210c22e82ab01ba37ec385872301ee23440ea40e78d0e0b0c073815712c2222448f82010d12210c2dc88c28403126c0b3820105e9055e16181f2815f0b0c0578d9d01cf3024058863903060d4c4768af304a207b204cc18919ca1ddc4e18c0919462f6c07380930ba205ec372811901322002057c2c3181208ec57e86891812062416181f318fe05ec0c0857f17c2230c299868106d22ec204bc4290036262c3fe898d10d632a4214801b13160b0c4358689118e025c4bd8681149217440ab815d111a206448282ab0d0e06044b2829518fa362202cc059015d035e06b80ae836706cc057410b821602ba036c06d015d04a610d812882a7086c0a9406b80d602ba133c267015d099613980ae84c70bf40574099813202ba12dc21b077105be0b780ae83d707ac05742418ee602ba11dcb85015d08de10d853684631604057422f84361852114c21b1389089650d80ae8443317c057421f979a02ba107c765015d082e10d83fa840f291c05741c7838e02ba102cc4b015d080e31d80ae8403312405741f38e2602ba0f4c559015d076e10d8afe8383082c05741b7951a02ba032c065015d06ae10280ae8353080405741a184ca02ba0cdc5f7015d064e10d861080d301a4057418b840e02ba0c1c26f015d05f610d81a080df086c037413b8c1602ba09cc237015d04ce2f880ae81fb180405740c7833602ba058c193015d024e4c6803d01261b4c4c7409786062e02049c01b0d06262a01ec01b13161a0c01e88c700361a244c5403d8036262c4ab867f1b22211c049801310d60b0c4e0817b05da057444682ab05ee0a9c01e897b0bc2095c57781808127057414882c305a621ac0b08303054e0d341238b3f05022e146bf408787121df43cf8d930d7a158a03cc9bf1a41006e6cd8957003626341828087012625ec04b8079118d025e4bd815d111a241440c8043141a02ba049c15d111a241440c8093118e010c04b40938a66057444682b10afa01ec3e08a23060a19ec1f8817b0125021e4ab8087083a305204bc15710d5021e0ae888d12ae006c4c6808716b6057444682b100f61f0433d8475137e26ec53d40938a86174435940878036263418285bd131e1b5c0638a7a807f011c5f3401b8036231c2cd89570036231c0ae888d056215f403d87c1144600fc6a2897b18c601e615989df1b5100fe057801b118e07cc435401b92ae057444682b108ea241440c80870afa06b4000807b0f7e1f2c4e386f70e56010c00d804b1b3e08f4058807901b204cc0f0401b903224140ae888d00860ac40d6857d00f61efc4e38d2f0f961cac37b879f000211d401f8a9116520a84142856101ba03641c581390ea608f400d8002807f2064482815d111a010c15881ad0afa01ec3df89c70f961cac37b879f0efa000423a824100e6036400d803f008e303c0ed401b81fa006c04b807880e706b4697829f050a04ec60d800280870ac40d6857d00f61efc4e38d2f0f961cac37b879f0efa000423a867b02f201cc0ec80931832010c01f81e1053e2dec09d4073835a34bc0c1817d00061d4c0398b290542158406e838a80e705f40d68d2f0306000c120813b053e036421e825d00e504ee120874b0ea619c4141856107162d8c360813b064105e60d6804b0fd61f7c6cf89eb0306078412e82590dce04cc26240878d5616f404341378f961bdc3df877d01ba21645818285050e0e343a981370086000a0aec86b06060afc2e3415786162c545b88a48823f07040414109840602ba07ac3c3086503a611780ae81b7187400040b984be097451640598d9a1414284855900660c1c23c40338aca20a2000c0410d1a0002005c2e90d460a0c0d68a910e6e1cec3a187d30de60b543568221043e0752000c001055a002c4e387bf19e1002e020803300020ab434b80590172036c47c86d50016238206dc97b0452021a05cc2c102ce121c0e280b901b609fc10a80e90dd1036e1608167038a0a44387872d062a) (ReplayFast.packedGroup 6 0x1f5c2df8467071203743be879f0f2e2e84226844b0a82069c27c842506cd013e21f879507060f14206844709f614c2022c0070032013c34f8485008a02c42f2868903022f6c3c980750efa12cc5f8888510c609ec18182a6808b013c0c086890d3e121421487fd00320e6400186830d2e01d402281f501ce0aac30b8c0d0a6a0c0c0098c7f0a9a088a022c01907320174433804511110176489884f060602ec6a98c7e809f006400185a50b660f8402788890d0e07d43c78866809f00641b483e10b6615ac239800701621a1c2f28bdb0f261e6c3be875f009e22144278bf10f1e026a027c04b09660e7c03a83890f1e218a024c00705ce018c4008095006304140b484ac80331ff400c87690da6001a00cc0070d0624a4369868710b6006448f83030176032c4ef87a2803314f442d81610032029c24784d70a6210fc3ca85668033060429986970c7e216c29a801302c2001c34189290d42267400183030f1e2004273803b062a0a0c13540078d06001c3b48019124e1a1c42d81610616137458a88011a3e1eec5224019800e1da4001804918d21a7c1f0803111221a1c00c40318c7e012434f83e118d200c429e80070ed2000c0e786890d0e0af4086805d08e6013c442821b117d01760bd8a1c809318fc003848f021a12143b4800300921a2402e80af0301017600380310d12000c0e7818100ea02c40c2821a80930604003804900ba1084427405d800e18fc247810d090a1154018827b009e218c18582a6809f10741828ab0809321bc448804582c20c0c2734031800e1da40018683030200c42d286890d0e1a7c24782a5009d00c631f805d12fd001e31f80450092001c018805d90ce0c2c58a8057961a1aca018c1810d06169415281f118de17e434f830b0a9e381412440078c7e012408680070302000c425890d08de1a2434388cb12d2037427b81c314ea22443c282ab00610126022818100061a1c024897f0b4a1a2434f8493009f02bc489889080931a1c02281810006013c02480570d3e1bb434485a50449015e022863f14c2015c5ec832c80af124c022804f009218fc34381810006133421b8b0d0d121a742a782248093222410081f10bf23702022c04500ae0124053804f14c2213a027c18100061a0c2d98c6904f61a242498a6109be028c0dc816b0d2501260c085330d0e01240228007112225a42d9827b0d12013c27b88cb124e15c40c68c7680af0124022800700ae22440c78da480af10a40018181060a015c6348689074e1a1c25040578c7e01141828d5880a326845b1404980060122022c003008a012611f884a808b1a1c0c080b1008a001c34b8049014e03dc34085730a660aac028853500261a946b1831b05061cdc35488b50e36288c1ac838b083e2ebc2ae875280a30aac3f2885710c60a5427b8c38809310a41ec885b09261bb2022c003073206043438045019a1a240734045816206140c080a7043603da00cc689015d001e34180058ff62652001c0030b4a1a0c31f8435059e0d7408681810d121a7c152845509361ff430b8c0d0bda00140038215025e006444888cb1b4a249c410890d17d215fc0d684f7071212946c987810eba1dac02485630ac2188c31086630a7e1b1c25f83650089006600185a5059e1a7c688849a800f000c16785a506ba10d434181810c2e30343fe869f09360a943448687000e106403f807d02c600642878339095a14d416c84eb096e1b4c64b40078d06000c2d28435059e060434f849b06ba0a940dc815b0279001613d80a3037219743d981070f89000e34180050522000c16885b3086a31a413d80070302126c00c87b304f604040dc805108320f1c2178144800f000c634849b04f610d42d982d1000a0a440038351020e06ec3e280a8800f000c634849b04f610d42d982d1000a0a4412a80a90301000e21a80050d061a5c31f80070006017400980571a22249c6d28891132a0c6c061823b0301018e17480b080bb0b3c176806303ae09fc08240038192001416781810d0e001c341863f021a11ac02e8981123e204447e888912c215fc0d684f7071212246c987810eba1dac02485610ac6198c29d85390c4601b460880e101be145429f8003097e0dac022406d860a02c4355809501ca00e411b821680bb001c0c0863f021a1a1c341805d110a224c137887c80bb18fc08689d501621a1c0d78180800f126c00282910d060b3c0b3869f07c2052c38783530192001c20b8b3f003a14c429a82f3096226bc277842f07bd001e167849b0d3e052c38781670292001414886e9000e1a1c0774007800e017468140058d0618fc002849b086a0b3c634869f07c2052c38783150186092c1f788c3116e21d4036868703e622fa125c005093610d4167816718d21a7c0a5870f02921a0c20b801d0a6212c43438510829301f40a486e88297059c10a865502960072002c1810d0618fc1258435000a233446188b710ea31a424a848b021a22fc137c4f71bb900163418697000a077444986d3060a2242031c34d00c6075a125c4350ffa1a2434388c3116e22fc2ed823b88be092a02bc057130106be0c28abb1a51069e0d781a710e908a61148c56844b07d448f42018b4a16cc44441f592c2368442141f3830a2aea080c10103e900661678018837306e41a841b782ba22320b7c8b3032a00ea0abc5a91a11)))) (q (q (q (ReplayFast.packedGroup 6 0x21bc00c8867010e21b404680250f82288c6a2804c806f008c04d4019810e21b401b886f0d9e21c43478019109e029c051808710da00dc43786db10d61b3c43886dd0046214c2de80010d1a18640688a8301f6039a00cc0a3010e21b401b886f0db621ac36788710dba19dc046827b0b520ffc454804900ce216c20b868d10520f744318019023e214a053c0a3010e21b401b886f0db621ac36788710dba023401287bf014e213c13d83ff04d21924024885b1052214c346880f10c5028e051808710da00dc43786db10d61b3c43886dd004621842fd885f098e14041d08770814f021c436803710de1b6c43586cf10e21b740538853065e0acc40040a7810e21b401b886f0db621ac36788710dba008c43082910b7a029c346851b01cd029e011867281470234043886d006e21bc36d886b0d9e21c434788530d1a218c33b85ed0046218418b885b0b7a047c5418828806300c4400408d80462184043886d014621c4064808d1051028e051886f010e1b3c43640a380462184154808710da0c1409f884f01920ac4414404d8b36028c4294023804601342cd88528147021c43685bd01450136043886d00460134051c87106e216ec431404d8b7a008e043886d004621bc367802310de021c43688710dba008c437808710da1b6c435804d181209043728829014600943df877d014e20041a782b311da214c006863309e6141402c8bb710c5029e043886d004a1efc4e3831506520f74197885502d2214c141811915220afc427404d804621bc043886d10ae1f940268829014600943df868f10a6010c42788b910aa1a8c14181b518d5028e043886d011b0abc3478852809b008c437808710da1b6c435867b079a0b040b388550d1e1a8c429828301460ab434c884f009a09ec433870f07ba023420b85b50252216c2438863083a0a4a051c3cd10aa0b0434788530506008c43786a305d2059c3bd808710da00943df89c70146219c026884f00022a4430c831501a21c3a051c7c10fa6288c3df867b0ade14cc2f285410f5a10ac3564023804600de043886d060a26cc35a81ef13a621ac42f86e10991008e01b82f3004621ac433808710da00e410b89d304c617442f7885f166e132411b846d05520afc643884e806f00dc42780a3004621ac043886d060a192436b80b4814729ec043886d006e214c2f380250f82288c433884f136217443578a7702f62afa01bc02310d61aac043886d006e1154236847508b611c4414886310b6045c34a84110992214c1d287b1000208542f787d8806f2154043886d014621c43478853035a0ab414180250f7e271c548829f062a1a340198037013d028e42a802310d6021c436867b08520ef4429806d038a0c141f881dd0451008e433808710da028c427802310aa03d4059882910a60abc01287c11446029c043886d0c6e29da053c84f10aa05ec15f8d408147219c299808710da15bc33d87e50146214c0d682ad189e00943df87cb0f821e7c39589bf14463554053817f0c4e29ec2e8813b033612e45ed885f06b613242368430814f0004156864314ed028e043886d0d1e2a12043c00310d61a0c43886d9010d025602582ab15f605e2043c09510de021c04dc51314f5021e161809510de1a0c438868710c6000c43581810c3a021c42785790136126c0b3869f0d12214c0d680a310ce16ac42d8d271b160e7420140a38d0218dc4e580b081370b0c34188710d0e0604043884f000621ac414868910a6039c1558033035a125c6fd869f0e4616ac0588de510cd0256001844510d5021e1668181010e219c001886b0046215404d80a30bba1ff447f885b0d0e218c56687a114462f6c04a88608147060c132409b8ffa000c6a340958f7a04fa043c00310d6065c34188710db2008616685ad11fe060434489cd091e2b4c4d68009004101b607e862680c70afc103404987ce18f2002c00313261fec4ca86dd10e2000c4c987fb132a0014186889303be1f2c37b87c1130216241588677122220943c788cd019a2574024839906d210b402584c316aa017651189bf0f562bec3904005958e21c402e887107320012022c5310a5a085428384a2805714c429684ff0945001621487fb000a053c18683030f1e224c23b88cd008a05d41f380630bf617b414589ad0056054a031c28b0d09017618688930f1e0124466404f8b120ac425a81ad030d0016001804f000a1b744c9404f90e203340018993061a224c31f895d08ea200c4ca81df0f961bdc438878f119a115c024c161008a000c4c9863f100626540ef84750562244441281370465011600189930c7e200c4ca81df0f7e271c1588911104a010c16e820505fe23a200fc40d0d6d006613d85a90572007c0f240038586000a003c0af1121000e34387fd000e1b4c022800300ba20ac00387fd0d4200641cc86830092018c41e848f03021a7c2d28843009e14cc25c82450161018e022800300ba20ac41f80070ffa00640c0806310861694344882f00da0d8c6bd855280db06b42bf841d08b219fc043861a80c7368c344882e80bb000c05f80458ffa001c3698019000601140538687091e0604344869f0b4a01740fa820080bb0114053868300320e64343848f0d3e169402784d3098e12e42b58c690d12060402487fd000e02c4299867d0d4217941bc807110ea2f0c3f488850fa2) (ReplayFast.packedGroup 6 0x2644464897d0cfa048a13bc02904ee01240c442778c7e09dc152810102d50a963678101020d09de14a800304ee31646a5897c84ef10a4001813d05260a5406885d1017e0a9434d86cf0f8209dc4bf42a588520a4c14a85d10972000c4be892517b60da437a4293800618fc149860f02910a5602485bb010e019c046429396aa11c441b40f3800618fc0794271857e09c2143c087069d09d61498287057e0acc2e4861907d6000c08088e5175609d45e142938b920fac05f810117d10a1e32381f68503302409442778fee249a13ac0010d9e077a139c8910002232a068c0d1055209c613d81f7808207da137c207040a0212136c5b5082227fa0fbc08706a5016e32e81f7082e016a135c0a3079d03b634a80ec84d307c400240d180520342132c22b0cb9034600182a904c62124068803300e9098e0018263111e0676068819c84c7000c15882ab006623220cec2b1006621d208cc0d11a1a20ba033c0ab025200c40c485d1097202fc001863f007601041a9811904f600a4038806701a226444b381170d422c8a068c2ad055e20aa055c18901a20bb413183d1042233e431a88ed064e105c11480ab0039034616082bf05660aa4043806787d602fc001810100ce04cc12a4071800618fc5a9896708ba0522033c3eb097202fc001863f020200ec12a85ed01a226444be801312ce045c0a4807106360a0c03340d18d9e0674425889111ce25a42c480d1139e01ea091c9910026002c447407f80fe01f4119878281570b0400184a30a42148c17682630b9233e431a8dc70682048c32e83ab0155098e1f580bf0006040412ac8e50d9e2fa211bc6d3132103ce484881d12fa249444780f30291045e08b899080a7014c046423586d2061437840e584da0392029c053046a02fc00182370dae239211bc5ff046d092e04e8418846f016411b86b8849315a43f3405587660eb402a841a84831864002413188e6012c0988aa283cf187c0f34073835a1c8c39489c70efa1e7c38882a100e62782096c13304cd0036096800c847f136c006406580ca0032034c06900190486090800c824b04940064127824e00320afc15f001908f6271800c84770bc4006423989c2003211bc4e50019045608a800c8247048c006411182220032087c10f0019044e089800c84671aec19c422b8d761012114c6bb0a2100163668004844b14240024223866a001210dc3370009081e1998004840b0cc400242038c5e0012100c329000907d6197800483e71b2400241f18c6600120f2c62b0009077e24e800483bb1b2c00241d78d1a00120e9c68f00090256239809481330aac04c41d183a2074a048cbb50121072e2c9823881e71a0407941c38afe1f7a01ac03508a506ee17982368373000c42241b588de2e7a05bc469016d02e611e80b8835f19e41eb41ab80060bd20d3c2ab0fd5063e1588318831b0574381417d87ce09c20bdc0b1171505e60018c1e820f14f408341778b4e1db20bac2ed158105ae0018c0a81af059406b4163978e2efa0b0c00314b90436567810c82b711a406e840e82ab02fc00d4151924a000c491414f903a000c40c414b8a0200120a4c8490006211a0a2c909000624120a0c0b112b104fe2828004827b353c5ce406b9316302435586df11f201ac101413782aa0032097c48309fe0072094c2b30b4610ec400411f85da33e208bc2e9002504365578003124a162c4be4107961a325c4c641018996003207ec4d1001903ee0e5800c80630bb401840f7806e2d5207ac791001903be01b818881cf06ac2e740e58c62196206fc0030cbe196c2ce863081a711d43c540d186360ad2066c56f0afa2222065c1851735030e13d83fe817f29ec05f84c90d561ec2060c56f0cf22c4205fc5ef0d6202ee26e800c816b000c0db40b38d9e223a054c6dd1121029e44880190dba223a00cc7fd000606dc00c86d1112100660148019006e1d4400181b70db2108200cc0a70032026c6a94019814e006405840a7810e31fa051c0cb0019026e05d800c80a7014c006408d8b7a0012043c3030019019e37c87d08093135c006400580523764426800511e62ad4024405986220032026c48d04ee2012024c84d001a00146ec869711ae1082020c161001900de066800c80671e3c006402981820032011c84b12d23714473400d810e21b4006886b0bc6008c430800d10d6021c43683050281009647681b2803300a40be400d8032021c436855f010e21b400686dd0033008c430886f046a08ac53d400d810e21b404680250f7e271c01188610d1e214c01b884f001a0c54194833107ba21544768283053a034c00c868d0065006624882cb1035003601b884f04f6021c436868f10a6023401287bf0efa008c43087af1052003427985010a0a218c0198469089a006469385bc8033123420882c502ee170a006c01910ce021c436808d004a1efc3cf802310c2003436688ed0c321274565868d10c6349c24683f8806f0064433808710da023401287c1144600dc43780410dca09fc10a8d4507ba142424e86cc808301240208854809300dc437801910ce021c436808d004a1f04511832905da16f41a78d4511da04243ba4041810e21b43478853011a00943df89c700460a0c024804d0d1a16f402081ad0c322a0c02c829e809b1a3c429808710da023401287bf138e0c540a84049806e)) (q (ReplayFast.packedGroup 6 0x9a4009811705061a8c257871d062a077c045834e84d3021c100826905c10ade0c482ab0d02313c04642a1855607fa09ec037027a02c40e988c8827b02c44c882950312065400982830d46075c44782ab027a014c4b3841d01ba1c7404641958402065214ac0b1193d07960f286568337066c5e1405f854219c402f82888033006444742858052073a111cc870119073e0e7884a84370b3447f4067882215a412480671101085e1a981eb869a081c0f441cb844a07a202bcaa900ad071e241822880a7071c4bf83050d6a071c4bf8053017506ee05d8a7a834300e40dd8216824f07ac21d81a080a7072c4be80530dc225ea029c1271186071c4bf806d05f2014c0e5897d11fa20440148cc9108633cc0218888824f071c4bf83050b46049c35a40b3816614c20ecc1dd0a59071e6ab81cb12fa1b740e5897d04360afc0ec8889038e1b3c11141c796b60d0436781c683b3072c4be86cf050a086c0ec834306820c5415f88890566230c0e5897d0cee080413788df050602dc4b0813f052a25ec1368417056b14b4033865a852b072c36d897c850b072c36e897c8443302414241d983b2072c4be821b0566230c15f88890dba1b3c136808700820014110834e850f04fc002428580820d3a13ac34f0a3e196a136c6190002077a134c10f008205ca127c00505be093c0464195810e04240ca81e9010a057c1a74245800a075c1df41d9839607644be4241902e043c042421b810e086a11ac2af08d2037434d89cf053d089e18a844d191613cc1204221839625f4112822084472d6c2be81c703be022a10dc1cb12fa1b7410d41a186960d340d088ec8437086c020834c8437072c4be821b04de081c0b48353044308540ec421b83961b3c4be420f82d22e9a0ecc6db12f5072e0e581d912fd0816020808706990766001844512f5072e18281cb0d690666020809b0a5a066400641cb8176000c081897a838f07142b58acf019a10440ef865c832b086c0ca4109844604220cac195021e0b820b1c56b016d03662c9823481ab012c06a80d901ba0abc0ec81cb06da1bfa099c0890aed04a602582b1184a1c9c485410982120b7a08fc6d70119041e17680cb944236e2034c16300ca01a4082820f0ff2044c40b40c389a629fa059c089003a196c258822903b902ae01480bf00062644425819d016602fc0018991109606740558891124e032c06140b3817e02cc061c04912b502ce05f8003132202ac4868821011202cc24c884b01862244068c0430066232a059c4110156022406180bf1122061400189910ade19e405980330cb6232c12b8215035a0e94336845b12d102ce05f8003132218640198272815702ac31480fa815702fc024895b0006264433c808909720924493858708e20da44f9869a814b1964044c0bf00ce34ac03380bf0092256c08082210c7e041c4bf83eb17d21724052826d1122022406885d108ea321c14a40a5817e0404033863f020e022406885d109720124055406780161b3c044400b84ea0054005806701170014112821480cf00540058067050d00561f5808b0bda04040eb8b05011a022c2f683eb0202291405f8be9011202cc33d827502ca034420e8015044e0ba427980a514d902ce1f5808b0bda0404024887a802b022433b808b01a2174425c80830f821f4c35680150d460804536408b811601244a980b30112034425c81d7106a2582059c0b30111022e044808b01673164046408b8112034402480b303ae246c0458918816702fc04480491a6602cc238818881670224068869b0f8202cc1b481888167174425c82c9031102ae699892712fe256c2c3847106d20b2455e40a584020012044c0a5000604040b5897d07d623940bc80bf132212e40448295124a14cc0598013022e1a8c12280aa8167080408f40ab800609c444740a584ee022605f80031322034413a8295001609b400a888f12fa00cc46481ad020205e467f8041010e2f5a033c51904d223b200ac5ed01a20fac2e884b9017e000c13a8295002a09dc00284f30962146409f822511ca2fa45228b05042a19dc1138083069e19ac3e082e719b5005614a82750bda05941f5826d009206240018101010e23941e4801501122f0c09488010f9e1d3c1aa82c100862f2a005c049082209d400585a70cba09fc10a80a5067a09bc0a6801d0906019a005c27504da0a54001803300160334447857312f9002e13a826d015602cc18a800b0dca07da091c84b1322232c47384750779002e0188049031209d4136829501a202fc11780870052002c15340b3817e000c04380b3040e09bc10a888a81570124001813d062a062413a826d052a03442e882b305820d041a1833b015608041378205011e048c415888f10f221d443b888900f60a0c29987bf0f82271c5118deb0361048e16082b3052a034405f812302020a9a091c27505820acc024818904da0a5406883eb017e002c0998101002a019414581c68017000c09e84b90c7e048c01d800b119e20c43fa804281570b041598049000604f413a826d08220a5406885d1017e18fc05580b3025e0a9c367803b121205240bc897d035a272c58f8d450c4609743c9879d138e1cac14d82a1030e0a1421e42a78ba2000c425899112fe08844658d33190e06146c481ad0f261e744e3872b05b60a82059c0b311210a9614180b68247) (ReplayFast.packedGroup 6 0x30c0e980cd027a02e437280d31812013c005805300f20d3c09b815f010a02c41458bbd024a06a40744079862a065400982830d4602c440e8bbd02da0234155867d035a2a4468287370e7601e43d5876b06b5056e069802f0162002c2378dbe827b002c02786dd02e1029e15f80a681a7002c027802f0dba0a5203cc36900f1030e60486e5027902e602985730119013e017800b00a602e4069815b01860a440ca88e70162264446580ef0506063c3e4875f0f961cac37b87bf0f3e271c3e082b108f61624486882102c62164027808c82c71eac54b8369036a012c0bf8afb080e10f41fe415b817234aa069c0b902b6224205cc02f001602e437080d2817300bc0588c0904622cf435a402f805e0232054c99100062632017c00b00a600a40178163015202e436e813b8dc2263205cc0870c7e074c01d86dd035a000415681850ade19e4410884b08f6063c643866d0f7e175c12b89c7017204ec5f588e68153002c0b1802f02b602a20b1c053001600a4017816302e205a412f81d3056e06b40c382ab19fe37b20c3c8491a22212a0b8c01902b7021c15f815b04f21e6413781370699058e01780290016014c31f80030292264433e85e5032635143c9879d0e56271c2b981850c7e053c0a281d3019a0aac0d68aef007e34bc0c382570276004c0b886e702c5064e00c82bf04f6056a0b1c2830df606c20adc087027b0d2c0ad8352805f00a400580531362174409e8679005e058c6c48a230f82063c14c416380a6002c014813d005e1b840db402f8cf2074c4d885d114f617bc0178d8914461f040c7882f196e0ab46bc8c86805f26c42f7830513a629ec07e8bc3057e09ec017834b02b7057c137413d83a600a40058053027a058c0ad41698ffa262a0b1c30514f61aac11e812d03121a0404b82b702c30aac627415b80320c144e989b1025a064c679809b04d504f63fe88488277080411d834f05c2057c16f8245048208340ed412d8d661ad407e8160821304ec0cd40d3978e1acc35a80fd16e103364648003118d022e107826f069a022c00285190d6902ce62a8966801706ec005408b869a0d2c0ac83ca8017002c045820480170afc005408b8016081c3cc8065857e07da005c053027a022c00580b303a6224403288ca816702cc045813d00162244029890d104213cc09f8969016e030e0e988ca816f162433c82b108d21a6c3e08a2318421efc3be818501ba1f340ad844d089206940d6866f08462ebc2a3855d06ce19d2059c1d3011604f4005889100a6162433c88cb003a019603280050c3209cc04640658b1219e418a820111ce0a0c05b80e2803b232c44882b109e6089409f81e912d211a406e869b0f7e271c3be899b062a0882005c08b027a002c032801d03a621d200ec0530bca19e415780d301c202cc00281f103be23b40668087069e1934296801d0972115434d87c10fa6030c18988768167081c10a80b281c31b6c0db40d3855e179433c84f3044a04fc442846901ba1b6c0db821500ce034c34d80c30f7e1f0443b877d14461f4c17486a316c6112435688830cde12e42a0808706c60d3c28e843e81a715bc04640c38db609a40db4067844a085409f8885062a080413781dd10ee105c32e828302c5019609e808b0016074c02980650db60ac42f28067000a066447680c303be321c22a83f901ed030e02986db00ca019c00286190bca19e446389cb0119019e02986db05621794279813f01c2030c06982b10bca09b411182b1030a179433c845508d211d407b88db1012019c14182e90d4614cc6a281ad15de0de43c9825d138e1d245488d2f0952109c37d40c380a61b6c279813f01c20ac42f280c301a722fc23482228187089410a814b027e014c03282b10bca09b40468c8705da042422a846901ee034c13a85cb01862c12070c2b10b1219e4463896508d2037434d87bf0f821df451184490cde0a22032c6db0562179418a81f5040e09bc0b481f301c2321c032841703be085415a4065830a16242f282b10c9619e446380b712ca006c23f80490689002e045813d00161b6c0db86e500ca0884059c0530cf21a5c18a820103ea09bc43b887502d2105c141852d003a0ad404481df0cbe03342ce80b709062212032c6db036e1b94110814b044a09bc0ee8417039a04b45e1400b827a072c0e9800b00ca001430c819911da02cc37288c7000202320ccc61903e2080c00088c680cb08940f4822080170804103826f181200dc032803b003609b420b8267001606620e5c6db0279038622a883901ed022e045802903a620ba059cc09069d022e14285c5039604f405980290082021c1a786db108e09b404540b38082014c0c28589055a179433c83150402081c137808f005220cc3f088310db60a0c17486a3108e09b420b8215056a13cc09f883f0166115434d87bf0f82271c3a0877d14460aec54b829d05ae1f341ea80e109561c020e5c1cb039e30240b382c1042d07ae09f883e839704f402080371812072c39881eb03ed072e604804103960d3c37282b98db6006a0e5c041040e09bc0f481f705821b6c00d826d082e073409682b502962f2a084c2ed05bd00966048201021223b4012834f0396093a09ec037027a074c15bc0750586232209ec13d0082014c04381890d021ff444789910052212415581d712ce037420e82b71316))) (q (q (ReplayFast.packedGroup 6 0x35a400540bd9a12002a05dccdd001502e66a9800a816f082400540b3935a002a056c59f001502ae116800a813f0f6c005409993be002a04bca8f00150256489800a812313c4005408f9582002a03cc553001501d60cf800a80e30644005406d8b4e002a035c37b001501a62a7800a80cb155400540638aae002a030c24d001501760b2800a80a716a4005404f832e002a023c375001500e61bb800a806b16ac00540238a7a002a008c3e30495003e03a82bf10e9002e00580110dae003a008c0110162003c008800b0046264436c806d1315008e00786d30015003e0088023006e050400880b1004600d44478011001e060c15481f6806b008c007802910920aac01a400f805200440588023001e00d646480350046004414082b300d5003e011801102f6008c424800b00820044009831b050600e4023808902f2003c208852d025e02ca007c0230072004402381790112003c01a803700820a4c0158401009d011e0118013001e002c00880530dca011c20880910cbe1e9c2b4873f1ac5011e01b80230082004460486e5069e003c0e28291006a0a4c02784010cb6197c023859d047e04040564047806e002c015852d008e0534114404f90922494025805306d204340e2881d121203cc1d184c30ec21d6c37b805c808f002c00886e50a5a037c28382328073002c01a803703a9003e0118041002230244478183001d00d60088023016230244c8823100c21ad2011c0370312018c011801118120aa4156812700e9008e03c802300ca00dc0aa402380460194008811d1319008e03280410022302402980630b1219e401b81cf08ea03ac3df87c1138e288c3d58155121a263401186e505a600e40348221009e05bc18a808f0dde19c410f818b17dd008e02980630b12073c23a8037001603ac3e4875f0f821eac3df89c700ca01040088c090cf21a5c48688e7131a1b9411085a3062a00ec0918023006a118415283910ea6011c1c78b5f00e1019636a800a807301046048323038203ec1598039069201a40f4810f0019018e00586cf0022018c448818300c9018e05d80628123104432d865f0c322da42b44071924e01c427a84d904622912038cc09124e13d44ee86b880c7302427a86b900c60422027c105036500fe15882ad105d0046008800b0daa00fa01cc0bb007100fe008800b0da201c4027803f0d12232a01fc03f0375013e038803f0022024412f8053030a071402785dd005206ac0e7848f055606240ff80948123002c00886d10032002c03882c3009e0044029803f0d0e00a40c081cf0a6615b404b848f01221a2405e82bd0196033c083828d12d2232c17387f900262b341c480dd05060c6c3d382a30e8e068c0fc8660812f014c0088071007e060401481cf0d0e062404b8641037625a204bc03f009e02560dd89268123249c67980bd019e1e8a038c0370022002c36889591322024409580710b362322038c01104be014c027892500161b640c281c50bba18fc148807105422122038c2c100e2068404f409180a6013c49289590022002c2ee861d17b61e4c3cf8acd12ce04ac5b68695119101c618281670582027c1a9825b048e08ca02fc23f020204841098254809f004402786d10015013e01b803f0022014c027821b0376256c448868100520b0c3448181039e058403a404f807e01360dd8990807f004436c800a802300fc008804f006e00f201fc097000636fc029804f0022013402f815101e210a4149807106d2053c0a280030bca00cc020827104c6033400c8185021a012c2a2809912161e4c3ce879b007e09643be86f70ebe0e8c5af8401012211045b184a303c50246098870680e3053c0a285e50ae22f6c3c9879d006609c44e386f70e56033404a801880bf004400586cf009e000c02f80f512b1017e0278411009a03c400180110016014c0198041010e0334138801904c602ac2b485bb12ce01c406e80b70dd613cc5b187850efe1bdc39f8a230122017c14e4091863a0c7c04840b7809e000c00886ab026608fc08080ad049102ae0298185009e104400885e50cfa1aac00589cb15de186412b865b069e0ad4044822f029a071c298409780f20042026c011009a01e6367800a809b000c64f4011809e01e4008801b118a2632008c07900a6013c05f809701e202e40558891033a030c0c48011009a03dc49380d100a6162433c869b0f921d7c3e5872b0dee04a412e804b030a243406a80f88023013c061818900a602fc05c8891030a025c0788079033a02ac33c86970a66004407b89270b3a03040d781290ba20d8c12b86590a5e18640fd89688023013c0618189012e03c403c80b9033a02fc44880530156104424688270a5205644768215016e232c159832b0f6a004407681bc816f13cc029858901e202fc486882100160a4400080b70c3225a432d84ff0d7e0a9a061c07900a6013c05f80b91122025c078819d08ea030c06c89268187030c04b807900a6013c05f80b9112202ac4868821082216ec2b486eb12d213cc05b80d18b36232a061c04f017e02e44488079012e243441080d08173013c1384097809e0a1203cc0a90376013e02786d70015013e02780790d5600dc0494079812e03ba027c00b0da602a4182812c805f374c4b3400b801600bc36e804e805f00bc02786df001500be01780b11b7e00bc058898b02b6) (ReplayFast.packedGroup 6 0xc606a80ed01f1003600480030056002c00680a901da0634343898a8057231c07688ca801b000c00680330dae00ac00dc98d00ae006a015c0090006073c0768821121a009e02180ee8027002c49380ed12450036004800b036e03b44938891109615ec0278107057e014c08480ab04f60abc47381a3001a086465589c712d21efc07586d708fe016c052879480071b44014803d0da61aac00586cf02a203340a48027000600ac00940038012002c0018687031900ae0048149001605445f086ab006e024c001803112ce0a2c01b800b014600ac13b809e8057002c0208037014602ec001804900ca193c01581048093010401b83810a5a11442984027816203ec604898b00ba1b9409c80fb001600dc013400d801a002201ec6d10079011e005812b012a006201ec0b50d9e04aa01ac00b006a21f2009c009055606b4009811705d60c6c39b873b061e1d0c3798661043a367a019c087001602c407d803d131600dc019403d810e03ec0058037003600ce02e86e50065009e013806480770b04087804f0016014c06280c9016500e635580a7010e026c05c828e806b021c00582bf144230ca019c0f700c900be004892719d225a2016c1b7017e2242012c009035a000430c8005029604fc11280d7004a248c0118964804b099c20b840d010a009401180e7160900960738a44804700242bd8083071211943df8143138e1e7c14b829b14520c54337811b000900760eb88ee802b09ec005826f082e043432e801503b1003e02588328017002c355800f000600d457687fd0926125c0858188801f002c0dd800b00b2002c076812100160c143708022801b094c115400b8052002c01a800d092e2bb2006c00b0006201c00681030125003601a80030072124c0618055078a0f1c11c83ec801700a4004802d073200dc0068959103a24240228991109204ac15b867f055606b4005898b0af21b440eb896701ba11740398261001e004c141801c801f002422e80dd0af206b4155808705a6080412784f316c604d43c28781053e078437b876b0ce2079a005c009005a00344c888490256011415b81ad055600dc4ac867f0016004c141800f03ae259c06e801d826a0a7a007c009008a0adc005801300da04ac01b895900820bac39e876f001e022404e400f882214c42968483005d002e018828b0015003601b8087001e0034425895b00be00242be82b100f61efc4e3867b121a20840e288cb04e6010c30c8049131a036c00e802501420012006c037001a00cc15c400d801e00dc043803d05720024020863f082201b401d80010c32033c32b865d0112085413f852d028e140c00680d300dd003e023811d001e2242023c08702522f3a007c0e1001e19dc043804104e21044036882b0d9e011c296823f011204040f28bc2808f019c1128172807b011c01e804980da049a023c039091a012421f402d805203bc0238991070a03bc0238991005a21240308013022e01ac3e889c700d101ae351806d098219fc35685d1013901a60048045056e0a0c09582ab035a358c14f80dd00c7075c4b34061824a002e004806d010e02f400589c111ca0454170881704020c941a0841504c900b604d802d0709011e00480870dba2084486884b008e023c44880431196017e159805181322fba023c09b027600b607d805d00da02dc031802d06bd00260c08008808b021c0928bce8013166c004403d8db600f2016c06b018e018a004c08d023e06ec004401f89ea025c4d84009805201c4022800911ee007a004c07111ee047c038898b008a0f1401b80d901960404030802d01fe0104043802b00fe194c322834f0a4a0f1412881bf00120442022c047008a0242023c0df00e22324016801306360a0c07f888f10920aac01b8959023e01144c585bb0822259c62d84f302021baa022c07111ed007e038811f006e262c06c8105019601a4072840d003e0f944768044805b01c4023805105da264408f804104fa00dc06c8105017602dc016404781be01c402f8047024a01e202fc07100a2047c02085bb01ea0bb44728211048201f420982290182371c08983cf00be14b2060c07101be027604d80c0812301c408f898b0822024407488e480a301c442483d1078a0bb401b807112b2264433f88c9023e0104080817b022a003440b820b013a03cc1b1852d099e13cc0288a1481ff048c038c11f037601c206ac2c1013235c2038c08d023e1b3c0148037025a03540388bee81ab036403c836301aa0224020803712b6073c23a88cb0b7625a40dc841d01ba13cc07f8a16825b1b5400d4129813602e2016c03700d2032c0168027047e044c006412788221b9402e865e823f049c08f805980b229ec0788b3c824f023408f8236824b01c45de4123838a04aa090c6e100350476043808e822301bc04281110019043e04380991ac103de013813880970d5c1ac88eb01ee012a02bc3050045012e5ac859300963542029c05302b9008e0118056801705dc005410d9152002a010c021001504260ab800a820f05d4005401f803e002a082c16b001501de03b800a81f7300400540d781ae002a07cc1fd001503d60e4800a81e7054c00540f183de002a076c9b3001503a60be800a81bf165c00540d987ce002a06ac6850015034e521800a81a337dc00540cf8816002a065cc0d0015030e6e5800a8183)) (q (ReplayFast.packedGroup 4 0x68c0098315000a186401787bf0a16020a009c0dd05060204152873d0cca28fa002c2bf009e00142798225089a1e643c281ed06a21bdc4f24011857e18e4107826e801f002c493887d060a0afc0454007836e001c0164001801a003c370801b01da212c0048077000218640768821004e002c07d8c09015a1b9409c80110cb5003e3708009001a000c00981b70af603b44258891055e02ac0d18cab01c5003636d87670db6002433b800300160034000803f0afa06b430c800f0dba007434d87bf0f96271c37b872b0032008c00a828315220a7c18a8025000a070c0f540158016000c00e803f002a00240d681a71b3e00840eb88da8043095c1768201165e074200cc0090afa002c00e869b0f7e271c0008619035a20dc491826911a60a0c5488235062a0a1c48d401583ae20fa006c0090cee000c00581b70072007401a80071056046412187bf001a00540eb8884802b00243be857b07120a9406e8226801b09a443b400780160afc029827b01a2001c5798350800f09ec15f80d1000e0cfc00a4007857e002c4064003805200ac00680030032071436c81bb0012002c4c88687000d006601580030032013c0188021009900c636c800c80571b54006c003002600ac006803b00620c140548009060a0bb447382ad0776271c3df8a9f1505) (ReplayFast.packedGroup 3 0x1200140008003000e1a2400f40078016001a001c003001700040e980010d1200043678044800b0014004c1d30001001600086890009001e00082b3010e0142002c0010dae0112001c0010566021c04d8bcf00a2026403a80ed0daa005a000c02900020adc00187fd001200040238003001621244928be100c50006014800d0002232c1828a7b01e2274c07e8baa800300040dd800900160014001800d03ae02ba002c0030002001418280f113a613d40088bc2800b000c0068001001e001c0e7800b003a22440eb8009020e239c2ba82af001625a41c480dd1956))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446751 : (runProg 6 (evenMask 217) (s2446751,get4 s2446751 0) p2446751).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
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
  intro h14 h64 h74 h90 h96 h122 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2446751 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3919,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1050,Z2011,Z2794⟩,⟨⟨(R u71 Z322 71),Z3989,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1231,Z2251,(R u57 Z2954 57)⟩,⟨⟨(R u74 Z583 74),Z4093,(R u74 Z583 74),(R u74 Z583 74)⟩,(R u96 (R u90 Z1537 90) 96),Z2411,Z3385⟩,⟨⟨Z871,Z4157,Z871,Z871⟩,Z1760,Z2658,Z3721⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3935,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1083,(R u57 Z2074 57),Z2817⟩,⟨⟨(R u71 Z366 71),Z4008,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1366 u59 59),Z2271,(R u57 Z3106 57)⟩,⟨⟨(R u74 Z685 74),Z4109,(R u74 Z685 74),(R u74 Z685 74)⟩,(R Z1577 u32 32),Z2472,Z3500⟩,⟨Z913,Z1843,Z2681,Z3786⟩⟩,⟨⟨⟨Z141,Z3953,Z141,Z141⟩,(R u7 Z1149 7),Z2170,Z2862⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4043,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,(R u96 (R u90 Z1432 90) 96),Z2341,Z3231⟩,⟨⟨(R u71 Z740 71),Z4125,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u96 Z1637 96),Z2562,Z3589⟩,⟨Z966,(R u101 Z1889 101),(R u37 Z2703 37),Z3859⟩⟩,⟨⟨⟨Z247,(R Z3971 u14 14),Z247,Z247⟩,Z1201,Z2229,(R u57 Z2915 57)⟩,⟨⟨Z512,Z4060,Z512,Z512⟩,(R (R Z1496 u89 89) u125 125),Z2373,(R u64 Z3281 64)⟩,⟨⟨(R u96 Z800 96),Z4141,(R u96 Z800 96),(R u96 Z800 96)⟩,(R u101 (R u65 Z1698 65) 101),(R Z2618 u59 59),Z3660⟩,⟨Z1001,(R u101 Z1934 101),Z2768,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3923,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1056,Z2048,Z2798⟩,⟨⟨(R u71 Z331 71),Z3993,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u57 Z1253 57),Z2257,(R u123 (R u121 Z3029 121) 123)⟩,⟨⟨Z597,Z4097,Z597,Z597⟩,(R u96 Z1541 96),Z2418,Z3424⟩,⟨⟨Z883,Z4161,Z883,Z883⟩,Z1773,Z2662,Z3750⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z3939 u14 14),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1102,Z2117,Z2833⟩,⟨⟨(R u71 Z370 71),Z4012,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1394,(R u37 Z2281 37),(R u57 Z3124 57)⟩,⟨⟨(R u74 Z695 74),Z4113,(R u74 Z695 74),(R u74 Z695 74)⟩,(R u96 Z1583 96),(R Z2482 u128 128),Z3514⟩,⟨Z922,Z1863,Z2686,Z3795⟩⟩,⟨⟨⟨Z160,Z3957,Z160,Z160⟩,(R u71 Z1165 71),(R Z2193 u59 59),Z2891⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4047,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,(R u90 Z1436 90),Z2358,(R u123 Z3256 123)⟩,⟨⟨(R u71 Z748 71),Z4129,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u96 Z1653 96),Z2567,Z3601⟩,⟨Z974,(R u101 Z1895 101),(R u101 Z2729 101),Z3863⟩⟩,⟨⟨⟨Z290,(R Z3975 u14 14),Z290,Z290⟩,(R u96 Z1213 96),Z2233,(R u57 Z2923 57)⟩,⟨⟨Z526,Z4064,Z526,Z526⟩,Z1509,Z2377,Z3322⟩,⟨⟨(R u96 Z804 96),Z4145,(R u96 Z804 96),(R u96 Z804 96)⟩,Z1726,(R Z2643 u113 113),Z3666⟩,⟨Z1006,(R u101 Z1938 101),Z2773,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3927,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1064,Z2054,Z2802⟩,⟨⟨(R u7 Z339 7),Z3997,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1341,Z2262,(R u123 (R u121 Z3039 121) 123)⟩,⟨⟨Z629,Z4101,Z629,Z629⟩,(R u90 Z1545 90),Z2434,Z3437⟩,⟨⟨(R u90 Z899 90),Z4165,(R u90 Z899 90),(R u90 Z899 90)⟩,Z1799,Z2666,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3944,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1124,(R Z2140 u10 10),Z2839⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4016,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1414,(R u101 Z2304 101),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨(R u7 Z710 7),Z4117,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u96 Z1588 96),(R Z2487 u128 128),Z3534⟩,⟨Z935,Z1867,Z2690,Z3824⟩⟩,⟨⟨⟨Z184,(R Z3961 u14 14),Z184,Z184⟩,(R u71 Z1172 71),(R u123 Z2202 123),Z2898⟩,⟨⟨(R u74 Z488 74),Z4052,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1440,Z2365,(R u64 Z3266 64)⟩,⟨⟨Z776,Z4133,Z776,Z776⟩,(R (R u96 Z1657 96) u128 128),(R (R Z2589 u113 113) u122 122),Z3620⟩,⟨Z981,(R u101 Z1901 101),Z2753,Z3873⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z3979 u14 14),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1221,Z2237,(R u57 Z2927 57)⟩,⟨⟨Z546,Z4084,Z546,Z546⟩,(R u96 Z1529 96),Z2381,Z3331⟩,⟨⟨Z833,Z4149,Z833,Z833⟩,Z1732,Z2650,Z3707⟩,⟨Z1019,(R u37 (R u7 Z1962 7) 37),Z2783,Z3905⟩⟩⟩,⟨⟨⟨⟨Z35,Z3931,Z35,Z35⟩,(R Z1075 u69 69),Z2059,Z2806⟩,⟨⟨(R u71 Z362 71),Z4003,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1358,Z2267,(R u64 Z3071 64)⟩,⟨⟨(R Z647 u69 69),Z4105,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1565,Z2465,Z3469⟩,⟨Z906,Z1818,Z2676,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3949,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1135 7),(R u74 Z2156 74),Z2855⟩,⟨⟨(R u74 Z470 74),Z4039,(R u74 Z470 74),(R u74 Z470 74)⟩,(R u96 Z1425 96),Z2329,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u7 Z722 7),Z4121,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1605,(R u57 Z2499 57),Z3575⟩,⟨Z948,(R u37 Z1873 37),Z2696,Z3840⟩⟩,⟨⟨⟨Z188,(R Z3967 u14 14),Z188,Z188⟩,Z1183,Z2225,(R Z2907 u128 128)⟩,⟨⟨Z499,Z4056,Z499,Z499⟩,Z1476,Z2369,(R u64 Z3272 64)⟩,⟨⟨(R u96 Z794 96),Z4137,(R u96 Z794 96),(R u96 Z794 96)⟩,(R u37 (R u1 Z1672 1) 37),Z2594,Z3652⟩,⟨Z994,(R u37 Z1913 37),Z2762,Z3877⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3985,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u96 Z1225 96),Z2241,(R u57 Z2948 57)⟩,⟨⟨(R Z570 u10 10),Z4089,(R Z570 u10 10),(R Z570 u10 10)⟩,(R u90 Z1533 90),Z2394,Z3341⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z4153,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1753,Z2654,Z3713⟩,⟨Z1023,(R u101 (R u71 Z1988 71) 101),Z2790,Z3912⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3920,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1051,Z2022,Z2795⟩,⟨⟨(R u71 Z327 71),Z3990,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1248 57),Z2254,(R u123 (R u121 Z3026 121) 123)⟩,⟨⟨(R u74 Z587 74),Z4094,(R u74 Z587 74),(R u74 Z587 74)⟩,(R u96 (R u90 Z1538 90) 96),Z2412,Z3386⟩,⟨⟨Z876,Z4158,Z876,Z876⟩,Z1761,Z2659,Z3722⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3936,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,Z1087,(R u57 Z2076 57),Z2824⟩,⟨⟨(R u71 Z367 71),Z4009,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1367 u59 59),Z2273,(R u57 Z3112 57)⟩,⟨⟨Z687,Z4110,Z687,Z687⟩,(R u96 Z1580 96),Z2474,Z3508⟩,⟨Z917,Z1844,Z2682,Z3789⟩⟩,⟨⟨⟨Z155,Z3954,Z155,Z155⟩,(R u71 Z1158 71),Z2179,Z2863⟩,⟨⟨(R u74 Z479 74),Z4044,(R u74 Z479 74),(R u74 Z479 74)⟩,(R u96 (R u90 Z1433 90) 96),Z2346,(R Z3237 u59 59)⟩,⟨⟨(R u71 Z742 71),Z4126,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u96 Z1638 96),Z2563,Z3591⟩,⟨Z969,(R u101 Z1890 101),(R u37 Z2706 37),Z3860⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R Z3972 u14 14),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R Z1206 u32 32),Z2230,(R u57 Z2916 57)⟩,⟨⟨Z515,Z4061,Z515,Z515⟩,(R Z1497 u125 125),Z2374,Z3318⟩,⟨⟨(R u96 Z801 96),Z4142,(R u96 Z801 96),(R u96 Z801 96)⟩,Z1712,(R Z2619 u59 59),Z3661⟩,⟨Z1002,(R u101 Z1935 101),Z2770,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3924,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1058,Z2049,Z2799⟩,⟨⟨(R u71 Z332 71),Z3994,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u90 (R u74 Z1328 74) 90),Z2259,(R u123 (R u121 Z3036 121) 123)⟩,⟨⟨Z599,Z4098,Z599,Z599⟩,(R u96 Z1542 96),Z2430,Z3432⟩,⟨⟨(R Z889 u26 26),Z4162,(R Z889 u26 26),(R Z889 u26 26)⟩,Z1787,Z2663,Z3752⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3940,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1109,Z2122,Z2834⟩,⟨⟨Z386,Z4013,Z386,Z386⟩,Z1402,(R u37 Z2285 37),Z3158⟩,⟨⟨(R u74 Z696 74),Z4114,(R u74 Z696 74),(R u74 Z696 74)⟩,(R u96 Z1584 96),(R Z2484 u128 128),Z3515⟩,⟨Z924,Z1864,Z2687,Z3816⟩⟩,⟨⟨⟨Z161,Z3958,Z161,Z161⟩,(R u71 Z1167 71),(R Z2194 u59 59),Z2892⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4048,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,(R u96 Z1437 96),Z2359,Z3257⟩,⟨⟨(R u71 Z749 71),Z4130,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R u96 Z1654 96) u128 128),Z2580,Z3608⟩,⟨Z977,(R u101 Z1896 101),(R u101 Z2736 101),Z3864⟩⟩,⟨⟨⟨Z293,(R Z3976 u14 14),Z293,Z293⟩,Z1215,Z2234,(R u57 Z2924 57)⟩,⟨⟨Z540,Z4079,Z540,Z540⟩,(R (R (R Z1523 u14 14) u26 26) u32 32),Z2378,Z3324⟩,⟨⟨Z806,Z4146,Z806,Z806⟩,Z1727,Z2647,Z3668⟩,⟨Z1009,(R u101 Z1939 101),Z2776,Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3928,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1067,Z2055,Z2803⟩,⟨⟨(R u7 Z340 7),Z3998,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1349,Z2263,(R u123 (R u121 Z3040 121) 123)⟩,⟨⟨Z631,Z4102,Z631,Z631⟩,Z1546,Z2435,Z3439⟩,⟨⟨(R u90 Z901 90),Z4166,(R u90 Z901 90),(R u90 Z901 90)⟩,Z1813,Z2667,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3946,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1126,(R Z2141 u10 10),Z2841⟩,⟨⟨(R u65 Z424 65),Z4034,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u96 (R u90 Z1421 90) 96),(R u101 Z2311 101),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨(R u7 Z713 7),Z4118,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u96 Z1589 96),(R u57 Z2490 57),Z3550⟩,⟨Z938,Z1868,Z2691,Z3830⟩⟩,⟨⟨⟨Z185,(R Z3963 u14 14),Z185,Z185⟩,(R u71 Z1174 71),(R Z2218 u105 105),Z2901⟩,⟨⟨Z493,Z4053,Z493,Z493⟩,Z1447,Z2366,(R u64 Z3267 64)⟩,⟨⟨(R (R Z782 u14 14) u32 32),Z4134,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,(R (R u96 Z1658 96) u128 128),(R (R Z2591 u113 113) u122 122),Z3644⟩,⟨Z982,(R u101 (R Z1904 u69 69) 101),Z2755,Z3874⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3980,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u96 Z1222 96),Z2238,(R u57 Z2928 57)⟩,⟨⟨Z554,Z4085,Z554,Z554⟩,(R u96 Z1530 96),Z2382,Z3335⟩,⟨⟨(R u65 Z840 65),Z4150,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1749,Z2651,Z3708⟩,⟨Z1020,(R u37 (R u7 Z1971 7) 37),Z2784,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3932,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1076,Z2061,Z2807⟩,⟨⟨(R u71 Z363 71),Z4004,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1363 u59 59),Z2268,(R Z3076 u59 59)⟩,⟨⟨(R Z651 u69 69),Z4106,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1566,Z2466,Z3477⟩,⟨(R u90 Z907 90),Z1822,Z2678,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3950,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1137 7),(R u74 Z2158 74),Z2856⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4040,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,(R u96 Z1426 96),Z2330,Z3211⟩,⟨⟨(R u7 Z725 7),Z4122,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u96 Z1633 96),(R u57 Z2503 57),Z3577⟩,⟨Z950,(R u37 Z1879 37),Z2697,Z3841⟩⟩,⟨⟨⟨Z189,(R Z3968 u14 14),Z189,Z189⟩,Z1189,Z2226,(R Z2909 u128 128)⟩,⟨⟨Z500,Z4057,Z500,Z500⟩,Z1487,Z2370,(R u64 Z3275 64)⟩,⟨⟨(R u96 Z796 96),Z4138,(R u96 Z796 96),(R u96 Z796 96)⟩,(R u37 (R u1 Z1677 1) 37),Z2610,Z3653⟩,⟨Z995,(R u37 Z1915 37),Z2764,Z3881⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3986,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u96 Z1226 96),Z2242,(R u57 Z2949 57)⟩,⟨⟨Z571,Z4090,Z571,Z571⟩,Z1534,Z2401,Z3375⟩,⟨⟨Z864,Z4154,Z864,Z864⟩,Z1754,Z2655,Z3715⟩,⟨Z1028,(R u101 (R u71 Z1997 71) 101),Z2791,Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3921,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1053,Z2023,Z2796⟩,⟨⟨(R u71 Z328 71),Z3991,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u57 Z1250 57),Z2255,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨(R u74 Z588 74),Z4095,(R u74 Z588 74),(R u74 Z588 74)⟩,(R u96 (R u90 Z1539 90) 96),Z2414,Z3388⟩,⟨⟨Z877,Z4159,Z877,Z877⟩,Z1763,Z2660,Z3724⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3937,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1097,(R u57 Z2080 57),Z2829⟩,⟨⟨(R u71 Z368 71),Z4010,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1384,Z2276,(R u57 Z3118 57)⟩,⟨⟨(R u74 Z689 74),Z4111,(R u74 Z689 74),(R u74 Z689 74)⟩,(R u96 Z1581 96),Z2476,Z3509⟩,⟨Z919,Z1855,Z2684,Z3791⟩⟩,⟨⟨⟨Z157,Z3955,Z157,Z157⟩,(R u71 Z1161 71),Z2181,Z2888⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z4045,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,(R u90 Z1434 90),(R Z2353 u14 14),(R u123 Z3254 123)⟩,⟨⟨(R u71 Z745 71),Z4127,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u96 Z1640 96),Z2564,Z3593⟩,⟨Z970,(R u101 Z1891 101),(R u37 Z2710 37),Z3861⟩⟩,⟨⟨⟨Z287,(R Z3973 u14 14),Z287,Z287⟩,(R u96 Z1210 96),Z2231,(R u57 Z2917 57)⟩,⟨⟨Z523,Z4062,Z523,Z523⟩,(R (R Z1498 u89 89) u125 125),Z2375,Z3319⟩,⟨⟨Z802,Z4143,Z802,Z802⟩,Z1723,(R Z2620 u59 59),Z3663⟩,⟨Z1003,(R u101 Z1936 101),Z2771,(R Z3897 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3925,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1060,Z2051,Z2800⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3995,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u90 (R u74 Z1331 74) 90),Z2260,(R u123 (R u121 Z3037 121) 123)⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4099,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R u90 Z1543 90),Z2432,Z3433⟩,⟨⟨(R u90 Z892 90),Z4163,(R u90 Z892 90),(R u90 Z892 90)⟩,Z1788,Z2664,Z3754⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3941,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1111,Z2138,Z2836⟩,⟨⟨Z387,Z4014,Z387,Z387⟩,Z1403,(R u37 Z2287 37),Z3183⟩,⟨⟨Z702,Z4115,Z702,Z702⟩,(R u96 Z1585 96),(R Z2485 u128 128),Z3521⟩,⟨Z926,Z1865,Z2688,Z3820⟩⟩,⟨⟨⟨Z179,Z3959,Z179,Z179⟩,(R u71 Z1169 71),(R Z2195 u59 59),Z2895⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4049,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,(R u96 Z1438 96),Z2361,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 Z751 71),Z4131,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R u96 Z1655 96) u128 128),Z2586,Z3610⟩,⟨Z979,(R u101 Z1898 101),(R u101 Z2742 101),Z3866⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z3977 u14 14),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u96 Z1217 96),Z2235,(R u57 Z2925 57)⟩,⟨⟨Z541,Z4080,Z541,Z541⟩,(R u96 (R u90 Z1527 90) 96),Z2379,Z3327⟩,⟨⟨Z811,Z4147,Z811,Z811⟩,Z1728,Z2648,Z3670⟩,⟨Z1017,(R u101 Z1940 101),Z2780,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3929,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1072 u69 69),Z2056,Z2804⟩,⟨⟨(R u7 Z341 7),Z4000,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1353,Z2265,(R u123 (R u121 Z3041 121) 123)⟩,⟨⟨Z635,Z4103,Z635,Z635⟩,Z1553,Z2439,Z3446⟩,⟨⟨(R u90 Z904 90),Z4167,(R u90 Z904 90),(R u90 Z904 90)⟩,Z1814,Z2668,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3947,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1127,(R Z2143 u10 10),Z2843⟩,⟨⟨(R u74 Z467 74),Z4037,(R u74 Z467 74),(R u74 Z467 74)⟩,(R u90 Z1422 90),(R u101 Z2317 101),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R u7 Z714 7),Z4119,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1594,(R u57 Z2493 57),Z3572⟩,⟨Z944,Z1869,Z2692,Z3833⟩⟩,⟨⟨⟨Z186,(R Z3964 u14 14),Z186,Z186⟩,(R u71 Z1175 71),Z2223,Z2904⟩,⟨⟨Z496,Z4054,Z496,Z496⟩,Z1469,Z2367,(R u64 Z3269 64)⟩,⟨⟨(R u96 Z787 96),Z4135,(R u96 Z787 96),(R u96 Z787 96)⟩,Z1659,(R (R Z2592 u113 113) u122 122),Z3645⟩,⟨Z992,(R u37 Z1910 37),Z2758,Z3875⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3982,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u96 Z1223 96),Z2239,(R (R u57 Z2929 57) u59 59)⟩,⟨⟨Z555,Z4086,Z555,Z555⟩,(R u90 Z1531 90),Z2383,Z3337⟩,⟨⟨(R u65 Z843 65),Z4151,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1750,Z2652,Z3710⟩,⟨Z1021,(R u37 (R u7 Z1973 7) 37),Z2786,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3933,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1077,(R u57 Z2067 57),Z2811⟩,⟨⟨(R u71 Z364 71),Z4005,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1364 u59 59),Z2269,(R u123 Z3086 123)⟩,⟨⟨(R u74 Z679 74),Z4107,(R u74 Z679 74),(R u74 Z679 74)⟩,Z1571,Z2468,Z3479⟩,⟨(R u90 Z908 90),Z1839,Z2679,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3951,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1139 7),(R u74 Z2161 74),Z2858⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4041,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,Z1428,Z2335,(R u64 Z3219 64)⟩,⟨⟨(R u71 Z733 71),Z4123,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u96 Z1634 96),Z2541,Z3578⟩,⟨Z954,(R u37 Z1880 37),Z2698,Z3854⟩⟩,⟨⟨⟨Z190,(R Z3969 u14 14),Z190,Z190⟩,Z1194,Z2227,(R Z2910 u128 128)⟩,⟨⟨Z503,Z4058,Z503,Z503⟩,(R Z1494 u89 89),Z2371,(R u64 Z3276 64)⟩,⟨⟨Z797,Z4139,Z797,Z797⟩,(R u37 (R u1 Z1678 1) 37),(R Z2615 u59 59),Z3656⟩,⟨Z996,(R u101 Z1932 101),Z2766,Z3883⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3987,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1227,Z2243,(R u57 Z2951 57)⟩,⟨⟨(R Z572 u10 10),Z4091,(R Z572 u10 10),(R Z572 u10 10)⟩,Z1535,Z2406,Z3382⟩,⟨⟨Z865,Z4155,Z865,Z865⟩,Z1755,Z2656,Z3716⟩,⟨Z1032,(R u101 (R u71 Z1999 71) 101),Z2792,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3922,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1054,Z2029,Z2797⟩,⟨⟨(R u71 Z330 71),Z3992,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1251 57),Z2256,(R u123 (R u121 Z3028 121) 123)⟩,⟨⟨Z590,Z4096,Z590,Z590⟩,(R u96 Z1540 96),Z2415,Z3390⟩,⟨⟨Z880,Z4160,Z880,Z880⟩,Z1765,Z2661,Z3746⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3938,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1098,Z2086,Z2830⟩,⟨⟨(R u71 Z369 71),Z4011,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1388 u89 89),(R u37 Z2278 37),(R u57 Z3123 57)⟩,⟨⟨(R u74 Z691 74),Z4112,(R u74 Z691 74),(R u74 Z691 74)⟩,(R u96 Z1582 96),Z2479,Z3512⟩,⟨Z921,Z1862,Z2685,Z3792⟩⟩,⟨⟨⟨Z158,Z3956,Z158,Z158⟩,(R u71 Z1163 71),(R Z2191 u59 59),Z2889⟩,⟨⟨(R u74 Z481 74),Z4046,(R u74 Z481 74),(R u74 Z481 74)⟩,(R u90 Z1435 90),Z2356,(R u123 Z3255 123)⟩,⟨⟨(R u71 Z746 71),Z4128,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u96 Z1643 96),Z2565,Z3596⟩,⟨Z973,(R u101 Z1892 101),(R u37 Z2719 37),Z3862⟩⟩,⟨⟨⟨Z289,(R Z3974 u14 14),Z289,Z289⟩,Z1212,Z2232,(R u57 Z2918 57)⟩,⟨⟨Z525,Z4063,Z525,Z525⟩,Z1500,Z2376,Z3321⟩,⟨⟨(R u96 Z803 96),Z4144,(R u96 Z803 96),(R u96 Z803 96)⟩,Z1724,Z2639,Z3665⟩,⟨Z1005,(R u101 Z1937 101),Z2772,(R Z3898 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3926,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1062,Z2053,Z2801⟩,⟨⟨Z334,Z3996,Z334,Z334⟩,(R (R u90 (R Z1336 u89 89) 90) u122 122),Z2261,(R u123 (R u121 Z3038 121) 123)⟩,⟨⟨Z628,Z4100,Z628,Z628⟩,(R u90 Z1544 90),Z2433,Z3436⟩,⟨⟨(R u90 Z895 90),Z4164,(R u90 Z895 90),(R u90 Z895 90)⟩,Z1791,Z2665,Z3756⟩⟩,⟨⟨⟨Z88,Z3943,Z88,Z88⟩,Z1123,(R Z2139 u10 10),Z2837⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4015,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1404,(R u37 Z2291 37),Z3204⟩,⟨⟨Z705,Z4116,Z705,Z705⟩,(R u96 Z1586 96),(R Z2486 u128 128),Z3527⟩,⟨Z932,Z1866,Z2689,Z3823⟩⟩,⟨⟨⟨Z183,(R Z3960 u14 14),Z183,Z183⟩,(R u71 Z1171 71),(R Z2196 u59 59),Z2897⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4051,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,(R u96 Z1439 96),Z2362,(R u64 Z3265 64)⟩,⟨⟨Z758,Z4132,Z758,Z758⟩,(R (R u96 Z1656 96) u128 128),(R (R Z2588 u113 113) u122 122),Z3613⟩,⟨Z980,(R u101 Z1899 101),(R (R Z2748 u113 113) u125 125),Z3868⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z3978 u14 14),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u96 Z1219 96),Z2236,(R u57 Z2926 57)⟩,⟨⟨Z545,Z4083,Z545,Z545⟩,(R u96 Z1528 96),Z2380,Z3328⟩,⟨⟨(R u1 Z814 1),Z4148,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1730,Z2649,Z3701⟩,⟨Z1018,(R u101 Z1941 101),Z2781,Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3930,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1073 u69 69),Z2057,Z2805⟩,⟨⟨(R u7 Z342 7),Z4001,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1355,Z2266,Z3052⟩,⟨⟨Z644,Z4104,Z644,Z644⟩,Z1564,Z2463,Z3449⟩,⟨(R u90 Z905 90),Z1817,Z2674,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3948,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1128,Z2154,Z2850⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z4038,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,(R u90 Z1423 90),(R (R Z2325 u105 105) u125 125),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u7 Z720 7),Z4120,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1595,(R u57 Z2497 57),Z3574⟩,⟨Z945,Z1870,Z2693,Z3835⟩⟩,⟨⟨⟨Z187,(R Z3966 u14 14),Z187,Z187⟩,Z1182,Z2224,(R Z2906 u128 128)⟩,⟨⟨Z497,Z4055,Z497,Z497⟩,Z1470,Z2368,(R u64 Z3270 64)⟩,⟨⟨(R u96 Z790 96),Z4136,(R u96 Z790 96),(R u96 Z790 96)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2593 u122 122),Z3651⟩,⟨Z993,(R u37 Z1911 37),Z2760,Z3876⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3983,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1224,Z2240,(R u57 Z2947 57)⟩,⟨⟨(R Z569 u10 10),Z4088,(R Z569 u10 10),(R Z569 u10 10)⟩,(R u90 Z1532 90),Z2388,Z3339⟩,⟨⟨(R u65 Z849 65),Z4152,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1752,Z2653,Z3712⟩,⟨Z1022,(R u37 (R u7 Z1974 7) 37),Z2788,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3934,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1080,(R u57 Z2070 57),Z2813⟩,⟨⟨(R u71 Z365 71),Z4007,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1365 u59 59),Z2270,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨(R u74 Z683 74),Z4108,(R u74 Z683 74),(R u74 Z683 74)⟩,Z1572,Z2470,Z3488⟩,⟨(R u90 Z910 90),Z1842,Z2680,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3952,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1148 7),(R (R Z2164 u105 105) u122 122),Z2859⟩,⟨⟨(R u74 Z477 74),Z4042,(R u74 Z477 74),(R u74 Z477 74)⟩,(R u96 (R u90 Z1431 90) 96),Z2340,(R u64 Z3220 64)⟩,⟨⟨(R u71 Z739 71),Z4124,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u96 Z1635 96),Z2547,Z3579⟩,⟨Z964,(R u37 (R Z1888 u5 5) 37),Z2700,Z3858⟩⟩,⟨⟨⟨Z191,(R Z3970 u14 14),Z191,Z191⟩,Z1195,Z2228,(R Z2911 u128 128)⟩,⟨⟨Z509,Z4059,Z509,Z509⟩,(R (R Z1495 u89 89) u125 125),Z2372,(R u64 Z3278 64)⟩,⟨⟨(R u96 Z798 96),Z4140,(R u96 Z798 96),(R u96 Z798 96)⟩,(R u101 (R u65 Z1692 65) 101),(R Z2616 u59 59),Z3658⟩,⟨Z1000,(R u101 Z1933 101),Z2767,Z3884⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3988,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u96 Z1228 96),Z2250,(R u57 Z2952 57)⟩,⟨⟨Z577,Z4092,Z577,Z577⟩,Z1536,Z2409,Z3384⟩,⟨⟨Z868,Z4156,Z868,Z868⟩,Z1758,Z2657,Z3718⟩,⟨(R Z1049 u5 5),(R u101 (R u71 Z2000 71) 101),Z2793,Z3916⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446751 ok2446751)
