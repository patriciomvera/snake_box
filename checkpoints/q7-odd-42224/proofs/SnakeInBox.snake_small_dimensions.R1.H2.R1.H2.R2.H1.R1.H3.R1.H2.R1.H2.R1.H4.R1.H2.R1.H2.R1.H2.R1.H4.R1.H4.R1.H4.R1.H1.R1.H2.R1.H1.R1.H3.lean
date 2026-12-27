import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s2447005 : Store4 := (node (node (node (node (node (lf 1204357) (lf 93091568025196665124454420) (lf 123709622509769) (lf 13872483031964266987576)) (node (lf 7822230220957885309060) (lf 855787295844155546) (lf 7181492323) (lf 3457353)) (node (lf 11208532131) (lf 7084410014100092207262) (lf 128108608430249) (lf 102264782405656)) (node (lf 129205167055019) (lf 132505178546321) (lf 1085498367650955440) (lf 116560447045686))) (node (node (lf 110512261177481) (lf 1396180759429439538) (lf 14967070875) (lf 140204243271902)) (node (lf 1261056277933662228) (lf 68723839311917) (lf 130307766132933) (lf 3514795)) (node (lf 99517145063587) (lf 125908377215173) (lf 15772442795) (lf 109961632350236)) (node (lf 11879702695) (lf 102762089264516544363790356) (lf 2023669) (lf 138550948364346))) (node (node (lf 14026940553) (lf 35737953558553) (lf 123709890928797) (lf 794689)) (node (lf 981871590655615122) (lf 106115557138605) (lf 131407277777063) (lf 3408249)) (node (lf 8412526040113556504708) (lf 119310502125765) (lf 139104396091565) (lf 117659019165736)) (node (lf 106114751783081) (lf 1540295950055702615) (lf 8389566565) (lf 131954818023496))) (node (node (lf 46732801187861) (lf 106115288719513) (lf 140202699612375) (lf 3522857)) (node (lf 14966841503) (lf 106115691405495) (lf 7047274537) (lf 1490998)) (node (lf 1333122668064800809) (lf 14027432133) (lf 140203773485287) (lf 138550008840236)) (node (lf 3959873587) (lf 53332287348761) (lf 974903) (lf 125359358771296)))) (node (node (node (lf 10000343173) (lf 103916265447573) (lf 123709622493337) (lf 2072701)) (node (lf 118208171548823) (lf 35738222026805) (lf 15772475619) (lf 3391829)) (node (lf 11476983971) (lf 11806208975238779568176) (lf 132506789159081) (lf 117657945423896)) (node (lf 1053944579064430763) (lf 1728595) (lf 958563) (lf 126456051843126))) (node (node (lf 900812294652559497) (lf 100617327796375) (lf 68725987057749) (lf 1148553160883421374)) (node (lf 14563877015) (lf 68723570810909) (lf 130307497435301) (lf 3457381)) (node (lf 125906229436579) (lf 125908377182341) (lf 62129722662957) (lf 125354795368476)) (node (lf 12819226795) (lf 121510330785989) (lf 2023651) (lf 117660629778496))) (node (node (lf 10134659219) (lf 35737953542169) (lf 139103053717709) (lf 3514795)) (node (lf 121506572230805) (lf 139101174472877) (lf 9076843046387410583718) (lf 3506553)) (node (lf 100617059377319) (lf 8560262142083443769540) (lf 130307497500845) (lf 131952670539816)) (node (lf 97318390276241) (lf 8191327264458147414166) (lf 7852564533) (lf 123159530176596))) (node (node (lf 117110136283283) (lf 106115288604825) (lf 1144036915530088606) (lf 3506485)) (node (lf 15100797081) (lf 106115691372719) (lf 7047258185) (lf 1736788)) (node (lf 128105521160359) (lf 15906480325) (lf 1080995317913796782) (lf 105565196386356)) (node (lf 12148170899) (lf 6510288981) (lf 7986667575) (lf 139653010145376)))) (node (node (node (lf 13221666949) (lf 9002857885867424759956) (lf 977398781112287384) (lf 139104597410012)) (node (lf 819742003801809042) (lf 33539064504365) (lf 1876069) (lf 3539285)) (node (lf 15235113123) (lf 12953559225) (lf 1080992019110232232) (lf 138548666662936)) (node (lf 59927477723173) (lf 14698586323) (lf 974931) (lf 105565599039546))) (node (node (lf 918828892453732493) (lf 9076653869361651925142) (lf 105181121531399715726917660) (lf 1040481)) (node (lf 102815008792731) (lf 106115557187741) (lf 9003056068993060733092) (lf 3408231)) (node (lf 125906229469349) (lf 1026937276964839556) (lf 132507057873069) (lf 139648446742556)) (node (lf 16040583343) (lf 9003002018649834406036) (lf 1859763) (lf 131954281152576))) (node (node (lf 10403111059) (lf 3825639449) (lf 1826911) (lf 3408153)) (node (lf 1302679) (lf 139100905906333) (lf 62129454243941) (lf 3441021)) (node (lf 127005875364007) (lf 8560262142083443769480) (lf 1957999) (lf 100067101294636)) (node (lf 132503030833297) (lf 9076798001593970114710) (lf 16980549813) (lf 138552693194836))) (node (node (lf 117110136316053) (lf 864792845361676440) (lf 15101321437) (lf 3473719)) (node (lf 12953297041) (lf 140200686117023) (lf 7584161833) (lf 1884262)) (node (lf 8560118009301034123400) (lf 15906480269) (lf 132507192107241) (lf 123157382692916)) (node (lf 12550824099) (lf 5973385241) (lf 16577781975) (lf 139653278580836)))) (node (node (node (lf 92919001325701) (lf 1499191) (lf 6241869851) (lf 1139544861982818492)) (node (lf 153935386189844) (lf 35738221977645) (lf 107598382910851810972958756) (lf 3490135)) (node (lf 55528357437477) (lf 55531042054213) (lf 15906726115) (lf 98966515908636)) (node (lf 130303739076749) (lf 14698569875) (lf 811091) (lf 123157785346106))) (node (node (lf 11678236816) (lf 1515577) (lf 139103053766869) (lf 1024065)) (node (lf 120409073885339) (lf 139100906021045) (lf 13208400242012188368994) (lf 3482023)) (node (lf 125905692565637) (lf 15436792007) (lf 139104396091621) (lf 102265856147496)) (node (lf 62125695672361) (lf 1761367) (lf 1024117) (lf 117661166649416))) (node (node (lf 1220629) (lf 106115288719541) (lf 140202833862875) (lf 3522845)) (node (lf 12819095707) (lf 1564735) (lf 7584161895) (lf 1277980)) (node (lf 1384489) (lf 1925325) (lf 132507192090799) (lf 123156845821996)) (node (lf 132504104607889) (lf 5973401685) (lf 2023543) (lf 126458199326806))) (node (node (lf 117110136283269) (lf 105016045559979) (lf 15101305041) (lf 3408193)) (node (lf 15100747921) (lf 140200551866543) (lf 128108608659657) (lf 85772107743256)) (node (lf 102815948431523) (lf 132506252353741) (lf 132507057856721) (lf 138550545711156)) (node (lf 93089501971846011145191444) (lf 5973286937) (lf 974953) (lf 138554572243056))))) (node (node (node (node (lf 1335429) (lf 93091568025198314593222676) (lf 123709622509721) (lf 8389615675)) (node (lf 100615582834835) (lf 846779546229620890) (lf 15504023779) (lf 3195211)) (node (lf 11476967587) (lf 9371810785588751483038) (lf 132506789388489) (lf 105563317338136)) (node (lf 129205167022243) (lf 132506252353681) (lf 1085497268139327664) (lf 117659958689846))) (node (node (lf 110512261243017) (lf 1396180759832100919) (lf 14698569883) (lf 140204243271870)) (node (lf 10268893333) (lf 68723839311901) (lf 130307766132901) (lf 3375461)) (node (lf 125905424130211) (lf 117111478853765) (lf 1071986469458690218) (lf 116558702215196)) (node (lf 12819243183) (lf 102762974726248130400632852) (lf 2007267) (lf 139650460008506))) (node (node (lf 1450129) (lf 31339772715033) (lf 139103322218701) (lf 3285391)) (node (lf 1286173) (lf 106115557138589) (lf 9076870068535266394310) (lf 3424633)) (node (lf 8412526040113757855876) (lf 110514274869385) (lf 132507057627309) (lf 123156577386536)) (node (lf 132503030849705) (lf 122610110881943) (lf 8389566549) (lf 138551887888456))) (node (node (lf 99516071190675) (lf 101717107875993) (lf 140202699612319) (lf 3375413)) (node (lf 12953313437) (lf 106115691405487) (lf 57731273269289) (lf 1523770)) (node (lf 10920940896786848227364) (lf 14832771277) (lf 140203773485231) (lf 139649520484396)) (node (lf 12282405043) (lf 5973401673) (lf 8523800631) (lf 126458870415456)))) (node (node (node (lf 11074084997) (lf 103915996881045) (lf 119311307448473) (lf 8389500989)) (node (lf 118209782161559) (lf 35738222026797) (lf 15504007331) (lf 3424597)) (node (lf 12013854883) (lf 106115691421873) (lf 1080992019110461640) (lf 123155503644696)) (node (lf 1053944578930204834) (lf 5839167571) (lf 958547) (lf 131953610063926))) (node (node (lf 86321394720901) (lf 105015642742935) (lf 53332555767837) (lf 1148553160883421374)) (node (lf 10268876937) (lf 68723570745373) (lf 9003074085041039229124) (lf 3506533)) (node (lf 95119098552453) (lf 1026937276964864197) (lf 68726792429613) (lf 126454307012636)) (node (lf 16040452267) (lf 121510330671253) (lf 2023635) (lf 123158187999296))) (node (node (lf 10403094675) (lf 4362543157) (lf 139103053717661) (lf 3547567)) (node (lf 12684861589) (lf 139101174472861) (lf 9076870068535266164902) (lf 3539321)) (node (lf 127005338443943) (lf 7969930299079227113608) (lf 139104127393965) (lf 138549740404776)) (node (lf 132503030833321) (lf 9076798002144061571222) (lf 7852433461) (lf 125358553464916))) (node (node (lf 117108525703317) (lf 864792845495992472) (lf 1843297) (lf 3522869)) (node (lf 15101075615) (lf 106115691372703) (lf 7047258153) (lf 1753174)) (node (lf 6789194545579406164104) (lf 13758931085) (lf 1144046262788374702) (lf 109963242962996)) (node (lf 12550856883) (lf 53332287332377) (lf 17114783975) (lf 126459138850916)))) (node (node (node (lf 13221798021) (lf 9002839869819446395028) (lf 1008925627905540248) (lf 139104597409980)) (node (lf 963857191877664914) (lf 33539064504349) (lf 57731139264581) (lf 3359063)) (node (lf 8338730055520019054755) (lf 12953559217) (lf 7181459499) (lf 139648178307096)) (node (lf 59926403915789) (lf 14295916691) (lf 974899) (lf 109963645616186))) (node (node (lf 1302673) (lf 9076626847213796245654) (lf 123709890978005) (lf 1040449)) (node (lf 120407194837147) (lf 139101174472891) (lf 9003074083391570215076) (lf 3457383)) (node (lf 125905424130181) (lf 127008023060679) (lf 139104127639781) (lf 94569274638376)) (node (lf 8781505959783715651750) (lf 9002984002601856041108) (lf 1728691) (lf 138551351017536))) (node (node (lf 12013756563) (lf 4362543145) (lf 69825498701911) (lf 3424537)) (node (lf 1564831) (lf 7084401006900703232156) (lf 7047274597) (lf 3473789)) (node (lf 819750800968704162) (lf 8560262142083443753096) (lf 62129856929895) (lf 102266124582956)) (node (lf 106114751733905) (lf 1777753) (lf 16443547861) (lf 139652204838996))) (node (node (lf 99516339626117) (lf 94905178124558541550665770) (lf 15101321433) (lf 3506487)) (node (lf 15100780689) (lf 105015911309487) (lf 62129453998121) (lf 1966192)) (node (lf 8560118009301034107016) (lf 1712209) (lf 132507192107217) (lf 125356405981236)) (node (lf 12550824083) (lf 6510288969) (lf 16577781943) (lf 131956831289446)))) (node (node (node (lf 110512261111941) (lf 1396149973103861810) (lf 14967087323) (lf 2089087)) (node (lf 1261056277933662228) (lf 35738221977629) (lf 107598678058756990325784612) (lf 3539287)) (node (lf 55528894308389) (lf 117111747322053) (lf 15906726059) (lf 100066027552796)) (node (lf 8707709976289488486540) (lf 981902380739747986) (lf 811059) (lf 125356808634426))) (node (node (lf 1187981) (lf 31339772813353) (lf 139103053766813) (lf 8389533761)) (node (lf 120409073901723) (lf 103916399599773) (lf 13208400242012188368994) (lf 3359091)) (node (lf 125906229436549) (lf 1646665) (lf 132507057823949) (lf 105564391079976)) (node (lf 62126769446953) (lf 12618104422856315822162) (lf 958565) (lf 123158724870216))) (node (node (lf 29139004497941) (lf 101717107974313) (lf 140202833862871) (lf 3375401)) (node (lf 14966579355) (lf 35738356244535) (lf 62129454243913) (lf 1376296)) (node (lf 31339370061861) (lf 1925339) (lf 140203907735783) (lf 125355869110316)) (node (lf 1466419) (lf 48934106603545) (lf 1040503) (lf 131955757547606))) (node (node (lf 6641530511650192507012) (lf 105016045559963) (lf 15101272273) (lf 3440961)) (node (lf 15101075609) (lf 140200551866527) (lf 128108608659625) (lf 92369177608216)) (node (lf 129204227498147) (lf 132505178579089) (lf 1085498367919587536) (lf 102266795671606)) (node (lf 93091568025198314593337380) (lf 123709622509781) (lf 974937) (lf 139654083887216))))) (node (node (node (node (lf 1335443) (lf 103915996995749) (lf 119311441666201) (lf 8255266875)) (node (lf 118207768879251) (lf 855786745484361882) (lf 15772459235) (lf 3260747)) (node (lf 12013838499) (lf 9371810785588483047582) (lf 132506789388457) (lf 109961363914776)) (node (lf 837765199746654370) (lf 1008921229187940496) (lf 974965) (lf 123157516910646))) (node (node (lf 756688309946753156) (lf 105015777091751) (lf 999920078253867162) (lf 140204243140798)) (node (lf 10268893321) (lf 33538661785629) (lf 134705812644005) (lf 3391845)) (node (lf 99517413499043) (lf 125907571875973) (lf 1941613) (lf 117658213859356)) (node (lf 16040468655) (lf 102762974708232082422267924) (lf 2007251) (lf 109964048269376))) (node (node (lf 1712273) (lf 3825655849) (lf 123709890863261) (lf 3416479)) (node (lf 10478164998020038557708) (lf 139101174472885) (lf 9076870068535266394278) (lf 3449251)) (node (lf 100616656707747) (lf 119311039013063) (lf 139104127590605) (lf 125355600674856)) (node (lf 132504104607919) (lf 122609976533143) (lf 8389566517) (lf 139651399532616))) (node (node (lf 117108257235091) (lf 106115288703145) (lf 140202699579551) (lf 3391797)) (node (lf 15100797085) (lf 106115691405471) (lf 7584161893) (lf 1572928)) (node (lf 92919941079177) (lf 15906513101) (lf 140203773452463) (lf 100067638165556)) (node (lf 12550840499) (lf 5973401625) (lf 7986798679) (lf 131956428636256)))) (node (node (node (lf 13221568645) (lf 6936804533563976614036) (lf 123709622395033) (lf 114852565098911132447113276)) (node (lf 118209782145171) (lf 35738222026781) (lf 15772442787) (lf 3473749)) (node (lf 15235080355) (lf 12953575613) (lf 1080992019110461608) (lf 125354526933016)) (node (lf 1053944579064422562) (lf 6107603027) (lf 958515) (lf 138550679928886))) (node (node (lf 95118293082253) (lf 7010591510958326464662) (lf 68725987057693) (lf 1040509)) (node (lf 7969822186296669536392) (lf 106115557187765) (lf 9003074085041039229092) (lf 3539301)) (node (lf 125905692598437) (lf 954875284611965060) (lf 132507057873125) (lf 131951865233436)) (node (lf 12819226791) (lf 9003002018649834406084) (lf 2023603) (lf 125357211287616))) (node (node (lf 12013707411) (lf 31339638497305) (lf 139103053652125) (lf 3383707)) (node (lf 8117414155484147122316) (lf 139100905971885) (lf 9076870067985174806694) (lf 3219847)) (node (lf 127005875314855) (lf 8560226109437932765320) (lf 8855504637150434525356) (lf 139649252048936)) (node (lf 106114751766673) (lf 9076770979996205891734) (lf 16980549861) (lf 126458065109076))) (node (node (lf 99516071190661) (lf 833265998702641304) (lf 123710025212121) (lf 3359031)) (node (lf 12953297049) (lf 140200686117047) (lf 57731139051561) (lf 1835104)) (node (lf 8560118009301034123428) (lf 15906611405) (lf 1144045712696983726) (lf 116560312827956)) (node (lf 12282388643) (lf 5973385289) (lf 17114783959) (lf 131956697071716)))) (node (node (node (lf 7231862348606289805445) (lf 9002857884217955877012) (lf 1008925627771322520) (lf 139104597278908)) (node (lf 963870386419859607) (lf 68723570860085) (lf 107598678076773038304280644) (lf 3408215)) (node (lf 1351717) (lf 869299194305118384) (lf 109412288176133265261609002) (lf 92369446043676)) (node (lf 103915728511147) (lf 14698602707) (lf 1007715) (lf 116560715481146))) (node (node (lf 1433745) (lf 9076653869361651826838) (lf 139103322218715) (lf 1024113)) (node (lf 102814874558611) (lf 103916399665325) (lf 9003074085041038983332) (lf 3539303)) (node (lf 99517413499013) (lf 14362935495) (lf 130307900350637) (lf 98967321215016)) (node (lf 1450033) (lf 9003002017000365523092) (lf 1108019663920054450) (lf 139650862661696))) (node (node (lf 14161240211) (lf 4362543129) (lf 1576329145255452762) (lf 3490073)) (node (lf 1826975) (lf 9298023808194401632412) (lf 57731273498697) (lf 3383707)) (node (lf 1035923583082487970) (lf 181426532859980) (lf 132507192090855) (lf 105564659515436)) (node (lf 132504104607913) (lf 53332287348821) (lf 16443547829) (lf 123159664394326))) (node (node (lf 117108525670533) (lf 94905178124558541550665754) (lf 15101321425) (lf 3522871)) (node (lf 15101075613) (lf 105015911309471) (lf 7047028777) (lf 2064508)) (node (lf 58827831877675) (lf 123709085556937) (lf 132507192107185) (lf 126455917625396)) (node (lf 6863008549520194945170) (lf 53332287234073) (lf 16577650871) (lf 138553901154406)))) (node (node (node (lf 92919001391241) (lf 11437512784544570728498) (lf 14832853147) (lf 140204310388927)) (node (lf 1261056277933662228) (lf 68723839311925) (lf 107598678076773038304034852) (lf 3277149)) (node (lf 55528894341157) (lf 125907840344261) (lf 16040943843) (lf 102265050841116)) (node (lf 8707709976289488437388) (lf 1744981) (lf 679987) (lf 126456320278586))) (node (node (lf 1187977) (lf 31339772813337) (lf 123709890928845) (lf 925793)) (node (lf 120409073868947) (lf 139100906021037) (lf 1612353544764842082) (lf 3506547)) (node (lf 6641602578041397330052) (lf 12101532535098593321028) (lf 132507057823917) (lf 109962437656616)) (node (lf 106114751783085) (lf 12618104422856315822162) (lf 958549) (lf 125357748158536))) (node (node (lf 46731190542357) (lf 101717107974297) (lf 123710025162911) (lf 3408169)) (node (lf 12819095703) (lf 69823350956087) (lf 62129454243881) (lf 1409068)) (node (lf 10920940896786848227364) (lf 15705260236) (lf 132507192058031) (lf 126455380754476)) (node (lf 3691421747) (lf 53332287348809) (lf 974951) (lf 138552827412566))) (node (node (lf 7822122132367603810436) (lf 855787295844221098) (lf 1013431976714764496) (lf 3547567)) (node (lf 15101075601) (lf 140200551833775) (lf 132506789404873) (lf 98966247473176)) (node (lf 129205167038635) (lf 132506252353737) (lf 1085498367919587504) (lf 105565330604086)) (node (lf 93091568025198314593337364) (lf 119311441764553) (lf 974905) (lf 139654889193596))))) (node (node (node (node (lf 10872832132) (lf 99517816152213) (lf 123709622493385) (lf 8255135803)) (node (lf 100615985504407) (lf 1548349) (lf 15369789603) (lf 3375445)) (node (lf 15235063971) (lf 1581121) (lf 128108474212521) (lf 116558433779736)) (node (lf 1053937981860438178) (lf 1080987069898653840) (lf 1007733) (lf 125356540198966))) (node (node (lf 900803498022609028) (lf 105015642841255) (lf 1810525) (lf 140203706269886)) (node (lf 12416393367) (lf 68723570810925) (lf 128108474179749) (lf 3424613)) (node (lf 125905692565667) (lf 125908377247941) (lf 62129722712109) (lf 123155772080156)) (node (lf 11745452199) (lf 102762974726248130400518164) (lf 2007219) (lf 116561118134336))) (node (node (lf 14027202705) (lf 3825655833) (lf 139103322218653) (lf 3482023)) (node (lf 12684861595) (lf 106115557073053) (lf 8781695141208057757862) (lf 3473785)) (node (lf 127004935774371) (lf 128107668906183) (lf 139104127590573) (lf 126455112319016)) (node (lf 106114751766697) (lf 9076798002144061571270) (lf 7852564565) (lf 117661971955796))) (node (node (lf 99516339626131) (lf 106115288703129) (lf 1008928926708973726) (lf 3473717)) (node (lf 12953313433) (lf 140200686117051) (lf 62129454227497) (lf 1638472)) (node (lf 128104447402149) (lf 14832738501) (lf 1144046262788374758) (lf 102266661453876)) (node (lf 12148170915) (lf 53332287332425) (lf 7986798647) (lf 138553498501216)))) (node (node (node (lf 11074183301) (lf 9002857885867424759972) (lf 1008925627905638552) (lf 139104127525053)) (node (lf 118209782210711) (lf 68723839311931) (lf 1053968771944571042) (lf 3490133)) (node (lf 12013887651) (lf 12953575609) (lf 1049465172316979368) (lf 131951596797976)) (node (lf 1417261) (lf 14430150867) (lf 974947) (lf 139650191573046))) (node (node (lf 112711552966797) (lf 9076653869361651925158) (lf 68725718556701) (lf 1040497)) (node (lf 1269787) (lf 106115557187757) (lf 8707908163813707907236) (lf 3359079)) (node (lf 99517145063557) (lf 1026932878649892996) (lf 139104396091627) (lf 138548935098396)) (node (lf 16040452263) (lf 8117540287063797563540) (lf 1859795) (lf 126456722931776))) (node (node (lf 14161191059) (lf 3825639465) (lf 8265136760400524181660) (lf 3375385)) (node (lf 1302683) (lf 139100905971869) (lf 1908841) (lf 3416479)) (node (lf 127005875298467) (lf 8560262138234951729288) (lf 9298240007368015970476) (lf 98967589650476)) (node (lf 132504104607917) (lf 9076798002144061472918) (lf 16980549845) (lf 131955623329876))) (node (node (lf 117108257235077) (lf 864792845495894168) (lf 123710025212113) (lf 3408183)) (node (lf 15100780697) (lf 140200686117039) (lf 7584161865) (lf 1867876)) (node (lf 8560118005452542083208) (lf 14832738445) (lf 1974385) (lf 117659824472116)) (node (lf 12282388627) (lf 48933972287513) (lf 17114783927) (lf 138553766936676)))) (node (node (node (lf 92918464454789) (lf 9002857885867424645268) (lf 6376104027) (lf 139104060407996)) (node (lf 1253401) (lf 33539064438813) (lf 107598678076773038304280612) (lf 3473751)) (node (lf 29140078370853) (lf 1613893) (lf 16040960235) (lf 94568469331996)) (node (lf 103915460059301) (lf 14430134419) (lf 1007699) (lf 117660227125306))) (node (node (lf 1433759) (lf 9076653868811560468630) (lf 123709890977949) (lf 1024097)) (node (lf 120407060603027) (lf 103916399665309) (lf 1892455) (lf 3441003)) (node (lf 125906229502117) (lf 15436677319) (lf 139104127639725) (lf 100066832859176)) (node (lf 35737416605737) (lf 9003002018649834291348) (lf 2007157) (lf 116561655005256))) (node (node (lf 7748434236364146507923) (lf 3825541145) (lf 123710025195735) (lf 3522841)) (node (lf 10671579287) (lf 9298010295745849426076) (lf 57731273498665) (lf 1245208)) (node (lf 1035927981531652258) (lf 1794253) (lf 140203907735787) (lf 117659287601196)) (node (lf 132503030800529) (lf 48934106603593) (lf 16443416757) (lf 125358687682646))) (node (node (lf 117110136348821) (lf 105016045559987) (lf 15101305049) (lf 3359035)) (node (lf 12953264273) (lf 140200551866551) (lf 132506789404901) (lf 2080894)) (node (lf 102816082665643) (lf 132505178579145) (lf 132507192074417) (lf 131953475846196)) (node (lf 1482805) (lf 6510288921) (lf 1144050110474928310) (lf 139653412798566)))) (node (node (node (lf 110511187435657) (lf 11437512784544570728498) (lf 14967070931) (lf 140203773386943)) (node (lf 153937533927449) (lf 35738221912093) (lf 130307497681093) (lf 3211615)) (node (lf 95119098552483) (lf 112713432342661) (lf 16040943787) (lf 105563585773596)) (node (lf 11879702699) (lf 102762974726248130400632900) (lf 111830139851395718072385586) (lf 131953878499386))) (node (node (lf 11879456905) (lf 3825655861) (lf 139103322218709) (lf 925761)) (node (lf 837756402579759250) (lf 139100906021021) (lf 1612353545167503463) (lf 3375481)) (node (lf 8412526040113757855906) (lf 114912455614661) (lf 139104396091597) (lf 116559507521576)) (node (lf 132503030849709) (lf 1540295949653041234) (lf 958517) (lf 126457259802696))) (node (node (lf 46732801155093) (lf 106115288719529) (lf 140202833862815) (lf 3457321)) (node (lf 14966579351) (lf 69823216705591) (lf 7047274569) (lf 1474612)) (node (lf 1333122668064743460) (lf 6241755205) (lf 140203907735727) (lf 131952938975276)) (node (lf 3959857203) (lf 6510288983) (lf 974935) (lf 139652339056726))) (node (node (lf 7822230220957885309074) (lf 855787295844221082) (lf 6913040483) (lf 3408201)) (node (lf 864778000343957648) (lf 140200551833759) (lf 132506789404841) (lf 100065759117336)) (node (lf 102816082649251) (lf 123709085524113) (lf 1085498367919390896) (lf 109963377180726)) (node (lf 93091568007182266614972436) (lf 119311441764505) (lf 958553) (lf 93091568007182266614972436))))))
set_option maxRecDepth 524288 in
private def p2447005 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14bc2bd495f8aaa1584396895d8c5e1cc24adc5550912130a4acc457072a0f1a4abc0870071255622c862092a70e441d641c3838600e24a6c52d090a12aa347c63d0d1e1cb24a4c14d09911a3e34788a18c821c7a37cc06f07651a3e34786370e5d1a3e409868f0c621cc2347c4cf1142156c2af85570e56138426984df0e2a1ca439081d510b214e42e686f90c22184c2c18827050e0acc162836307021c8c38e871906ba00e402f81df08360bc40fe86250cd216a42f6864909561c9434783171179228626789490c4617ac39584e109a61c5445087289293133c17782f1007225442be85810a720e0439484e90e41204e40985d90bb617742f087310e561c6c4a487270c8218f438f872d05da23ba4a4c8130bbe1c942ee872b0bb61cc42ec894908b61cb42ad86209027180440987310c6618c4317862d0e3e1c9c396872f12a603ec37c83f107ca1c8c39284571299254e1e989530e4610fc23e80fb06fa1be41fc872092a70fc407d86f8902718041e988130e4a0f7c1f283e307b21c9c37c87210e46254c4ab843f12a9255e23e80fb06fa1c7c31f872c92a71804409872507be1c9c1ec872307ca1be44ab872d0c7e254a4abc459129a2556397863912a703ec38f495183b2071401c494d8b9e10fc308893d8a5e252a409c3d30bda204c39383e90c7a190431b83f307ee1c8c396871f0e5e1c8437c85cf071e24f42328461129a14bc2ab86130c460c2c177857f129f0e0401c494d8b9e209c1ae88f5075924f61c785cf0bda0f2c3108625010a155c173893d104e1094308894b8a7e0d72409c5ed08b6204c396863f0e3e188431281b11295204e1e9894d0e3e18e439786210c4a157c2ab881f08fa034c409494d8c4218942af894b85e2213a4a4c62f0e6217642ef85e10e4a1c6c22d863f0e3e251e1768624928b010c0d280389287022c19983cc928316ec23f8496927f0ce42808334927b036405f493b87160ef249cc49b126f20b40fd49358abe070c2c0468b8d8a1a2a2f1c5e305be087a499c465007124c6494803905eb02c417a827e925305dc494492f864212aa496c5f5046124ae24384ac8d071a0c1aa492985e609f2493c131042524963bd82910ea1248e17c82fb007124863d685390f61247e22d85ed0c49247616f87b490ef07b443b491b82f20a0a48cc06b0896173c1c783b085cb0b8c17249178ea224043aa4915819e23e2489c6330e6123e613f828301a623e2488c2bf0c29243e2d08614921b0bdc118490b8b9e242622582cb0c29241e320863f0fc9241617782f10071240e0b8810102e52406170823091ff052401c48fd90c60e923b0c299053a1d8247dc1f303e2001a476c8ed0eda171c3b948f9835200e247bc539095923d61b483670c2123ce0a6816e91e3157c01c48ef8ab6188a476c5c90b961f2a475c6470d8d23a619985f10799239e1c983b2907720ec25e46d38d721b4a472c5d3064212c2471c86b03fd238623f84d30935237e17685ef0c4523760ff88db905a126a172c2e50071236635486b90d1923460a488d105d2235e2d6823491ab068c469c0d300712346174822c919f07040a48170919b191c33346598c961962408c8110d49232e0e0803891931b3c35248c78246001a462c121041d230e0f3820e9183150430948bf87220ec2455c5d30b5e121c45583b2917b0f641c583a4917717b41e548b98666132245bc1e9116b018c10848b38b9a151c30948b18816019405648af874a22b641086c09157019400346a78d8a1a9a454c7ad01f61f82453c7730a061dda452c071081602b2451c1d50b0122860ea85390af9227e22c8611113b14cc438489b81b6030244cc0710b5a084244bc09b112b19b436a864e912708bc11980dd0125224622083b0911f112c30a488d887e0ec2445c38f079922260f480690421221e03480068ceb192c33a46c38d8a1b0a1d4c827090a12cc19483a910fe16d2442c48309f61312441c8390d7d2206194887f83d2079c003487d81ae0144048464d8c9a1a4c1de487b825204ec003487980d201e4003487783de001a43ac38f079521ce0d8856a90e315141ae486f8b12161425d486d87ca1ee2435c64b0cd521a61c783c690cf0274332c66510cb1b3c3284863908a19a2430c06507260ec242fc0f900711aee27087be8d5f1aec2cf45778d7e193435784be8aeb06d42bb857502ba0454256485d8bce12ec2cd822090b70784110419d805a067242cc0e710af03dc01c4855822e07ea429c11d03f52146075884f81fa00e2426c47f0975212e33586010c961b2a424c53d026e12b2423c11b03f52116324868e831b06740cd81030319210e219843d06b9210641b86be907f0e642da483d8bce11fc08c8497097620ee35188398daa1aba41bc6d50cd920d635f864d0d5e12ea419c6c30d8a19ea418c1df03ba1e4c17b877e905f125c416c66710571ae4354482983ba07f2413c439104b11241ae482385da0bdc16948218d9e1a2240fc43508860d7240ec033006a0c0240dc43f0c2120661628612902f0e0c0eb8580902b078410f4813870600e2408c6cf0d81203e21a835c901b1b04405c6cf0cc9202607980e50071201e090812f000d201627f814d02e10e9e25d859b04390e861d0858b074d200e21d844d06b9200619083ac8fff1ffc3f584d90fd91ffe27284d30fe5) (ReplayFast.packedGroup 6 0x46c3ad441d883a09fa513c5df0bc21e0a512c23f04a21bfa511c4fd0ab61602510c1dd047e1784275811b12b9287e3008a1d93b21afa50dc333078d28661c583a2942f0034258421d83ba087250ac231045e021c47f464d8c9a198a509c149045d28462c0858306da283e28b835c8d271b5434983be941b18d431687fa8fef176c3fb4a0b86ce0d8c1a44a0985d60ba401c466d8daa19b44fe49e393c62152503c23f049e1cda502c2d9042d280e08e81170e89280607d86fe93ff17b431449fd8bc226da4fdc5e10f111aee35d84f509be1d1a35dc6bb0e79232e0e988ca93f317bc31249f785fa0bfc01c49f58c6a1f6a4f9c6350f1527c645086be93df15841ae49ed8c6a1ec24f5c2ef10a127a62ab835c896b168431044af896a168c25749e787160efa4f2c133000d278e33186d50cda178411049e18a0612aa4efc6350fc921fe00d887e93bb164c2c889c093b7120c4e549d98daa19b411049d78a3e061a4eac1790225274e2d085a30296157426249d183ae273e0108170929316842d18948939b008c0b848ad915a0e7a4e5c5eb0ab6130a4e4c5eb091616d24e3c5a1138b14fc30848d184be23424e1c1c7062902ae01e80090156009a4e0c1fd10c60e8a209c5cf08960ed41d7838f082526fe132820c937b0a743da49bb80b6268204cc1fd0cca026215ac1e5056a08524b5c1870509197623f84d712d6197424b49b983be0a240fe49818b9626024dbc1dd044126d62d583ac936710e421248d3846608c40d688d29363175c10985b3076526be02d80a0876f094402f80a0875f0ebc2d283b6935b165c1d145c583ba17124d5c11b03ba07fa4d4c2490405264618c8990934f07fc466c59d0745197e466865e934b046c3f846d38bd2087a362c1cd037a00e2354c6d30d510fd61fa80a08ca71b14329465780b20282325c64b0cad268e0ef811b049a219c0fc49a190ce07f24cfc2c500e208424cec24f0c0125762df895d0c01266e42581fc91d723ac32f46478c8e197a4ccc8410c01265e0a6822e932b177c1c58601115a0e8a1b5c36b0965264e27b84ac8d4b017405046458b8e1a9432286c10c02163c2c8849b11b20e924c5c08d04651e3e2f0878e8d4b171c34486a51315219643286888cbb232432e499188fe12524c7c08b0799263621589889317126c2cc83a493130f9c18c83a0930f022c1184985862e0e823fbc5dd0fed260e27d84ac9303017c1d2497f8bba0fb44bec4df0c011a16052816a8cab14242c14145828a08ba321c32709650d561aa86430d0919263248655014125ee04d86c912f31a8432a481f8b9a121440f4977864a12c24bac6370fd125ce347813302de12b42588369001a0cb24b8c133118d217e074885e92df022c119496d890617c419984f90991085e2f3821c841b08342d3821692d7135c0ae496989c6057a4afc5bf0682257640681fa926b10e44ae49138b96017c10148a18daa1a4a0a1c1eb05c209fa09fc13f0006050a2e2c5c5054e07ea43fc13302dd1c8e06a83a9808600e21a0c3410b6e16fc2dc85bb0b7a1c6439787290e460ea421f88270e4e14cc320895f0c250ea61a085bd0e4616fc38c85bb0e520ea443d8069072616dc1da84a912690ea61a085bb0e5216e439785bf0e3216dc1d489350a72244c39643a9868216ec39485bd0e460ea42df8719065221fc2dc872f0b6e10fc1d58727042a0b144504935868216e439785b70c210ea61a085bd0e4616ec39485b90e5e16fc38c85b7126a12cc2d485af090e0ea443c83b4926b0d042de87230b761ca42dc872f0b7e1c642db85391269257e162871e92bb0e441da49358a661cb441389138c7e1c7c44fc2c50c29213e241832109f212c2409c32706b91a3e2e98133065212c21a0c813099e1a3c39383410e4213bc39684df0e5613a43948483109e1cc427a87150c661c7c31681d50e5e173429c857d0aaa207e40f8610909f156c2f584c3066a18a622d862086831a3c3938813099e0d0439786350c5a18e439687310e3e0df4314872b09c21c5449a88508c53156c2f5858112a20bc422f86288683204c3478727109e1004267889f12260d141a083390912257c4b0872d09ca1ca42e685330955227e409868f0e4e207c44f87310c5e18cc396871f12ba1ca44b1c5cd0a7218424aec37d099e13ac26987150e5607542c0855d10a1227e409868f0e4e133c44f872909ca13ac269872d0e2a1cac1be89350ab617ac40b86230c42038401c489f90261a3c39385cd0c22185444f85390e5a136431f872b0e3e25741868624909f204c3478727099e213c39684e509e2136439487150e56257431f86350c5e1c7c39787310b9a258c4b2c5cd0906158429984c50c46148c256814702960b9c0968184909f204c3478727099e0df442789650e3e18e4319872f0e62259c40f847d08be11644a2835d0a7e15ea4b3c55712c125960758950909f133c2c085830a2e213c39584d30e5214e4397862d0c721cc438f80eb01fa23c2427c55d0ab61cc431686330e5e1c7c40f847d01aa213a4b1c81f113e189418686149227204c3478727099e244c1be872d09ca1364394872b0906257c261895d8bd62572489c813099e258c39584d909c2134c39687150e5214b42c1857b03aa155c489871e92c7204c267848912be130c2f587310c5e18b4396872f12c3)) (q (ReplayFast.packedGroup 6 0x22ea477c5eb11dd2d9622c894a96c704744ae4b6189ee2d7e2418b5d8b9a12aa424c4f710911866226853f0c31038e07880e296b715542448a6096b3155424484c496af17344d8494f94462d544a740d585da17bc18a80d51289276e27b89da925f174c4974b558ab617ac31080e10c452d4e1f185778aee18021d3c6010d7e20dc41c83a696a325045a7c8110c012d3630086bf106e088a34fc86714fd115634f845496970c5c1d64b49822a12c2048c45b078e0f241cb809101ba18925a3c59d077d2d16230835c968722844f34b418b560eca4d4c24900b6219c4d44b3f812608da06ac0d50c491ab618c86ac967b0e4c0034b3b871e200259cc135000d263e2d785a9131d2cde0f685f3029e08da44bc89704392cd6036800696532ca42554b33871e0eb2598c59909712cbe03783b3001a02b2596c43907612cae19186f89537046c54d4b2980260cb2423c1dd108d020621c861480ff01fc0008080964f10ec1ae41638372058a592c52f06b92c8e02f8a7491b3125446c839e9643197c0b146ad80be1ab258fc86501352c76365864b07e92c6e1de8a919522026a4d8c5390c252206109888113612c6641c84bc962f120c26448f78a0a23da58ac40b07652c4e142827d05620302480c1a71201294e5298b1183e602d413f46738da619cc34149018212061a0e1c1d7038523f60f589008d5b171c126811b0d5a166c2cc88fd03fd1ab62e3811b0d592c3e0688090961b085c585c4bf16131acc3384b07875a2c161d88b0380220cba085c10b02a52c0602d82930b7e07f24abc261141208bc118815112ad2bfe0f1825d04652bf608c81b90a5219721ddc59d07752bee2e9832115ee12c257cc45b10d12bde2d185af076519fe24a867f06792bd62b1862295e714ac54b4af1835e054a577c4950b320e7a339c6990ce52bb6046839711d12bae1ed8a1895d314ec296835c95cf0e640f485b495cb11641ae484989062122571c5590afd2b863e087db12da1fca56fc59909792b762ab862095b717cc245814f09892b66047803895af0a3c14a876895ab078410b4ad387f21eda568c2210dc1027e365864b013d2b3e24184f909592b36176891e95970e542da4ac98ba2227a563c48709652b16281832c958317543f7487190e22b02561c35d0a7e1ec2560c94b0fd92afe3bb85390ee510c62a08430957b177c49d475b8ebe14e43ad4abb8e5a14e43944ab98ba2185455bc2cf0db12ad60ef8a7e956717843b24ab183c609641074aaf86be0d52556c067155701cc0034aa9800e07a410a469d83c6096410844318a8e1fb21afc3a306be0e921aac3550d3a10c2553c1b502b9105e2a385cd0c310e361c68417074526e602f89b8876f192c1db4aa58a8e1b724f0c4cf0b050c7618e89e095470c7427c84aa95430b3c30a46ad89361ab4355886b108a07fc2ce89809453045c5144a9f90c62a3254ec6b30ccd2a6e23f84d7092d262602e842b1312299a33fc8c90cfd2626328882113112a66299835c952f046424b4a95845e08cc06e8a938092024a548c8a10c9d2a3e0248006951b0fac02e842b074515ae26184c9035e15aa545c31909352a262f384d7150f11fc25e4a85859213ce2a0861682c713cc0b14a8392961d7a540c54b0a6e0d7253fc5cb00be07f253ec5af078d0a2e53e871705161c7253ec28d053e1d4a53dc5eb0ac2130a53cc7e109d61d0a0cec2bb033929de2b084890a4528f60f98a3d06b929d60ee821d03fa29ce405866e94e31dfc1fc86fe8e271c4c1fc87c490db29c4436870494e30f8c1fc870894df29b438583f90f7529b61fb83f30e0929ae1e483cb0be20cda534c5d314cb12142da48018ba6200251dc36d06d20ed24caca3b0fed07360f582f704f902c615781bd039a02c24b2c5d3096502c6172803901620a02498c1f105051b362d385b30769131e26385a9099502f605e80068d7b14c41ae46b989f6259235bc2bb12611a862de89948d0717a4532467d8d9a1a0a330c67d0cc11a6635086988d671ae435946818d721a022cfc6bd0b3d145635b8514942b098c50a49658bd62592498c1eb126119ae2e5866a93bb16144ee4a6787ce1a924cac3d9132920f626b883c94cb0f6c49d43b787e20eda4e8c50913a126ce1c889b29283134c4a0497f8b7a25fa494c1eb125122f62de88bc8bc707842f148cf84be233a470c5bb11c121262ea884893a713fc4e94a5f85ee297a427c5d3109d24d62e789349113175c44449d78356275a531c01d141129862f883330985297e2f7862a802f005c0b54a5d89d613c43f646d58d8e20ac24e46778daa19da46ac04311a9296e243811294b311643124a5789ea180252ac45b06fa100423e46af8daa1aba0dfc1d1037e00e2529c00711f629460bc827c82f705ec0894a4f8a9214d41ae491783d61d5413082190bea022c48b4a4d83a60704071c0e30071292e1ec83f10e1129262fa808f04611b3e33586008d13106c312466b8d961b0433e86cf0cd61a24466c8cd03f9291e1b6836f033529162af857e9487094412786fa94830fb43e0493f927e131251fc1eb147b05f413e4a3b829e001a51cc55f0c4528de1b1836d0afd28d608d87ec9467042c2da4a318a4a15fa517c55b0af90f3e29e812d095d0f261e485ab079d28b62f88333079d1e3e2ed878e94570fa41f8870a9453) (q (ReplayFast.packedGroup 6 0xc5c5a44bf3863226025f8c31706992fbe152882897cf046c5f34bed8212054a5efc1e304ba084a5eec11703f1261e2fa8986941b111c15f8616926f07e421382870c2d1b561f683190daa1802048c5ed0121246e4648990910301c444048c597ba199a15dc42708f9088e08d89371535086e13285d11189066e3b984eb0e6905e63f5811b0ee902c61118593043500be0cd8639005e1b92053c5f3029e001459b822f014e024a017c1f102f200bc15d80031236066c0588bdf17c62832182c73f09d61f2a01fc03f0049066e01781790006246c15d81f1060a2fbc5f6863d0c7e2a0430b819b088e02c43d54bef85761fe454086170336111c05889070f612fb631f862f0f662f8c3fe49738c7227b20a3c29d0ef900be15d802f12e5047e0a3811e902320444704a358e9228d43bb49318c7a1fe2321c63f0ff10c160f88179057609f414180d9005e000c48d81bf17bd066609385490c8500be0bc800312360aec0f8802f005a0d741728923091a24c406c86b7060a06b40d881990a4513765f68bef0fd613743f64bef89ae139c3f94bed8e8a1d24268874697d7184c1b686148a8f173430a86110a8e0b4a5f4c66503f1246e15d80b911f6246a5f3c5bf151e07fa5f2c05f07452f8e173827c97c3111c30a46cd86521b321b2c58106ca15f25efc6bd03352f7641589408307060c4984bdb8a5a155c2bf4b6b86320fb45b548e391c61b2a5ecc12904292f5e297861697ab155c313418185c6060413e4bd384ae1cda5e8c52b0d170c643454bcf8c02133c2be4bcd8d961b0443589a79042269a562c4b3095a0d9c5624bcb8a5a12b25e4c36d17812f1e05c827e978b146c13e4bc38c2618645e0c43b16492d3e2978612967318fc31c878b12c61e324eac5eb098e130c24588df16d2054a44ac5bb08fe2d3c54b421f912a087a092c1251671047e0f8848b023e275225ec4d708fe179c4d58a9d09791af62a186bc977f10ac030838b07aa27025dec51b05092ede05c842495ef174c57b84aa976b173c21c861096ef14942a08497023a1d8a591c23d1645294e2d18a529537172454d49438bea250a423c23b108d26ae2e489aa9603094458049b9849226e2446c38f11191a2e2e1868a87af17941eb49a78b96269a5b5c5c716ed225e11e88969647172c5914b0d8bce2c320e9c25f03a52a3e2c68b6a94a716bc54748878bae221a526c25f149926a614d89a894a30aec52948818ba622024b9c1f114a121fe43f8972928710144a14baf84be2ed25bdc23f16f5211e2e4884695e7170457949ab847626aa580c1df160126e62e589b8802f072400b499189aa2642446c5cf11192eae2f78baa9327120c4c948f78b9a23da551c48315450c7629d831c957b0f6455e4a8395022a0a4cac9950f1d24560198914931717d44c54b618bea2eba5adc257177929ee27e8b5a8eb714e45b0443188621d6a349c48914f5197e2d481a90362148a24dc17704f905760ae865f03f50f5e1eb838b0b8e11fc26a831909361a4c3514b3182fa0a0a354c3210765183629b861287c30f8405043c58d521832101c3c507860d2a0fcc1f90b1a080a26dc4db114220e459883be974b16a42d084ac962f094436f48b9829a17cc58b441385c207ac11740178256005a0e9c5010be6053419984130992074c0e08bb6868f0f441a383ca882705342808413117121fe283887e882716c42d4814d0a022e9203ac0750825293652680f114112c5e27d8b16977b094439a4bbb8a66184a5dcca8d0e5d2ede2d88a48976b233c0a481c1176a002c0b64bb5806a009c4674a499412292401c416f970e009c0b74a8f875a0ec40088a8e97670b2c22686169727172408e85291725270e16489c2976309441238764949b293418a498d80ba26325d7c397011a0f42543c2bb016a033234cc4d5150d167e11980dd045d154e008832c8a2b0efc34c859e82eb154c0ba851495df0e6c2da46d18d321aaa353c1ef01251a2e30686d10d161a9c57749918b8e26425d6c3b307620d9c1974bab82920bf41174ba982da002c0b8414583da05125d3c39300920ed256fcadf077d035e02880d6974b08bc0b880211411124e24986ae918b079c4624ba393ae18aa5d0c1e5057209fa5cfc4270c292e761a68b9b86d20cc25ccc333069d221e44383b0972f0e042c14b9585c20c5251cc2ef14712e4e23f84d1092d2e4628b856c971f008c0b94b8d804205ca06bc0d7012522361fd888c965f2cbc003400d801a0cc25c5c42f15d52e263f086ad87de13b43564b8782da00fc0b74b8580c2016c383498b83de262a46bc9b112c60a1c21389c0845b235c1164b838c7a18bc3f44aa18ba22a825c0c0cf0751132e2f885010666132a0d6c1a9035a044a5bfc5ed15950dae1b8836a9187175409488c2916b07a413388b480970e64025842496fb045c39b4b7b83ba17844ae49c18b9627025bcc0610d412dde1d2859909292dae2c9859b16d618025b1c5e1047e07741528b62846b09a40e981c1141200e404382349163020c458488b811617d41ff888a96eb03dc5044b698bd62da2326c38b0c992dce2928b71884e185a5b7c8eb0c01255e2f9895696332c6435f4b6d8d9619844b44b6b9022125a5b4c56505de188a479c26311e52be61998af891b70ec41d68059062e236c101481b8b9e206a5b3c2330b66) (ReplayFast.packedGroup 6 0x1f8c3ea838f181e10e4611490d8ba6177c2ee85d9121222363f387f50fba0e3c08589308d5b121c2da410b9472120c2ad84f70b6a131446f810a8bf70c9c2a484ae80eb0ccc2ad84fd13a900fe01f807514f6177c3a0845b0bba1d1c39d85d90c42156c31f8748807f17ec2f085df0bba01d453d81f70b26161401f87af0f521df422d888d0f4e017c35687b30c6a1ec42ad8a5f0f222b5c4d048d783d62432356c88d0f4e017c2ef87a908b617843be85dd0f5e164c2ec85850c4218942b082f70f22235c3d286ad0f5a17344d0828705262f8438f48d7866610044ac835d08860dd423e488d8bbe1ea42ee87af012e07dc06587b30c6a2be43d8403f8c7200fa19dc37d139506de2008a1a807f01d401f863f073a177c2ee8a7b0bb20cec446845b036e2ff4310855b180906de2ee85df073a223402f81b708622be43fa44318b22164c2e688d6836f12442ee85df073a223402f85e10f1630843fc85cd123e0bdc3cf828913ba06dc21384310c2122364ed8c08867729ec03a803f0c7e017c2f085df0bba223422d84010676288c3c687f50ff213f41998c251459288e03a840114f6116c01f805f0bba16442c985d90c42288c1be855b08fa109c22389c105361caa511c1f7007e18fc02f8a3518150cee19d87f5185a1fe219dc40108b616442c985cd123e235c19d87f30f162b841158a2c911b177c2ee85d90fba1f643ed84fd0ab60df44b0862116ca272a01fc6390c7e17842ef85dd00ea29ec04b81f70bb200fc511888d0fea1f743fc8af98ab627fa446c5dd012e07dc2ec888d0bbe1ee460487db09ea10fc2e7881b0c2a150414381b70ead288e2ef85dd0bb2288c3e887f50fba101c57c4a238bba1764511888d88b6188444680cb8b9e032a511c5df0bba1f1c51387d90fb6101c21f88ef06fa0bf4511872308f900fe01f89db08b62cec3e8878d0fea1fe41c783fb090613dc2ad88bb0c4e08ac2624b3b88b6173431080cb111b1f342ad87ce8197116c1c783fb087e223445d80110c2a0124065807a93b70cd43ec89db0fb500fe5c48401173200fc59d87f8973330bc3e64b3b880210fc59d4b898f8e1f6c203803f8ba60c841be850306a60d2401f8339071e116c5cc83b311760024553c04900f500fe4278a23001600fa537c14f1125272e2ad84fd0af501d653d807518521eac4e587c900be17843c285dd0fc61d0c2c9858514de1f845c48a7902361eec0ff89070cce23bc32382fd154e253a537c3f10bc21e142ee87e30b22164c5378a7f0cd221144c083170eb6241a537c28705360a6414487270eb229bc3cc4c2980ea29ec32087a70e7630a4618c6370f6530a602f85df0f5217743d783f70b22163c2c9858518521eb408d84eb0d5a07fc3d2863d0cd2199c3d888451056156c27e8be5092e298421385250b461842614c5dd0f5e0fdc2c8859318620a1c53f8669108a260418b8c2898631734248863d1242184a617c7c70f9e30b619989da876f0edc3484a6f882e0bdc226843b182501d603a8a6f0f6618dc3d54a6f80ea28a632089cb8c721f9a4d4c4fd13950c8e19183ae91d307ac2da407580ea1b6a04ccbb706b901d603a85dd11d101d604c85cf012e1614537807518561f843d58a79023626a4393888f14520a1c0db8758985719043724ac38f6214bc5614075812e29bc2f085df0b9e17642418c2b0f561e143ea838f0b6a07ac0f681ef0f32001c1448329137601d43934c2b890617842ef85cf0bb219043d4877d071e16d40f681ef000e0ca4614c75b184f18f43d84c2189ea13c43e040998132297639d86410e8502662ee809911d31ebc114c6410fc502662f08a7b18420ff41c785cf0b2617642c2833311d221a42308c2314ba08a432087e102362374225872700b60a6c04c42298b9e17643d6877d02362374224835d0ac2122426682290b69297626784eb14ba1e1c612c8ef0ab608ac2634c2386660e3c60784f908921a4c1ae4c218bbe307e3d48acb8c821f5218dc31b06b929ee2ed86f6863b29ec2e6875b09060c74192835d10ee2b2a60ec9f70c4a188c23288f0983716442c987ef0fa230443e14b8997121f2260ccc190f89035606a88de980f176c3a687d30ec6045c6034c198e9a1fc435687d2981b16442c987c9181a1f241f787e0982f035c13f4bf38fc6179c3c241538202054a0dbc117036e05721f7c3ef17e526ee2c98585137530563f387590592184a514c2d1111d1cce5018a290e650c7e164831e97331104417c38f181d139e1c8835c863f163c2c985850c2622cc29285410fe21fec08d84e7105e07ea00dc01b063e2e620a3c1470f191d863b087b3054e1d524dec9bd0ff9304e51f835c98230fbc6088a7e92931404199894882df13ec0b74c1190c62fca008c3ad00220ec2581c3ad076223d4581416f890625c443f816e980f164c2c2805f180e16442c283ef17c92fd6020804702e10fd65fa83f491bb163c2c98585075a0ec402c831711b9303e1fe8800981b218c53f4c0b849a164c2c28bf698131ee43e386ad0fad301e43181fe980b1fac35687be97fb1fb45fe87c09803163c2c28c0098070c945af4c018a52139c54b4bff89fa0df41a44bfd8d5a1f3a0aec5930b0a05725fdc3b1002221da5fcc321075d2fde0508bf58cca07fa5a4c6c110421b2c43585910b26161402f898103fe)))) (q (q (ReplayFast.packedGroup 6 0xe3c4ea862508c20f0c4128b028d7305345d488768ad70e3c27d84830ba61a3c446878d12121ae451185b506ba11844d988fb0ad522360a682ed04be21dc117456b8c4a03642b547e9845229ec01f80970bb2289c0a682ed04be08bc11681ef0126037c312401b829a0e3c1fe8aed066614041e384c90d261184245800700360d72114c2290dc91d3627d84830d1e1d32114c5dd120e08a42f087e9103719043c247e9807e29ec26384ff0ab617640a68b59183a18840eb846106ca0d72263c4ff0ab6289c0a688ef098e2d5417e83350386253a1fac5df0bba176451387d90fba05341fa474d90ee16d224bc4970fda13a43e0474785ee07ac11b449789de13943de43f585360a24392879705ee07ac1fa84968c8b204c2584497857e09fa1fac0d7046d01d62e9816e807f176c01f80750e9a177c2f087410e6e0bb448f80750e86176c3a6803f0bc21cdc17685dd0e8e23bc31e8748863b2c0437141798bbe1baa085c6350f9d01d601f807514f627ac085803f00ea29ec2ef85dd123e1f6431a89a282bb0e54212410b80ea00fc085815d0bbe178418e817903ff27ac48f41798bbe17742c785930b0a1f643eb83f51346046c27584430c8a1f1c02f81ff0cce20ac600849702f21d5a322c58f0b2616142e78909103618543928525050e016c24b882d03f90246199809082bb00fc03a810b0bb616442c785930b0a1fdc3fe87f10bbe046c27587df02ba1f4c60c805f07e21914199840103fe0c5c334866717fe211441587fb17ca300424b842702f21d8a0aec43f0b9e0e3c1fd88dc821705742f085df063a17842ee85d90b9a042c18f83f508b6247c31082ed05e20b9c3c484830ac20d7421a839516fe10942b5c053017d0fd62ef85dd0bb2289c3ec82ed11be29644f7431f8b9a110c50d431d8f1a2b343ee415d8bbe176c2ec878f0fee1f7c3fe84830b9a0edc3e9805f07e2042c398831d0f8a13d41fa831f13ba1d8c213811702ba258c0dc87fa87eb0a1c15288b30ec50c763fb84830bbe1f7c3c785d908020c7427c896d06662bb42b589950a66300a1dbc43f071e0fec2da8bfb1665042e1658be080eb16442c9810b00be0fc448680750c6e1c9c21782a9138101d608583f100be17842ee803f0b22163c2c985850fd20edc03a87e30f0a1f9c3f08a7905da046c47781ff0fca19a4333884510562f946008497084e1d640bcc5250592185a03ac5dd021624341db81790fd20fc42f080750c7a0fd20bcc05f03ee16442c9858502f225d43954075876e1fa4486810b00be178401f81f70b22164c2c2888d00ea18f451a89db12eb2a7c0ff43b78fd2042c1f8805f0bc2177c2ee803f0bb20edc3f187d50f0a1f9c17685cd11be18942b0846106ba2fac2a282870c22109c4ee43b78fd22434085803f076e2dc41f885e10c7a25d43c689cb0ff125d602f85910b0a10c44ed87c1151a219453343b782162dc4486810b07e216442c2848309f225d41a083b7151925d62c885850d822d2441085cd17711fa6486810b07e2017c2ed85910b2616143f487fd0e6210ac54689c10d220a1c4358a5f134a07fa486c03f15c225d42f085dd121925d62ed897495c32d9401f810b15c22c9c5b9839d0bc22cec31e8bfd13961b825b2cb2702160fc402f803f0b22163c2c985850fce1f8453c82cb02362d925b9c3f100be17740fb85910b1e164c2c287f50fd605e416585f916c92cee57085e1007e2cec5938ae102160fc402f803f03ee16442c785930b0a0b2c31e85f9134601d43f68a3516cb07fc3348667108a20ac5f28b73092d2c9e01f8b65164e1f9a5b2cae10216178401f8b6516e30fc402f85dd0fea10c431e87f296cb2c9c59dc78d139624c2593c2cb0b9a184c30a8beb0a662c9a570c10b07e2017c01f85db0b22163c2c985850ffa0b2c52f87f1023613ac0ff8b830cd2199c3fd884510562ddc5b88be494bf042c2ed839d0b9a297c3e286151166109c6034a5f8fee176c2ef87df0f1e176418e8b830ff528b627a84eb0f7926ee4dd87f4821729ec2f085dd007e042c3e487cd0f02272c31e87ce937718dc3f149a38bbe289c4e587da921b18dc4d1410b821629ec2f085dd007e24344d1c7e30f0a272c4ef490d8c6e042e53d810b0dea17842ee803f0b1e164c2c285cf121224343f187850e4e1f8453c82ed00b6046c47781ff0fca199c4158c01092e149460a490d807e173c48485e10bba07dc2c9858507ee26ec31e83f502f2243439543f5807e276c02d83f50ab623bc46f82e70f0e1dec14989a287eb016c0fb85930b0a1f0451a83f493b71cb438d89cb85da23ba4ddc03f0b9e17842ef85dd03ee17644dd87890fd605e43ec82ed11be13ac1c783fd0c4a237423084490c7a27a43f949bb87ee00fc2e7890903ee164c2c2888d00ea18f451a872d121b016c5fb488d8bbe289c17688ef0c7a1f6a085ca7b0bbe177401f85d90ba6243444685e10bbe177401f85d913760fdc4e5810a9377288c3f187d50f0a0bb446f86250ac22d12085c5d30bc2177c2ee863d13b60e3c08587f30e5614e44dd82870c25042e01f85d90906042c2da878b0e5a07ac3cf82931375288e2e984491437151430849d58ac2237a4e5c5e10bbe17744e5863d13aa1e243f988df0a72258c2ab8bb510492756190848309f21d6c49787db113a0e3c21c8c0e9397) (q (ReplayFast.packedGroup 6 0x13b62ad84ec8ad72fac1ae44ed8a72011a214c5d30851132e00d86d68863098c0a6822c88530ca437c4235829a08d2209c1d90b050fd6194813912c90cf61b9833c87cf022c47e43dd88c21882023c48309ee1d6c530857b0afa23d4023838487ab0ffc48c43b7857a184a1cfc56508510dd62bd8229808e15f20ffc11b0632074e2c785930b0a24e206fc0df07aa0f9c3dc40df8f8e0f743db401f803e00e2065c5910b0a0c641f3839e8133098c0a6822d0466235435c407589f621fa00cc019015a2354007816a807f163c2c284ed1515006e12885d900ea006c2ee85e1019600fc1b2878908b6251a01fc03f0036032c03a809703fe176404c8a268197177c00d8075007e176c04b878f0fee1f7c0e980cb0ffa18d43fd84ff175e2142065c5db01961f4c3c780df0fed032e2ed803f00361e3c12f85d90fee053420987a3012e177c3ef81d30452032c3f887c50b22164c6084229850e0a4c52687308197097c0a6898b03a613ec0b78971175e2e1c2d38a48812310040484099829a0bb412f8947045a08bc22f86a6803701d42c885930132006c1b287f70bba1ebc11487eb01961f3402f83f114fe27743348427108a0fbc3df840108b611f41be863f0fe5032e00d85dd0bc21e2403a87f706ca116c01f85d907f60e3c43483cb066e023c065850906fa070c23e84331421032e00d80750fee0d942ee81f7012e032c3fa87af0c761fca114c01b0bba1ebc11486390fe908a600d85dd0bc21e2403a87f706ca116c04c809703ee176406585cd0c42247c3e682fd00be0fc44ee8431084e15a40e4c5330c21006e04c8075007e16442c985d900361e3c0e485e1144e1e041f88a7f0cd221144c0831706ea1e1c1f7877f0802140419989590d2608a41a44375803607242f0878107e2026402f89dd084e2ce43be41c980361e3c0fb809700ea1784513877d019602de31c878c8037026403a803f0b22164c2ec814d016e07242ef801b06ea1e9c3d487b314fe116c33483b7108a1e941f787ad07ea22121bac03f029a132c1ba44c78c72190a1bac5d9007e01d41ba845b076e221431c8c1a87870fc4569401b8bbe072405b8075007e006c2d284c70f521ecc22d83fb0785131e0e480b7098e132e31c84ca8a8f0fe437344cb8ab6190a263c5d9007e07240a680b70036168c263862900e9131e2ef803f0bb21f74214855b13e910a649f84cc8037177c0e480b7013201d401f801b0f521ecc22d83fb071e0f0e45d83c307eb156c4f643c38bbe1ea40a685d9078613fc4f6401b807e17641ba801b0c7201d42c985850f860fe44d0838f07f6016402d88910e5d0f0e1fd84c515b612244218a5286eb177c31c87dc839302dc2ed87b50c721ff205bc09900ea176405b83750392116c310855b0786017c1f885930d3d0f0e3d3863f0f9d0ede2008501066629f426441c98bbe072401f43758bbe01d401f809703ee032c0e4c7a9098e04ae31f87da816f176c2ef87df007e053404c80750b22164c2ec80b701be1f4c02f83f114fe27743348427108a260409583170c220dd43e283ef0fe213ec24189630a6621cc26240df8bb6177c3ef8075007e176421f85cf07f60e3c1db80110e9a122c0038aed160502de2ed85df0fbe00fc0a6809900ea07dc2c885930bb2072406f87d300be0fc453f89dd0cd2109c4228981062e04ac30883750f8a0fbc3f884fb0906151429984b106ba25c422b8395084a02dc2a343758802140419984cb0692256428b822986ea0d7206fc5cf076e16c406f82368393176c2ef87df007e053403a85930bb207ac11b80df0fa6017c1f8869e825717344a487f107de1f1206fc43f0b9e0fec1c785b50916294a04cc09901be17744fd409981be02642f081468133037c3c7828700ea00fc04b85d90bc204ac3be845b05360a6414486210e361d443bd8561088e2f8450685a50a96026206fc075007e176c04b80df137a04ac0e482f7123d07260fb81c915ae0a743c841c987ea1eca095c5df0f520a740e440df80ea00fc2ed80970c12037c0e4891f05ee042c08fc2fd1011042e1e1829b05121c7206fc7b505360a6414487310ec61e8c07986b680eb00fc53d80750bba178411480df0f9a1e243f1805f07e2097c08f89dd085210ac3fa872b0596035206fc2290bc2177c03a8a7b007e025c2ec80df0faa1e140a682ed04be08bc4c5811f0b4e074c3dd816f1819037e2f086e102560fdc114807514f6272c06f810b00be277421489308217042c3e840df8bb200fc0a68a7b04520bb412f822d02560fdc2c9858516d2189406a80df0596232c01c803d02d604540fd895f033b19a402d86488257178401f8a7b04521b8408fc28704be035205cc7850f560a1c14d829d05320a2439387e70eb21e6417b81eb1622047c13f8a3f000e02e435b812b033a0d721fac2890f410f0e3c882930e3d07262ef83f50f5106760e4854b033901d653d822900ea17743f189bb007e17842ee878904be0bb41fb85930b0a173c48489c30e561d7402d82a513410d962ee85df0fb101d61148a7b007e025c2ec87e90bc20d943c2814d0036097c4c580750786272c4ef87e686cb18dc2f087e9045229ec01f85d90ad61e3431e878b03aa13fc2ad8a2f06ca14bc5a286208ad7176401f8a7b04521fa42f0856b0dea0f0e12f814d05da08b411785a70036) (ReplayFast.packedGroup 6 0x244c3a98115023a207c3cd428f851e1b8a47cc1e511f127764ee877691f303cc47c49eb965212b24efc43512c5277638c87f70e9d203e407861493b72c9430949d58eee275438c478f97ae252a279c74f0f1e13ca4eac2bf141a2f1c29f835d088e2f5a4e5c31b07590096190834f06920104012800b00122bea4e4c05b112d26f64d7872693770b3427949ad80b626a643381f8934f14ec25549a3906e22844d149a58a86160a4d1cb470da5221e0088886932f12145e5487f8642141c472887f15f50c8e03783228fef15043fb499580da04ec109492d89be134c3de475d84b62432120c25b1259087e120821f0d49015602a875c927f0b4436e48e78b9a17443b9410b82161c6238bc2bf057a1c5a3f9c5e70fe51b5627486d489af177426b474d8ba224fa293c5d30e9902662f9809882eb149c0ba484d8bce213201fc5f3007d18a6183862887cf17d41f341998ba606622c3c58711cd236e2e488da8a2b179428a46d58b761b5244ac5cf1605135e26b88948e57174c395474d8be61d324c7c5ef1839026627d80988447172411144db8bca136a0bac60502e9225e00b88969303005c53a495d802e2572426c4d7109908d62f98234807f07b401f49758bd22c8a053c1ed014d24662de891885eb07ac17a496f88162caa34cc5e50d3118a6061862887cf09841f348e98bde23a20ccc4870331087600b821c86df17d41b7489188d62242484c5d5121105e60f5817887bb17b41ee47478bde1d1a46bc5ef11ad086e162821a92bf069c5f6478f85721e3a473c59711cd25662fa896e929f10dc5db43b78a820eda28cc519091d25260ee8a7e928f149454d49438886152c30b493f857224e6309861517d6203e297880e8fef111c1688616826b111c488402d805e2ab415a8135000e02d43fb8a87005a23e23fbc437088a1fda2b6c5810b0614bc2b6416d8a12070c499814902d924ce28481c3171a00e2498c4430c2123de2d48522903f14e440f88f692572fc424a492188fe135c54b491987160f641d14917828a001a486c5f3132d094e12986fa921304a4495470b83ca1c2a1cbc53d0b050dbe1cb808d07950636523836f146e06ac0c648ff8d9623f632586a491cf2abc47345218a422402479c1e504f9239e2c389ac87d70fac05041d392c6074c3ad48df8c2a2fac20e844e91bb121425648cd9016269a448c3f714561c1a446c00700da04ec106472b86421cac427487f80de22aa439c5b10425145623f851483d307a4031821290c7173c1c88b2c893b2c1459944998932162424e485f8026001a428c4391025210e0fb8692907f0b44279481183e620fa3fbc1f3016a2cc41ae47f389c212fa3f5c13504291fa603088288fb3128c30947cd92fe0c6440847c9863223823dfcbad00260eca1ebc3d70fe11eae08e81f88d031a04363458f8b7a16ec3e5458587be16fc2c785850d0d1e8e27d897111e51e3e15e874e8ebb108c1cd47318b7a16fc3b6472b827604a447380068c530a34314471f88fe135c579470f8642140c1a4470b8ba20ae410746f98bea022c056c0ad007a234a354c5d30d51042615e81eb02111ade2e684b08d5720e456f469f8b7216ec3f746938b7216fc3bc464991fe08b2321c6130c2a2fac5e087e48c77172c4058821119917e62c286be821317e411b810904f918a608587668bfb0a6c38b45f9846e09f40d381548b27018c59a458f8856018450c458591422af2276c6bf1142132e4f386ea85e718b437a41d386ce074a144c6370ef108ce31b86f483ff0a2436f41d38eb614e41968013132505e62f9815105e608da05cc86303f100fe0028a6e802f005c2ee86f0802f163c00b8a7b0bb216140a6817908b6132c045826308062d9a00bc5e1002e1b8200dc9330c49005e53d803f0bc2006c05c801709da0bb44e5808b08621d2431e8742802f17e42fe803f0bbe176460f808b14ba098c0a684310466262c2d385b303da01d44a18593002e190431e87b109fe026205cc70b03fe19043814017829a29ec2f080b90f921eec00387e1063227dc0e98017023a1d622c9c08b07fe2cba03ac5a70b62053403a88768b0b1b6c01fc03f0b0a178400d8a01007e161453d85df00360bb448f80fb0e11164631b878c8b1f17843704585807e29ec2f0801b03fe29ec01f8b6910b113b62ef89a30c7a1f520ffc6ff0e16272c31e870e81970b244594047850e173445986130c2a14cc3a88803054a1c6a01fc01b007e05e402384030dad011e3728a29019605e401f81ff0c82006c38587e107fe10143e480470f7507fe0bc8a7b0b9a13b448340cb851229ec2f08641120e1e142c78798808f13d412781fe807f00fc2658a7b0bb205e422d86210aca217a01fc5850f5630c402385850f5a046c27587ab0bc21df42ef87a90996093c53d803f03a60c5c06587a70632164c3d240cb871e173c1d9806f00ca001c43b89c8807f011c2c287ad023613ac3d585df0f52132c1278a7b0bb20a1c2c887a70c521e9401f86ab108a032c31e84270f62185c2ad83dd158518a62c287ab0996177c3d485e10efa29ec2c9c333131e26a46134591850e177c3d485e10efa022c2ec838f0b9e24641e588dd0e3e042c2308449054a0bdc60989168b1f0bdc47740478b0a1eac61881790b0a1eac53d84910b9a18f43d889210ab6011a2c2c6410dd9))) (q (ReplayFast.packedGroup 6 0x2be42f685bd07e202bc04d85e10c721fd4010874b12aa0e9a010c91f12460e0c57c87f513fe154417d839d038604d40ed815d0f86295420085090042160c508835301662dfa0aec59b0bc225fc26f8834826b17841f8811f8136087a059c49f1736000c28c40af84aa1b6431f811f016617bc16785cb00be005c50c83f1015e109c226843b0cd604d432087e506ba237c56e862305fe119a09ac43b089a190430087e506ba2944267898f11be08a44b340af823e0fc416785cb00be005c50c860912221d344dc81df0cc619a440588450d8202bc32086010fca161c3ea8963071622f424987e0815f047c1f882cf143224443a689b90cd22114331867703be184402f8609013619043f285870eba14bc13a835d015e057208fc63f023e0b3c02f8a1907e20d04365866b10d6109c48989b90c2a184438e8717023a2aea08fc63f14322f841688135088e02cc167809b057e198c33488450cee04d423585cb00be005c304860f023e1e7c3ed81df07e224641c5835f0b0e1abc13982750a2610641aa45878c0a181c2c3411f888e184429785ef023e28ba307c11f123d0afe0fb891313721e7c3a989630e6502ce31f82cf0b96017c50c809b060e29bc52f83f1120e1d740598427087619ac52982bf0c1e28fc4e08a7907162b2a53cc017060e17b41ae855715ba188c232830103462f3a4bac4cf0c0102ce04d83070166190460f89750f0902ce2f689110c221d74297835d07ba0e5423084250abe1894059830094df1c6c4a4880d0681297e5f08447026a184452f8a750eba14bc53785ab06ba1164063842494eb1e2c4ba87da94df111c30881350eba14bc1ae80e508b22964180855f0c41297e2f6891f08b6034c31081b1060128fe0ee81df0ef50b3e36f8a3f059e190439342cf947e28641678aa1087618fc529cbeb0c261904528c35d0a5e1f92438c89d10e214bc3f649a38bd2268a526c0d3060128fe50c8a3f0db128d6010834c91f302d447c4a2b8c42157c40447eb83ca00bc3f580071622275617c8808937714ec281857a92ab13d427084eb0f861fd43f7833b0ab6255457449018706114422c861f077a228435f8601099e205c51a857a91eb25ec30046578cae085204dc09b1201237e2ab875d06b909c6221854b0c21092647a854516bd026e04d805f0492005c4fa88de846f2a3c4ae4169846208dc0b4827091bf1bac32088de91d307744d048df85b2206e48f86ec9007172c00b865112f218ec36484270c02258c26987e08a43247c514409b84aa026a1f5c05d08561a82146c28d0db1090632583ea82bb11840ae41a78f1a09f413f80d7046e069c404412b83c617bc13e827f0256035c02a82370a4223a2095c1e50255026e04d8a1904821b7a3aec53f089a18421edc3db026a1c6402e86a50ca225e441086c91232180431f842709a62afc308451b87b6189422886830d36192c3528719026a169c31f89d48483146c120875c8f33188c30a8689141d1d7616c85ef0bbe0f6c1c5862508a224ec4508b1b0d7e01741a042418a360b642f785d1059e2f8412089068a370b6428d875d0b5a206c16d88030c7e1e62401c39d0e9a174415c88de8f3317441678aa10c261e645e4879e8f332a842e882cf0c262f14401475d85b218943118a4d10360b6c3a6c6410f31146e31f8a53147e174416c89bb05b6146c21a861505721b8a28dc2db0b5a174416c874d0f3e0ae413e8beb0c26146c3ae474d947e0b6452f874d14a20d742288bd493770ee42f583390b5616b42e883db073a025c38d87890f1601745158a5f126210d44ef8459084a26ec30887870c4e1d4429285730ae2157c26b847d0e6e033c20880bf007200840008b9c92631e2c498862706ba14bc308842708de299e35084cf12cd297e22189c694bb2fac4ed4a2b8ba20ae45154a53947e174416c86250c4629642288a4d14a218fc4984a5187b60b6c341871d11fa1a6a498c78b0aae24c2526c5d103ca2e8415c827d08422fac28f835c948f0b344594a0f97d6283a51fc5d1059e2f8251acae90e9613ac3f745f98bf218024fdc10d000a2bba095c7eb14a1026e1f889fb05b60b6450c809b0ede1e0c09585ef0ba20c1c3118557183e28be52c893186ba186629f8930848317441678618813728644fd86df0c7e0b6416d8a2f0b7a174448f809b120e1904477874304821f8c16785dd09c21c9c500c8ff0c011d7644e8a810a99186630c86150c461a244f44241923e17b450087e48137078c2e8891f0bda09043ae825b028a023c0468007025e084c02c809b12f21b24483864102da1f8c4bf87ba945f247c40d4a0f941e184a4fdc63f13f5286631c86f493f71bcc37182d90c7228bc4fd8a18945f1f743b787970ba20ae40f28a2b8c2a2fac309841d1649286650c8a1b8c821dc250cc6410bda1f9c2e882b9140318943118beb08c227a24fdc91f0fba1dbc3ed874d0f2d203e4078612934b036c210846683a30dec0e889a493eb0f6c1dc8a91099527be1c58b1a837f06fc2bf486590ca2baa480c6330ded23c6312862308be23c244dc42111351fde0bf88088fd701cc3f5476384de08323a3c1e5050e09fc3b183b901ae079413e87510bde1d1c3fb8622856f0adc36c481f978e2c44311827d0736275c08885b48fef147c48047638ec61d6448f87568ea71e7c38e87670fee) (q (ReplayFast.packedGroup 6 0x10dc064821500ae201a064c28700e6019c064800703060d7205ac021050e1faa01dc02103ca0a1c15d8215100e02d458880cd0076248a15dc0210bda09cc2ec827780b227d20e1c1c3098d09ce3ee82a10ead087e02a85b4838700840e181e5050e0e743f5828713aa207a0e1c45b145504d65408a830a5e1d7a02bc0b51622015c17d8094804318cc37b82550042005c02f89f5057500860108135043e174426341358c821bb415f82bb04e60fc40108639026a0b3c2d0855b0c42114424885df0b6e0b440e182770bf10b462d0855b0c42188c2ef838b0b6e174448081c2859f1fd42e88774826b0afc15d85df07e204d401085b709a613b430042bf804218e40ca42bb826a1baa139c135144e0aec02f89f5026a0aec04d82730f050aee010863904eb1bd42e886de84e30654248815d0716289c1f885a10b6e026c37a85d10eca09c413a87750ab6188422883bd0ce622840f086bf0ece18044918277899e205c0cd427587e2134c5a642718136189428d84510ece0784339419591ce2b043bc415d8ede17443ee41358c821bb40ca802102ba18e41f8821f0dea1734377805f002e16942d085b708b6247c31081b104ea100409a88bb0ffe09c456c860106fe0aec3354275802e0fc424b86010d961b04435882114fe16741f7883084e3017c2db809b130209d43c4421f8c7e1dda0cac6390042168c2db809b07e2065410f80170c821f9c2e687e104e2156c47782730f0a0bdc3a689b910161b0430084cf09d229843dd4273836e2522138c21f002e19040ca80210c721f9c2e687e100be0fc42db87e31006134c30086cb0cd621ac2138913023a1d6441f89bc843f06540ae8a1a832b0fc431c815d004216842db809b08b62be44ff86250abe087c02f8981032a09c417b827504e61e7213ac05f002e0fc426988f484e300842db809b00be260400b855f07e21e2440484d3140229ba0cac45b0b4218941f8827105ee09d42e681950f361a9433289b884eb017c1f887a104e7219c4dc42718f1a17343c3421f87e216dc3bc87750b9a17743b984d30c021b2c32586a510121c620dbca73043906564ff855f10121ca20aec0210ba2286209ac5a50b4206da08fc8830c01037643283e0816701742e18b8a8043095401040af87021952010c63f015e0fc410f80af00420fc44838a2900ba030c04d839d061206d432080b30bde0374477855b0c42114413986110a7e29441ee87d50716177c58d40b3813602bc3208309036a00841f8890714520174061839d01661e1447785eb0ab61784310845104e6184429f8a5107ba27bc3ea40dd815e28a42de805d023e19e433d864110421b0c3f185dd0c02133c27084d30e861f844b180dd084e04c431d8770823f02bc51485bd01360c2432087e30bba06542ee81b50bde02bc51480c300ba184408f89f711fe17742de897f0c021eec2678b96823f109c2de839d026a1a243ea844f0d420d8c4f040dd92c614e42578427130902ce057802114520fc402e809b061206d4320890717e61f8c13886130c22057421380b3073a030c139878517e60fc402e809b060e025c2f686210abe09d408f80dd13920c0415c877084eb109c2de839d07120e541d1844f10420d8c36089750b0509ce30f841b146e113a138c5bd032b14e413987e082bb16f4061805d073a18442138135016702cc3ea41358bda1a2422783630b06133c47a411f91760f440488415068a160a010c63f00421bca059c91911fa1a42010ca19004217bc05780c3073a186409a80b311de156c17e82f70c4211641ae852f0912047c3098611067611bc19a857f099a065411389fb030902ce05780c30042286409a86190b7a0fc42f7805d01360e7404b83650672070c1c1815d06ba10d422c8a590c2a184423e86210a8215c4208803d10460d340f18317016616d41c48b1f074904d630c85ef08b62b741ae891f05ee0bfc09a421f8cf6194c35241c38bde27dc4784135886a0e5457c845b14aa109419b80b796c202fa048c3d1068e0cda010c63f015e017404d83f10042289c05b80910f1629d43ed8777043e1a940f086510f3e208415c8b9f123102460578a27016e0c1c30c813501221e0c13881c30f1109c630c85bd07e202bc02e809b04e20d744ef878704e7134c50042718b7a14bc0ae861106fa109c3bf84df0d4102465138090838723bc2f5855b16aa188418081a915ca047e2978a7681230fc4057809b023e0784048879682bb155c29789670afe133c0da860110660c2209ac0af144e02dc1f8805d026a1e0c0ae843513be18543c382bd05721d443b2811d1351057630c835d126214bc49186110706109c53341358c3204d42f5855b0c422b94477852f0c2609e453b41358c32047c0ee81350572203a09ac5bd0ede0f6c3ba411f87e2047c05740b78c720fc404d87dd0f1a024635289a30c9d00861f880af00ba0c1c04b85ed08b6008448f8621036204d4526878b123e116c2f68621036205742b48091016e0d745f581c3057207743bb41c397d60c7c13882b90fda125c3af8777023a25720aec5170a3a184c30882770572109c2da8777071207744e04135923e116c2f686210362293430c85ed08b62b7448f835d016f10d41ca842504f61852010c0210c721fe2010c0af004202dc1f8809b0bc218e43d081e1043d008605b89ff0aa2) (ReplayFast.packedGroup 6 0x194e172827e8c9f27c42fb464396ea0c52314ca63053d187e15287aa839317340e446198b9a2eea149c0870459080614982008c1f17944f386d113210ea645086aa8343068406883a88c1b01b445a80068c0f173c133899e89db0e3c27685b48c0b0f8c4be45fd848a046436a45f9847620a22fbc5bd07e218022f9c2a517b9051614881448be30ae430a45eb8a120e0451a44b78abe0bbc313431f896e0c7a085c10b0de10a8615086f084df12dc137429f853e1bc206dc0db0de1024625b80908493092437845d992b61bc22b6c4b70ad9146625b85188b3b2434378458791721bc22b4c72b0de1074e0e986f0821312dc08445678f461bc20bcc1790de108d611a86f0807f00fc3784365896e0d922b2c8850de101d603a86f0886310c437845278a4e1bc204cc0990de1029e05386f082df05bc37844dd896e13722b0c8490de1157653086f08ab72cdc378455593261bc2290c75b0de1146e4ab86f08a272a8c3784511959e1bc2287cadb0de114364e986f08a1712dc35d4501909e1bc227fc96d0de105460a886f08297052c378414f829e1bc2199c3330de113f62ae86f08983130437844fb8aca1bc227cc5610de113de2aa86f08917122c378414d829a1bc2279c5eb0de113b62f886f089c713fc37844cd89f61bc2264c5010de1131e25b850e898b17cc37844c389f21bc2257c4fd0de1055625b815482af12dc0ab449b899a1bc224bc4c50de1124e26486f0891f130c3784489896e159a241c55b0de1111625b848e886f1224378441989061bc219cc4b70671105625b850c87df12dc2854337896e0cda1f0c8050de10f7627b86f087b712dc28843c5896e17da15fc2e7057d087e0ee823f043e047446243c18ba220621d3c52d0af50e960ea85050b050e8e08b84e116f50e7e1f68a56872f022c15d4161836a05821aac13909650d3617081eb04f90d1e164860c8153216405488d0868b0b2420b433b8566173430a4135887204d200dc5ed120a006a0a2c1df023a051218fc381006a14242c08b91015d0c262f78a3910b10c061598b9485eb0e3c1ff83b085c7140c49742d183ca2f8a167c5bb09d605ca15fc5ed0c450aee4688858856b0ed451d832e8547293c56342a18906260a14fc4ff0d72243214dc5d7065204ec439896485171704145871e851f168444c428d862a03dc172428b8a560f12141c00302522b12051c5a1136901260518049161d09de43f85070d1e231a139c5bf0b761dca138c0170bbe1dba0d3cb930b7e20b40d3426f8f521cec38187af0f5a0f9412b84d68353188c0d4852284a7180c357424180b60f8210fc5c910a50846275860083ff138c0b041fb8cea0882088c115056a04420e8c3810b0107362d382e30935070e1598612834f077c08e829103f5060e0f1825b124d05f613c81a9030905ce1fb860082d318543098beb08722a620a3c35706b615320a2c4e904a20fe44ae412b8a0a0e5a092c3c113e21802088c7ad0eaa046439d410b82960e7a083c2db15a9036e43d884e819b034404940c981921cec12b87028193095412940b591c21e6a04dc1310a0a05ca039c1e304b208ba033c9b70dbd015e33a8ad080a30f94375403b8a6a2372017c813134d00b61b6854e804318cc37b825500420c1c017803b005a18a4085402d804200bc01d828b005a0a1c2e888c100420a3431f879e807700bc010805703fe1b8a017c03b00ce00841438307012e00bc03980510c7e026a028c92903d60bdc13f85ef0c4a108406d889b007228f4028816903a1019e0338021005e00ec05a829b143502d61a087270e321b2c02f824081371ddc14d872c80cf18fc0168021005e00ec03383f10136032414d80b50e3503260108287005a00bc03980c91286019c304877704e213cc4ff843513d1032630a8613086a2a0205ac9dd00be225a039c0670bfa1d3a033c29f05321c6201dc03b005a17440178021050e019c460890680cf00843208727053e1d6201dc02d0ba200bc01082870c2a184c21a863f050e04d414f89390e5900be016802100ae190431f80670076168c2d2802f0fca150441f844d08760d740be85570a4500be506802f150100ee1438be100761f92033c06700761694039875905321dc2039c287088e2834017878e80cf1ddc14c875e80770a1c01d4057805a008414385d117c2190431f864280772f0c30a402d805a1bd401082a30db100b601686f5051e0082016ca29004200b41838761050e00ec01683070042051c02f83f10136225a016c02d0dbd00be22c894e805b28a4010828700ae00b4017803b92522022017c021050e23e40178307012e2aac0928762805b11ac01685a10b4e00841438633012e00ec10c82f70e8e019c150845b034d019e2d0862480af2754016805700420a1c2d3827d02ee202202bc02d0b42008414380970076096c46b82f705ea2c440a2809308b616842d38ba304f900ee0168639098e09c44ea8520805b1b7c51481e500420a1c01d802d03ca00841438307012e015c2ec85ed0bde09cc13782770421015e010839d012e015c0f28287060e084413782f7039a1fdc4eb862b08b604aa02bc02103ca0a1c1ce8307012e01cc033800700ae02d417b826f041e040c083821f050502d613e8bc702222bba02bc9d5123d00ee0f28021050e025c0e185ab0bda17bc05a803b088a))))) (q (q (q (ReplayFast.packedGroup 6 0x5c40e0812302160fbc1848121010e03ec08a80ed026704cc31887de826704cc31883d682671dac3e281330e410a4e0a4885882cf0bb437b413388a61612043c133119e0aec043885682cb0bac1494133821607041318133072e14240b38323116203ec3fd826305da17bc48b40b584e61b2c360886b1192238405a877302ca1ca2191c1330a120c8a0b3c3390026059c191c7cf0c7a03ea0b3c40b064603ec07b834b06c60e1a099c1c10216059c4578673026618a2339c1c10216001c091862987de0c2410087d282cf22bc0b382010c52001a233c2ed13f2119c07d46298216070409183ef0a370c2437b42018c6203ea0b3c10b038204cc1f7800f0026059c13186430ce602a418687bf0d0a169c117416583be080200ec1c104c6059400e8a09045910c631786f687c318bc3e242358836119a0e0c1c10c51042e07b84c50a3628242d88431010e022c01c810b046a0f8407d87fb8c7a18c43fd43c787f60e3c2f683c6919b03e40748038918317b4201881b0c421d6446042d3831e0b4a35dc5cf0d75231e2d088c58c421894460c9f7124606c452646cf8b7e005c05c84cf0d9d22f608b84f512b91cce15f8862883b0afc15888608383070442c43b7856618540e1841d10e107361598b570e660edc0e68858917710642564749899a0f743a443bb906e22841dd822091130794303488785720b143c8471b92061c6a3d5c25f03aa1eac18a45079112001a197c50711c901a62eb8001000a01a444383b501e20cba45cc5f51412284c524479d8ba21e72457c0830575159e2e782b10c21026604c80830acd22ae1bc835c913704745bd483589be20d423e489990321c1a079c0f30071223613388c30baa22dc446436189560d842bd48978a72225a04fc09f0c01225e2ea82b90c25221622384988ec3110c18fc0fd096e1d820ebc1d7063d220e0d1819f11ee2bd243fc75506b921ce220861090cf09940f28315122a232a32ac1cb0ca90f1e22183c690cb0b343094853880211da427c6010d7e20dc41c885c90930f7c3e3484581d603f401c483f88ae11da419c7cf0c2618545f5852f101120c630a8beb10111f8626287e0905b175416289b08ea314243a84823855e0c5440fc0fd05c920661f287c6902f10d4220835c901f17340e94809886a0d72202c40d011613fc19983c902a21012145c6030515201e1be8678900b0df4401c4af0cf303f407586788c8b174c4cb864490030e4421988008fff140c3f3c321105e25343f347f78c5a1bda3c2c05b0f091fd60f184c50b690e9e27b83a6893313cc24c47eb8bda29921a3c615068e209a25ac4b50c251f9e21e87e588660d723f1c44706b90e8651182b1039307241ae40b98b9a2d742568317022a02e41d047e181062bfa3eac05f11c617da080c10102a904f6000800502791eee2c3814d13160cd2277c4ef0e791ebe12386a08f5703f450447a384ae057a3cfc62f0f9d1e761628ab08f1f030c03d47898c661b923c2c24d0372045c59085f28eeb281c4ae477180ba095c58e85f6883f107c2da4423884616d23b1c0210dad1d860758038880b101422d8039003e0dfc1a8475f84ae028224ec38f09391d761bc843d08ed1aae07886aa8eb7130c20c892e8eb3011423b47578bda110c56e46058c0a14bc30847558882185a036c12f00da26fa3a9c2b108ee0df429c8573112a16ac310475186fa160a376c4430c411aee15886148cf300e44a884fd0b01194e11e88e8805f0d5c017462984d218a21f0c26907c1190e13086428c0b03c433c447d8bca1812120c23d048111ee28486ba88f30ddc4dd43cf8a0a0f3a191c40b064511ae3048692881f11ac207444f88d6113a1c2c46b07090e1e235838688cf11ac233447788fa1bb207cc0f90dd903f607e86ec81cb039437640e981d21bb2075c0eb0dd9115e22b86ec886b10d4376443388661bb223ac4770dd903ee07d86ec88e711cc37643fb87f61bb2201c4030dd9100620086ec881b1034376447188f21bb2237c47b0dd90e0e1c186ec88db11d4376437f86fe1bb21bec37d0dd9117e23886ec88bb11bc376445b88ba1bb222cc45f0dd9111e22c86ec8887116c376437986f21bb221ec43d0dd9110622186ec887f110437640ef81de1bb2079c0f30dd9102622386ec880f11b437642bf88121bb2158c43f0dd903d607a86ec81e3101c37640e381ea038c25b8a390b5a0ac407886530abe0afc4d2474f89ee25823a6c533125d1d1e2e685450a251a0634086008e87211c54e884c8e5b12fc381cb0904411aee0ea86ba869f0fe44be42e38a061cac497424b84a2092c38140098a060c84171834f004a2bdc004872b8642102c4554727800a000c03d46858b422d02314c85902921a1446843e18c520f8200dca3900351c764358b008e3706bc0ab47198a122e3a38bc1e304b2084a378c155045d094e0f082528ad3102c2b4429f829a097c0ea89d114120a7a36aca3900711b46153852b043d1aee13489cc8d7310642da46af885e2f42355c0db00d215a2321c6430d4b039c4a8468984ba078c4ca467b8b7a22bc300449989061882180c23709320f4c5a5414384be0acc180814303822e0233cc5cf104e272a33bc4e303aa14bc27b857c8ce716ac2d9885901ee0ba450a4277881609da334c48b098a07b42da46658d9621ac36089371199) (q (ReplayFast.packedGroup 6 0x138436b81cf048a178416682d18b1a1c0c43742cd848a13842f0884e852b138412285e10cb6191c41c86c710de18020e7c3f907e21ba414a82b112c6073a14ac5d30f861f743ff87f8839f1f6c41787c0830314e4281837d0b9a258c2c1857b102e14742ba40e38dae138412285e1039e1afc2fb86e9048a13842f081cf0d7e038c36b829505a217dc16f83d307f20f941a585bb0d46198c0c087db0fba159c292854108a9060642686b50cea1384122847f059a1fe418d843f086610f4397835d0eae1ff42f186330f421ecc1d786df03ca0ab40c08844875f016c25e431b87f21f0c1be85bb07a611dc221845b08ae1ff431987b3108a254418d8b33075e175c02c89ab0dbd0c6e18b831b092a156451842cd88fe16ec27082b10b9e0ad41cb831700b2238424a89ab0232149436f86dd059a185a1a5c7ed0fde1f2c3de87d706470ac42e7838f09750b7e27082450bc217dc300858d0b6e1a7c2dd827310de1f2c35a829d056219d43eb85f1042e0fec37182df06960cfc3f842d1852a138412285e10f4605cc2fb82cf0d3e09cc3e586410f5a2b241e0843910e10a5631e863f09c2091414a85bb08fe213457e811f053a1b7431782d10fba1ecc1e5843085a30fc41fc83d305a21ea43da87a5067e1e9a168c3f105921aec3e383cb0fa50a5627082450bc21fbc3d6829506461ad441c886b0d7e17dc3e582b10b9e0a743eb839700b20b443b982730bf20a1c30a42d18b9e227a14ec8390d7e1ad433a85e107ca08842c68600852b138412285e10b361cb2071c6d701c616e427082450bc218d431686390c6e0a7408f832307a60fe41f283f10dbe1ad435888390dd219d435f87f7052a0b441a0c7a90f621e9422187570c510b46464871f0dba0b043fb8637048a178411081e10dc621140bb82d0852b1fb414a87ac853b138412285e10b3611fc3f687f10f5a287414a40e382b208640fb826d01c61d0c37742958c020f943b087d681c707741228287053a0a5415486350c6e182c3f286a30d7e2a6c3fb83410f5a1e6c07187ec8fcb20dc41c8217109a0b643d682ed0fd9009628180248f77079c5ec47a38d7e073e41c87f2823f091408f418d8a960b240e7818d15091d7616686dc8e5307bc2da4721884e1a82097c5d110ca0b3429b883080eb04bc03a436f88ae0e541b7842501d602fa38ac619102d1c362e7816c82cb059409746f98a0a27aa1b0c3dd0a760d8235cc5d110c91576257855c826f04dc36e46858bae13b233ec13b098625da20bc4170db9098e1c78393167a0cd44b882628a7b14f436e46738fae1dbc3c18a210e8118a6264875d0fc90ede1db835c8c1b110c46043b78b9e112430841958fde1dcc0ca81e5076d147e28b851f0c26169c13e45218b9a0b1413388b5118621ec306820c83eb01340fa41d38a4217344b1885103a5049e09386dc8c0b0a945df45e780421c322cec70900421f1a120c24100b62fa22c2c5e713b1146643585f2825b04b436e4041870a2fd401a80410903240c0ab4175890205d203ac0750b3913261be847689770df441f8604867f173c1588b330bda110c434833f08ed12b615986ba86ab0d5436e416f8f7605340b7449f902a1d9a244c1cf0db9119e22489c4855f0abc36e41a38346188a22ac83d0db90696281837d0b0615ec0d288cc88a70b2436e43478b9e0d1a06ac25f01aa1bda1eac3fb10d103ce3a587410df61c541ea873e81cb0394079439f849e005c2de839e845308a41c2438783c616bc2d5838f07260e4443d84ad0966204c1908329000e0cd41ed814f070e296a211ca250dbd100e374840305961b92201c5cf111d0fbe330830887af18f437943018a4a0c021e5c81b075303f44824397871e0fec1d8438d81e220021c3c51f09350d7e42089fc86970e3c1fd889483e3121c0f885b48663106425884b307ba153a197c1150611047e2f084e1023e0c8e2f084e109750c2627a87a285db0bac18a41a183420c52175c0eb12a104be0a684c9025d0b5e2df8017076a0eb402c83d313350aee2e684090c210ad61fd8b328527024c06b803712d504360f185d70bde16d415886bb0ace043443c8519093e0ed2086c5d703c600140018487021a224c10482b4826b185409a861284c7121c197422786fa03c435583390e1d075e2e686b881c3038411a41c188720e4444a416d8872254a0b2c1d7141105060088aa70761000612f822d019a03f40688001000a05040b5816d004d04ce18a80f505ad04be12f82eb1412232c4e7412388461092085c3350935040e12e81e308061be2056c25d03c602b2054c35f071a19f422a40138bd6004c499408b884a0d7200cc0a90dd617d40458263003221dc07c88d280331bac20181030bea022c131801901f2089c46941038dd617d40458263130e16cc05484030796116c07c86488153190400e86e4814b159c29f852f0fc61d4a043c6bf0bba0ea200ec087014a0072043c39702060aec04181c113ca03b4081808701f60aec04182930216070408a80a908f60c24003812f026502a605480f704c6070415d80830206217c07d810b06720a4c0b288cb02e20fbc1a5838706ae119c3fd410381f602a408583390526098c0b288cb02e2021c1ce81c10006040c082812305da142442c80f705d22eac0d9848906b20cc41c3834a85db0a4c13181651196) (ReplayFast.packedGroup 6 0x63c1984001831e0002163c3470db906fe0df86dc8583208c36e42bd8caa1b7215dc3f50db904f60c7813c8547158436e402d831e00b20bec18f02f9022604486dc825704ac36e403b80761b7214ac3cf0db9042608486dc850717ec36e42278d7a1b72110ca4f0db906660cc86dc83f7270c36e41cf8d8a1b720e6ca850db9072e0c789d68393063c49241bd837a1b720e3c18f0a9d06e629b86dc835714d436e41a5831e15320cfc1c70db900c60c78030830f063c0c34189831e06220cbc5490db906562a586dc827f063c09f418b831e062a0c2c18f05a9060629886dc82f7150c36e41778a821b720b4c2bd0db904e609c86dc82bf065c36e415d83961b7209ac2c70db9047e16086dc822317b4376410780ba1eba058c01704a22c04052c80d0bed0226246817a80cf22cc36e402582ee1b7200dc7b31586159a004c0090036009440d82d909c209142f08b0b016100960128009023e019c37b862f0c6618b43d887910f66174444385f1169e205a033c1e1048a047c03384e11619019e16d891c804b022436f401b803618fc08f86e48037006c03380a5023e04d42f0824509c200940ac86390f5a1da4083884d0bae01c435a86750cc2216c3c8811102bd04d637980a5003604d42f0824509c216e45a986e6826b0574052801b0012089c37485b90269057603386de814b006c01280090c7205a2033c01b0672019c375408586fa140c2c1406780ce1bcc2f0824509c216e45a986e700120094122840d06fa1c3c3368009004a1a8c31c88a90e86182c54d4067814a07742dc84e1048a178450f40578ba616bc4b7872a80371bd43798009004a09140ac85e10036019c2df863302ba02142f1818100ae1ea43dc8797038607342e685cf0fae1f343e341818b7e13845a980fb0f4902162df81dd0012138412285e10cde19c441b880b0d661afc426860103022d4c1ec87bd0f4a02143db41818b7e1ea43dc87d703920fb42e68085106505a607d87a882bb00242708245023e057433889fc82bb191c3598181109a1eb208fc00901f60092033c01b0c360024122806702d211fc426811f0d6a19d42f1863302ba1dbc3b4876707b212b4374415d830a002401285d102ba1ba41ec819e830b009427082450bc206542e88185033f015c3d481c30f2d06165a983d90f4a1e4c44486e882d3002401284e1048a17840b48633030a065441687a916a61e920cac76f16a61daa0c2c0090a72069401241698c6622a20aec37d081a0ac4038847710c603a4234406780121384122858d0b7a16ec43786e90d6a0ac433a8963042e178c16c82dd00cd006e004801b0fbe057400484e1048a17845a987c502d2159c3e9810707b21fc414a818082d3149429c854108aa1fc20aec5bd0b761ba43f885390acd006e00480250036057429c81690b7a16ec13986e910e201c439941698a821b7429c85250012009427082450bc22d4c41e87bd10e2103421a8447099104d627082450bc204d20aec0090ace138412285e10dd216f409ac3d90aed041e2dd847f023e02961ec86e880370024012801b0f8e16f402b80a50c26185c2e6815d08121f5c392884d00c21ad443589aa814b0094004801b0f8e16f402b84e1048a0a1c05287d712c60aec2138441086a1c941ae8485020e1dbc3f480610cce1b3c32383ed03021ee2083c4850aae148c2e68897148e0a0c0c2817d033e189c22e8bda814b0a1c42687430d6a1dbc33a83c105721ea4083879680af149429c854108aa1f5a00dc2bf01490026012815903720f4c1f483f307be190431b85ff0c7a18c400d83390f521f1c3dc87dd0fb61f7c02b876f026a0a1c3a187d70a72002209ac5cf0fb6184c5ab81350a4a20f43eb4057858a073a00dc63d0c6e19040dc83f307d20f4c012801b09220224374838f0852015c3bc876b0eee2afc171405780e2015c35487c28113138412285e105be07740fd40858ba607240b4401b83720fa437486310c6e190401284e1048a178400d8089010a12fc35a8675044202c44fe86f703b6078416c85ed032a1da43d985d7110e1e620cac5ed0c4a11843118195162606ac42c41958f42181c3b340678f5a06543cd401b871e18c431e81b90bfe18dc32083d3004a13842f084bf0d6a1ac433a88c90dee17b41e680670f5a1fb407b801a80cf09142f082a300cd0b260ee8ad0854711fc19b84e10bae01c41d983170686238424a88a50232149413386dd0d721eca14ec2a30db906e63d181b8839f216407384b7147208d448741c9850e0b2442a86dc8373138412285e105a2180202bc1c90a421ec2012c4e1048a178410c86d7037200943d181730b1a21bc02b86b4839320b437241b989c209142f083e5053a21744378998804b038c36b84e1048a05642f081b90b7218d43d187f70bee18e4300834f004a1f3c3e387610f4d00961e98341004a0f2c19c402587a60f1c43680250fb506e636b81b907e2073c07182cd0dd20ac418d886d071a288c0e4431b856220bc19b83c70c5e1c4a166c6d703720fc41fc81cf01c6138412285e10fba1f0c3e8838d105e174c1c7843d06ba0b3439642df8d6a12fa166c1db0fd610c20dcc1cf0dea091427086d7052a038c2f081b90f4606ee2fb86e883730ac40dc81bb071a0e820ddc3370f720f1c1f041b9848a07fc0dc81bb0dba0d1437241cf81c6))) (q (ReplayFast.packedGroup 6 0x2dc27584e9100a1cf20a2c4cf0562258c0978807145a1cf42748744825f134c270874481ff02dc2b780ff0562258c09784df09a621c408687bc825f075405b84cf0cee252c09740ff927a03fc33b81d5016e133c097c8ab0b0503fe0ea80b7099e15bc26f84d310e204342c187bd06f204bc1ae40b780261bdc05b852f0ace0f0439881450db2176c0bb82b301f61b5c07f810d078609bc128884b063909be1e086de81ff1b5c0bb84530566051436c852f0ace0f045ad86df00261bdc36b85db0042045c07f86e88043008439f426b82321f32125c7650f021dfc39b8a3f07da22f20d4c1a90e6d08fe12788bc846f018411f8829101a25fa0d4c1590eca1e043c1824f147e2df41ec895c82ef14bc30b82eb02ed068e3b28b790f0505de422847115c5051620482cb17ad04be2978359090a173437c411186fa12bc3a7410d83aa1d4207fc3f10bee017c33240b7816e24f440b83110c2d02de05b893d00261bdc2ed86090ade0d7422083790eaa2ecc4e38963019e0a1c15982c50db209cc07d86d704ae039418e880b0d8218042fb83d307ca0fe41a58845061a0c4c2bf855109fa06bc3a1822f0dc1039616286de816f24f405b82c510fd02de05b86de819f169c30840b786ba11044b18273127a2ecc36c875505660a1c0e68379016e1ce450181df019e0f4c4ae80fb1485033e22089630e8a07341bc801308ee03ec07584690dae0514058873d06461cfa05bc1cd12c6004c37b81d50ea2160c27180b701f6031e2ed86d7063a202c3608601069e0f4c1e1886d0f7a173c1c7847f023a236a05bc25100d303ec36b401b850e0b2c1e38828802706a400d853f0fc6004a021c11d0bbe0f941288237151e1f5413b4013863e004a010c0b10e71006e00981a900420e0c48288170c22006c2d084590da900860098845038a2912009c0430ace02dc22082dd06f2271c30880130806031c2db85d10886154424188cd06ca1b5c16880cf0dd200843d483e500d1038e39d80210e7d033e168827908fe0d94372859d04aa20d2063c55f034615fa05bc1a9018e0d72009c043002602da063c0430026111c21a80b78eb2231c30840438a7e14e400981a9016e031c1ae8447086a070437384770eb2010c37440c78352031a05bc53f002606a405b80c78fc6205c26440b78a7e06a43f1801303521d4c1e186d70dce0f8c1f688170c1a1f1a045c4d30115010e1b980431189022e2ee85bb16a101a63b487a709a6017c12581bb0cca046c08e82bd0e75004e23980128087258c24c85a10c221494377847f09aa171c18c867e8037189431385a10ae61842009c46f0352004c31286270b56157c00d803908ea033c4e3808a803700cc1e9801310361894313801b0abe15442f785ab0b4212640d4847501ca2334021803d12c6271c30886150db21b5c1ae81770ae20a1c0108255084a1ba4078806904d605c414c80e30eca045c4d64069857201a405f401b8abe15442f785ab0b42126419c836503520b8c40b87ad0f521df42dd89c70c2211fc26988cd06ba14942b886d7084a091c0678601106a00e436087a5007a23244954013893218242b780c7006a044407c88d501ca004c3d3831b0036043407f40138db21b5c24c82e30f5a134c2dd85dd07a60e7402e801305ee0b5412388f480270e7436c86d709320b8c3d684d30352205c019856f103a1e440588769025e174430885251586004c2008395066e02dc2124013806a0ce4208826f04b6004a088c0c70222008407c86d68223031c07c81a902220cc43744111818e00d424c81a90a7e05dc1ae80e501fe1ba4086c6bb04f626ca07fc81d0dd21aec19f80f10722043416940c78352044437486bb0ace0afc29f80d301fe031c4d9835c822306a440b84990dca008436b840d0dce0f4c4b188c511aa18742bf81110a4a183c37742e38352258c16e880884f30b8c3d241a98aae06a431383a90a5e155c0d486210c4e12d42d4852304f2197c2f78a4c8353155c29781a90afe220c39141a988b214bc22e83830c2200e42d185a1035110c62ce87a88223044437544038a7e11042bf89c703461c8a005c5a70b62002c50b43cf802e2aca14cc7370e7a1d1439d873505320f3a03bc0770db10fd65a1868687c3221437b43cd8f121bda108c5c9002e093c10840ef81de1b62035c06b0db104d609a86d88603173c180861084ef0a641e640658ba60c8413b806507262c521e7c4e911350f3615284030db1098e2c384cd0832149c3478262879710fc36c43c780b61b621dbc5d50f7505f607a86d8821f043c0be43b3903e0bb21d7c1e70d590cfe1e383fb067e0cda174c53d0aa9013e20c879d0d3a1fd4027887a837b0984229885905d206f418a436d8b4e09fa1b4c1770eba1744309434790722a24377429d824e0a7219ec31706790d162828baf10890d0e078837d0ba6140c190870f071a0d0c4a6835d067214ec28943438ba61f9a1a0c1dd0dc10a36156828c82f705ec1ae428d8d4a0a32198cbb5076d0c6e0bb856685c71c1401087b682e312040b840af800a07bc3784013806602bc2f5801317350b7e37086e5003a1b6a16ec5cd0a8a21ca16dc63f0dc90b563be878100421bfa168c7cb0bce1eb2149c36906da0eb2065c0cb0db904be09786dc831b063436e418f831e0a4a0a3c18f028d04ce0c78132859b) (q (ReplayFast.packedGroup 6 0x13ec37b42e785ce1bda191c55f0ded0c7e2ab86f6863b120c37b42f785ee1bda18dc4f30ded0c4e2f686f6860b17bc37b415b87fa21d20a1c15b028507062f481c0808716ec02143018b8e236211dc23b06bd0bae2d2838685cb0aac35742e3849e2f9a120c01d068908f611e824082df00640b742dd8bca20d216ac4f50ee10b4e2f085fc818b10ac062404f858a013a168c41906c10b1e22982c6859f130c20242c987f21d7a15ec5dd069d090e1218968853f095c16742498b9a0922126c5cb0fd1033e12680ce853712943ec42998baa0eba146c5cf08cd01d612f8074831b0d640c6427b883219f213cc2ad10cd09ce1ee83a682bb12143a6407980f20a6a095c15d025509be21a8ac8813b124404e42558b9e107211fc5d50d11060e2ea818284530954123877c82171064355810a83830f941dd41b380021bca032c7a907821dba02bc05700c9006600c858707720cd20d0c6cb0c9626ba0cec4470ded03fe183863f0c821bcc07f8a188337173c309418b8ec61ba20bfc19506b905de12c81e300e6068411840c580ba0312017c5d306b200ba0b6c6bf02cb20dc0a2c6e1002e0b220a1c1150cad050631a86f2827f110c37b410d87e608fa068c2c50419033e02d85f2819b21c430940c7845215ea05ec267051902ee1c08412816f121c09488e4814f13f442240a592be148a04ec87115d21fe2048c2b30e2a0cea047c43b0db101fe2eb83910fe901ee00087c2809b054424b4031804a2112009c32506a9004600280930ab5000600986f700f61b5c05b843501fe2b2400889630bb6034436c80d7013a0f0c0188411066a013400082b307660b9430b86150472168c2d0836d084211dc2bc8573091e24b40a24001813a00c419a80d10db2004c37b85db00f61b5c00880b7086a03fc56481cd12c6000430b86150a4a168c2d0884500fe143427e848f099e059203fc0b7086a000430b8525013a034436c80130dee176c03d86d701fe2b240088731039a258c49681650f562ec436f82a500fd013607e80fe8003013407f830d0001013618980fe8003000414380ff0622013407f8845016e10d430885a1019e00c404e807b12c608c411780cd029211b40524001850e00c404e80d10db2004c37b85db00f61b5c00880b7086a03fc56481cd12c60d6c29280eb108a0134047892d00020592047c0a709fa05440c581b2809b004403d86d7013a0f0c05b843501fe2b2406886d901ae1cc45d886df147e2682018c09d00f602dc21a8457072a1094026803110fa11bc535407f8dae176c49681bb018e1b043b986e912361daa018c0d1016e0d5c21a80ff039a01341c18031072a115c212896300220274195807b159201fc04782b301760d340a1803902fe04fc01480150179023e02680ff016e10d4068846f06dd013605b8435072a115c212809d00f603fc4b180eb108a03f44a8810d009a14943088617019e02942d0850d062222e443e8090809b04340a080ff013a02dc21a801100f60e5422b842501a21b6400986f70bb61b5c56481cd12c60594271833702da08e45d8804d011d05b61e18ac901ae0512086c14101fe027405b8435002201ec0758951108a0e5422b842500261bdc36b8ac901a21b6406b85db0e6207344b185830cf2149419b8165175e2ec443e81bb07a21b2c36085a110d62084464861501ea0a1c15980c7021905965ad812e8283027405b843501fe258c267892d0cf104be06b81bb0d961b044358821119204bc3b685f30e7d04be08682a51406244a086c77316d61daa052c5830afe131c27e409d816e10d41be809d08ae214a04ec0b7086a03fc564801100261bdc03d86d701a21b6406b85db12c60444052809d021a0504097814592f606ea0a0c37d100603fa052c07b0dae02dc21a80ff15922d6c0a08bb0813b004403d86d70222029404e814186fa01ec05b843501fe2b240e6896300260754284829f02ca15b4000c149000104461f88818813b02dc21a80ff1592004400986f700f61b5c06886d901ae176c0e68963013a19444bc880b0d9206ec08887650c3e1e1a088c0b7086a03fc564801100f61b5c06886d901ae1cc40e6896317de1dcc269880481eb1db43c082771051027607f80b7086a2b24008807b0dae034436c809d01af017402d876c814b149406886d900261bdc2ed807b0dae004405b843501fe2b240e68963012a201436f812f054a280c0528912812b1cc43b687cb012a1f1a068c0f501fd02d61f880b50ede066c327893a816b0fc408e80b509d62a3c3ea40b58e721d04148864d156901ee07d80fe809b03fc15983b2802303fc07d80110b9e02dc21a896306ae0fec191849c802302dc21a80ff15921b5c58b80b7086a03fc56486d700220f4c36f80ff0d760acc48586d9033a0c72008c0b7086a258c07f8ac904e6004c37b85db0dae1aec159828712161b641c885cf039a0d6c0e0816d117e00440a0837d062e0164393807b08ee03ac07e8311061a20140268445083e0f1432481450dbe0c745018667016a20ac300830107ca1f5a047c5f507a22d8404780be819b033406b8399084902561828042809303440248397012902de05b80ff80260f3205bc0b70ade03fc08884d30a1604bc43882eb0109044605b80ff028a133c0bb85cd0492203c088835c82ef03fc05b81770e8a2014516417781fe) (ReplayFast.packedGroup 6 0xd5409f847308da21b42bf852502f604cc05180eb048e1dfc17286e90bae02cc2d5835681d71bbc2e087090dfe1c0438281e10c060b9428a86e90712175c059c293160d028e43686ef08fe17742e083f90d7e1b0441088c9092a0c5c075819f01661ba40518356833f170436088c9092a0c5c35f87830f2e094c3018389037e175c1d6417b83aa15fc1aa819d02f5047e377846100a218d437980cd08ee08e41328269033e2114191818106aa04fc08f419f88c20754422832308cd03ae41c87090d321c12018c0cd04f200c4075884501f600d40c084230362047e436811e806305f413c80cd04d200c40cf86df0da221140c08a70833f05f413c80310472033408fc52b0116047436f40eb833e0b02018c2af006209f407585ad08ca047a025c43307220ebc02580bf0849073e18a80eb128906fe3e387b9085e1a2a0c0c3230799047e157803104fa0a040f980c080a31bd402886da813f133c269838280a3027c238846100a20874238809f0dde1184028863508a204fc17e811e82930c8c21d411f84ae13ac2dd87db07ca177c08f405188c211d431a81810dde118431a8257023213ac29585bb08a20d3c09f8a27037e2544028878307ca135c300831d02921b2c1f7877e80a3095c08c84eb0a5616ec221805109ae2a3c30081490d961984184843f0f7106fe513825709d616ec3ed83e5023f180435f86c1114223241de859915e5027e36d84710c6a047c230821d013d047e23084710c6a027c08f86df0dde11842388635013e11b4422834f02fa047c09f827104ae13ac04b811b0552016c0fc8667101620ac360821107f20f943ed8323100a251c0df409f8dde118423b809f03030d54422855106460cac004878a813f0d3c0ce884508da027c17d878a813f11b409f8a2704ae13ac2dd809f069e073c0ce813f07ca1f6c221844502f706040bd447788c211d607e83d085fb211419182fc88e3086436b44098636102210cc0fb08c1059610c81650b8911a618d834d06ad119e1aa8445033a089a22bc19d06b9095615688f2823f047c17c415b869e0872024c04902b5009608f8025108902a6054868282d3159c0ca81b902d209520b2c1650cc509561ae819d04aa26ca1fec00106030b6c379418b83161b920d8c13f06260ff40d8835885cb10bc15582e50b2e0c0212ac25508ad11960ce835887db078421f416982d21aea17fc3ed0de503e6182835b06b203e419582ff00710c06295831917a216541804463863e0ff2171c3f1023613ac10886cb0cca21ac29282e288c303fc37242fb864606040bd81be836306c417d803882930744210409382ce097c00e830501d621140a488d1045e07bc10e813f0125116e19588cc88b30d3c1ac40cd83aa138c1c140818b9e0204066445781d202fa22ac2e706ad113e173835886170c2c1ab444d8e3615f2225c19d0439111e09f8354888b11b42bf44438aa2002418e402583ca009221fc2470bc20f9450f4383863a16041c18420870311441ca42f982ce0c140bb4147828e0e1a012c2f900490496211812486170f4418583810afd10ee0b3830506ad108618d83d10811107e09f8358883b0c6c1a680a50935104e20c831b1176071c1a68411891e0ff419a4409863a0d5a142c01713390096012827c80670a1401980c08243079c0908214880b139437943ab8756154a006ca0b001905160a286de87eb0fd405942fd860a0bf41ab4351908a0bbc1a844038bbe0e2c456860087fb04fc189835a87ab04fc18983d487db000437a43c387860fb438243fb86360d5a1fcc69f10da18021ecc0f707a10f4e15f888087a30bc41778038879b14241be88a2878f0f841ae43c58c721b921bdc16706a3211422f832306a90b4e2ea84190fe90876182816706b107260e48bd30dfd072612282470df5037e1d9831b063a0d5c1ad82f105de254401c835101be2b241e0841b1649037e1bd83b3063a0c6c1ab82f112a20bbc01c835103a2074c0b382e705b20d6c00083c50e620f1c20d833f039a185c30a833501be14942d1848f099e138c0e483cf069206a430086bf106e087424f41c9879e0d2430086bf106e0724374876b0ee61cd41698764839308740e443c787660c7418d835705e22544177803906a20d741d9831b063a0d5c178895105de00e429780450afd0f162e7808113b50dee1d9831d06360c341ab43518a7e0dec2bf4349940e1b7a006c349001a0d421ddc3e910910ee62458a328103173c04041d38002074c29c83dd049213dc063408f8596023c30b43b38c6200021b0c2cb06c2185a0e8c4af03a10e3e0f582b304fd06b6117859f035a0c0a0adc38f07f60c4c09f815b14d50bd62e7861480d701ac17a43af886622fa1d4c2f706bd0e9e1b0807c872b15441aa40558b6a015413f407d811e0d72001c00300f906060c081be830b0c8c1ab40c3818606121c3c0c3089d01f6061807c8183030c06040bf818602fa1bcc93f0db10dce20486d8805700ac36c40ed81da1b621b7c44b0db10b2e16586d885870b0c36c4361889a1b62181c61b06050d7e31586f686b7188437b43598c4a1bda1abc6230ded0d5631386f6869f116437b434d89f21bda1a5c4630ded0d162b186f685f30be437b42fb85f61bda178c2f10ded0bbe17786f685fb0bf437b42ff85fe1bda19fc4610ded0cc623286f68657)))) (q (q (ReplayFast.packedGroup 6 0x3431686f3001a0ecc37a402186260cfc1ac401d864615f2006c01d0c6e003200ec0210dea0074006836907ad008601080310de9010e18d8437069a125a018c01d058e00c2010c6f50dd21bbc0288043004213ac0ac800d003a00c405e830502ce1b5c10e825700be26241f5876b0ede18f419f83310eee01b40e6808f070e00e401e818d06ee0d9c101810880431ba4006801d0062114c37780bd0dae03545ad87350116087422980d502ce0c1426983eb00421d041c78109011a0cfc19880c0817b003401888ed0dde02f4045404380a21b7c0628031003a034400688ed0dde13ac08d80430dd10316018801d0db609a406240d1837a08e41a480c587b207ea028c0510de901b6113806c80a303cc02886e90dde1b7c04f805f0dad014601888ed003a003407980c501be014436d8891026a03541e784230c021afc41b8144818b00340798031003a23b437780c50db501f603e8614818b04d406a80bd89a6177423f889108462c64300406d895e02ec210401d803a01b204fc2510dad00760068031003a022e06f83d6803b00341198031013e1bbc006801d07ae17742dd82c505f20f042928ac90a5e022c49088c90d820a7c37f8827048a224426b408b817a1b5c36d83f7078214bc26985bb058a0be42928ac904ca086c0ea831507a20bbc01e815702d6274408a808b048e209c3bf80c50dd102f61e0852f058a17445f5807d1591027e377801d001a1b7c2ee84d30b7611fc36b8251163205ca047c2ef0309007600e806d8466003200ec031003a099c04f86ef0ba20b1417c808f01d601b405e858f0de61b841228afc817b00c41628ac90ba2099c00680710c0e0a3c06885b306ae0d6c06987bf07fe08d2036c01d0db600c41628267011e01b4076408f87b21a9418a401d813e00c400686ef011e0a2400e8119049e18dc3e183f316da084200ec01d0c6e1d2a00ec289003a134c37383f301da2d8c2c8408f801a18f4018809f001a1bbc05e8159098e023c3b5877707e6146c1a4876504d6135c221876d0a4a0a34063408f8dde046401884d30b76027c19b847f001a093c0478043023a10ec28d85510f821f3c16e888b0fb5023e37980310596093c0ac80970c86023a05ec6df00621bbc006809f09a603b437383f316c60c1c16f409f801a18f40838031001a1bbc079809f0232039c05e86370ff102f605e80e50a361e3408f877a81cb039412285bb12421a8c37181e10b09039e13385d115920b1417c812f0f16297420d83d9062a0d540738944825f0f0429282c50b76099c122865d036a0f6418a409f813e1b6a08fc297085a0a2a083c00d0c7a00c40798107023e048621d86f30646216208fc6df023b0a9437086ef108e0d1c33141078062027c07986f30a3600c43798735054a1bbc269800d0e6e1b445b1821f0e960fa41ef85250dd21d042e78bb5051a0c4c309835d063e0c2a079c0ed0061023e01882cb0dc2182400686ef0682023c1f483df04ee03cc11186e90a4a066a047c11d0596177426985bb011618045bd852504760a441b0808f0c261ce41ae85a1063e115204fc00d020e0f5a036c03104d200342e882c5043601b4283809e820f1bbc018802304d2007423f81d50a121c640b88115064615f429284d30bba20ec4a040c588fe263418c86910d1a196441587c9092a064c0c880c481cb14ac37a40e186620d6205ac34b070d02ce0908aa880bf017c17140a3863a1024070835a813f2fac30981470c29025618e855c80870fa4030842b179a0a12018cc2b001b1bbc23080310002003402186f3012a0b14238845305661b8c4228093061a00dc07284d11762069c2dd876507da1dba021c00d08c202cc01b8043060a087421d834f0432027c0d78844813f08bc353822c8087118401880b3006e1bbc05182b3058a1b8c229800100a20d24238809f0ace149405a80430fb621140d380e586560fea05ac03108c20394051409f88e2118401880a3058a000402886ef0b7602cc01b82b30dc6114c143809f0222078421f86728167118418680a3801a00c4230809588ee073c1aa835708be243a006c4610622118401880a3006e003413286bb11da025413486d704be08e400086ef02fa035c02883cf0222180435f86cb114221ac30f80f50eca1dbc341810708a2109c4878358812b00c42308453061e211404a86150c2e16840ca81b908ae0d6204ac45f06aa0d1440b400d8472118408f826104b20c4401884610dae1aec0b3844b087600dc10e834f026605f400080b3001a185c29286ef11da114413880b501290036230803102ce00342348816801b1184018821d08ba101c0998167006e000437784dd082a0d9419c800d025e14a40d940eb81d6184a099c461006210ec225821d08a6117c4228617068a05fa075cbeb01d5047e099803108c2086411c80010dde047c18d826d058a1aec2c786f315fa1b6a08fc13300621184051821906ae000408f844104da03ac1e0413380621184051821908a6047c21a845f06aa0d642d08a0e823f2b2413640eb8a2e0692059c51f0166169c1b6827d000b030400281ca8167070c5f581a481470c3c230409f83521dec148876480a31014377403180621bd201bc313083d00c60288461012611dc02884610dde18d437981d5019a027c018811f05da211407d8287006e0c8c0c0817d06a2) (q (ReplayFast.packedGroup 6 0x23204bc0ed009e18bc0cd408981da025c0cc81ed029e049c04484e70cd1025e110827b04f2131459e800703de075a01dc0ed044207ec05381d10266143c09e885e8057025c18d8221016e00ac15886bb0ace054c0c680ff0dca017c165835d033a02cc1ac89b301b200ea015c63d00560c6c060800d0de5020606f8777058a0202060c10704c2084404e8391126a075c0078105040e23ec0fa40b780561bd2052c31b04421fe418e81fb04e6031c1ad848f013a0cfc19a409785e6014e318803c808709841248229007f06341ae403d80020312015c60900220bcc0158637007a010c07f877d00a600fa03bc11f0de5014e1138049028200be110802f02060f1c231833480930a3c0a04043944a04540b2402b807a18dc179814103f60f84015403f81ce27ca01ec3c5007a18dc179803f01ce050201fc211044e033404b403d81da0a0c0a0403b80a602fa015c12d044203b40e7813303620d340528042802b00543794029822e058a00acc2109dd004602486df03a61bd4076801100e208d45ef81290525004631680150442078c0148129029e00ac2628637002200ec1a68685021500ee0f1814f044204a40898029098a03b41ae81b1087a0ad401f810b04120cac0c482f7182e156a019c25b02dd0046262814f03c608840948113005200ac31b80330502030c07582f708b20042019c0ed00ee0f2c1408397056e042c195834d031100ae04481568053088403f40158c5a21e401d8637002a04ec1494015805608840f184c50166035405b80ed0306085406180eb05ee1fd41c98257167a04d400a834d177a0ea41a780c0802b0d740c7837102f200540c38033005100ae0688393167a06fc09a822103c6131403b83cb016e03b41cb83350306084c01e81a7005609ac1a6849b02a2089401c834f06bd00f609a8015007a00a201dc1e301aa13141108137007618dc05981570322095c0cb415783620d740ab8194816f03b410c80b704da0a4e59e80d083a71bd402486df0c5a13140b38073029e09640f182310c6e112c23481b101da21e41ae8717087a2e9c0df400d83a60032068c2d3001902060688080805f00bc006429187420032147c3430019002e005800c8123024400640138026003204ec09d00190a2e366800c8217042c00640198032003205bc0b700190a261d2800c85070ba40064281876e0032131c2630019015e02b800c809f013c006427d85360032120c241001904e609c800c825b04b4006427b954a003209bc1370019019e033800c8197032c0064085810a003213cc2bb001909ce168800c824f049c0064271882e00320b7c16f001909b613d800c83e307c4006426b859a00320ebc1d7001909863ad800c84bf1864006425785d60032129c82d001909261c6800c848f0b3c006424584e6003211fc6cf001902e605c800c81330264006415d82ba003211dc94d001908d611f800c845b2d5c00642298e8e0032113c4cd0019088e2b2800c84431064006421f8492003210dc51100190866261800c84231404006420597f20032101c4ff001907ee1ee800c83f30a7400641f396ba00320ecc33b001907462aa800c80f301e40064183830600320e7c2210019026e04d800c825704ac00641cd88f200320e5c2950019071e4f5800c8383242400641bf90f600320dcc6b7001906d6214800c8363204c0064047808e00320d5cae9001906660cc800c83532e9400641a786d600320d2c9630019067e44e800c8337034455f419794d200320cac9650019064e06888a6832306ac006418d8a6600320c2c4a1001905fe251800c827704ec0064129825200320bdc503001905c6192800c82d714ec0064157832e00320a9c5450019051e254800c828b129c006413586520032099c4ab001904c6259800c825f121400641238a7a003208fc5050019047629c800c823704c400641198baa0032084c5cd0019041e190800c81db174c0064075801a01d412f816e80931bd402483c481cb003403885688093003436f80490832174c316831b0dae099c31b83d3027604a44468b3d040a16d206dc88d0019012602486f481ab003418d84190ba60f7418e848f09da16d419a839301b502ce00685d3033a10cc1c88122812f003420c85d301c9012606a86df0c5a041c08480490c72003431b86ab0a8e16e4114877d0f4a178452b86cb0cc20cbc00684190ba627b41ee802f132e0f1a024c6370db6003435580970832174c266813101da12c419a832701d6030c05983ab0091042600682a312e500ee0068137063610642e984cd0d1e0a0c01d835d07222b9c14c8006820f00342e980770c6e0f2c3558397066a0504081c00d063610641ee802f0bb20f1a076c00d063610642e984cd02620a84258848f064e0c741a681c68167003420c85d3099a1a3c09880b281ab035431a81590c5a03b2079c451038103b607386f281d7003420c85d303ca13b2073c00d08320f7418d831d0842125c247835b006a07640e88153066a0cfc32240d58c6a0352072c4b1064e104a06ac00d0de610643a4802f0c5a0c6c18e8421091e07641ba81d106b60cd4296833f06b90346248800c818b18bc37940bd83661de2047c257048a1bfa03dc07b0f81023607f8768806318b417f400d801a18bc018406d84ba078c0818959029e164a02fc2b305e9014616286f48063) (ReplayFast.packedGroup 6 0x4c374842f00ba00b427086a10dd500b600380130dd21bcc0108039003a17741fa8740802318d4379862d003208cc008802d00dd0046003801304660044155802f085e008400e85dd00662e1431d8695099500e6119802c8067001c11980130dfa1dbc06b86a109c200b439a402f800e177411980130e0e1db43e78251002200b439f84e1019e20340dd402d83022112010c233003f03f41e88036803b292c44c40198466012200bc0bb07a2038400740058626079415682e7089e115412a827f00420cc4002401590161b041424013846605f2008c17b0095003e4a8801d00710036097835c800f005c262800f044200ec084800d009e078c003802d0116097411a807d0572004403a832d0032004c08481e304ba01f426281bf041605fc3f0802f0c221304203835a80270424036825d01a2003c0f4806b073500460f1825d098a00440df87e10106054411880d30605004612e81e3098a08845ef80330b25001e00b800d002600ec068838903c6042402784c5001e088410c826d002200540d98019062e007c12e840d048e00bc031839b037e001c035870b0067053c0d6402f97be02b404181be803f003c37486d7019201c41f8805d09e219ec2ed85df0862080c1998037027e100411583c8803307cc0dc8069037d005601d86310c7a00ba008c03b001a2adc0088ab880270064019400d80260054006803a8027004c00a80170116006401d8109001e086403f86e50c8218cc2068247009a01ac07c839b069e19a400f8039000e0dfc0b883528027005400b803b002600360068300802709ec08484c5044208a410d8013024e21dc00381d707320d743728633069a019c0af8522802b005c0458019001e00ec06f808100aa02540de83d700ea1b7c04482a5002a1e7c04b81df0db6093c08b862f1482257204bc0610f261ce41cf824f0a321b2a044c43b069a022204ac0fb043218c4026885880ab0424262800f044207ac1f382e105660152045c00f0316005c01d80df0116059c23483d7089601d41ae408b81be0312044c44b06b90206015803a80ff042426281ef027a075c10d8399033d01f645b81bf041d00ce0f18119098a0534019818304b6080c54a40198032008c04c407181c61bea026c4c504420cac026406f96b6290c37e4017805a00ec00b81b300be0b6a035c31b033a116c1ad406982122b9c0cf405f858a09bc03a805784be0d7200bc02d00760ff4016803b00ae003c0658017069201c4048805f00ea01bc16c80170692014c06586df00d206dc03540698196014c00b8001001e1cfc3e787b70f0a01a203ac10902a621ca038c02d0076015c114847500dd005e00b884480df0c6c1ac846908ad01ae152824c80bf1d94023824a80af00b401e803a80a704241b982cb0c2900ee37a802d05e6050418e81fb00760df40e68245078d012e1be84890246160a01dc31b04420c74208402f86360884379809501460692016cc2b011608ca015c10905962fac08482cb04be01f200bc31b065600ba008c25f074d003e0088017001e014c148400f898a003c0768391087219a40eb81ef0076001a00bc011001e03b4110802b0636005c15f8291033a00b4074804b01dd014e0408011001a0f5a01dc06f0515005e00b8c2a8057014c0084017801e03ec00880750636003c0358057002e039403882c50c0e099c0f38335041a09f40154017802200ec06f8075063601ac02b805f01da0e741108349002e09dc51f8081002a0cd403f8153031a0d741c8843905ae061424983b9005501fe00880ed044201fa040c011001e041c205821904520574386835c802f005c008407f8c222ed420e882480bf0acc173845500be147c413405780220c6c007822100ae089c19a821f0926123c0d780f7069a0f4401c835d06960d62035c01100ea003c076822107fe13b403f808102a606341ae8439067e0084430806b13660bc405f40818076004407682210c222ed4309844906ba0d34234810f0a4501fe03a8011044203b400783ff06360acc173802d08aa147c2b540758402003a021c2c501b500ee008804304f60984007803b001a0f5c0b4404386de0de4138403b802209ec130800d018900be0a5822280230bcc11986f5028207ec008402d81da0e4440881f1036a001a015c22109262bc4247400f8056010c00780ff0dca00b407f86e50ace112c0cf402d8116003a00bc63d0101003e00786d680230a3c017400f81fe1b9403f801104a2210c00b81f7008600ac076816700ea08cc225846903620d74016843d0e960ad43ee83e5007606ac007809d002a1f0c5b78028807703b403a874b04a2005c0fb826100761f0c3fc8a5711d600a2016c02b0086112c0b38469054e02241ae816b0281003e108828f01e204f40168205001e1e3c0be40898056010c225816708d206c4076807504a207dc262822104c200ec09981310a8e005408a813d06ba257421e81db056a087421d834f09822cfa03fc0ff0dca010c015816700fe112c23481cf098a08840d880ed03f209e4044407f81da00ac021807f098a03b41108211024e04e4044cb3d0e52001a03fc6370c7a0292021c02b05e6098c36b85db011201fc07f8a430b7e1b9406f86310562010c35d8547002a076416586010d9621ac046c0cf16021ce203fc02b05e60884318856702a6063404b835d00fe))) (q (ReplayFast.packedGroup 6 0x4a40808b3d038a0dec002800102321c5c00483b1076a11bc0a281470b0500263188637000a000402882f8800b002407d800480130004002804304650016000800900be001437a4009800a18f400940058dc218d400385b90bba00440078015011e138431b801d0c021afc36588370c961984002800d10b6001c0078011003a00242a8808f002e001c12181ff0dc6000408c81e5055a050a002c0070bba1384007801d0c021afc41b80090aa21c14002879303c2085c21f82d9088e1ee2002c001001e00940be82e7000a0d5407987b8802f1c04384831308a9005637986370db6002e0008119001e046c132807703aa026c42280350156009c0058212802318bc379862d0021004e37980118002094c37a4001802203ec000400d800e137c23e83e3010d0006003801b0bba0044007801d002e1b5c009800d0b7e094400084d90c021b2c435864b0cc2024c00a801900a60244046401980461d2a00ac00f019605f43e1801f0e950006009801700220054379800100421d2a006c0070022112c007877904ea000403a819f012600342b383db038d004e0038011002e1b5c007801b003a1774211802900321364009802b0b7e016c30086cb10d62c045f7877b01221e32015c0190846004400b86d700361de401580070eca004400b877901221d9c0f0800f00321364211801b003a177419b85890b161cc41ea85670ede067c0ce83bf0d361a5c33a86b30da612e416c83948057001c3b280910ece0784007876b09b200742ee82bd0d7e20dc5028007006e1dbc092838109b5004e00380290846004400b86d7001e006c00e80cb0d261de43e182bd00b61b2c32580128033001c01484230022005c36b800f003600742ee807b017a005426f85bf00b61bcc00c860100021b2c3c6886b17dd00a6008801700a61bd200bc63508d6004400d801702b201bc36f802b001e007436b80070bba13840d08600802f1b6c37980110042108c00b4021801e090200bc01100361b7c2358017000e003c00e85dd00410076003833710da0f5400e40238ef200a43e14015800e003c00886d70a8e1384011802b017a16fc00a80ce805700440be4023801e01ec0be800709c2032c3bc800f0dae151c34982850d96192c00fc05b0591006e317801a803b151c1e18706803700440184019800e1bcc00085bf0bba003c3e187110e96137c128868103960cf409540118c7a18c400c81210de608cc00c801f0022032c084800f023a070c30982870dbe28fc00d877f021a1cda00dc109023a070c51f8613050e003c065801b021a1b6a00dc5bf13c61cf200cc0070bba08cc318802b0196042400786f3023a06940e1801b0dae10ec10e831f0836008c2df809f0032142c0b986cb10d6007200cc1a5023a00ac00c828906c60e1a011c007034a04742ee800f0ed60d7422483630eda0a2416a87348037001c11986310212032c379811d0c260a1c0e1800f14da177421186df0b7e28fc011850b0eea180408b8b7d0d961bec435801a8047001c084811d0c26070c0d2802b001e01dc0ea857d063e008c3bf86ff0ef6209c26f80b10f01008e00385bf050e003c0118705104e08dc38340238b7e0a1c02d86528043137c0b68600802308e40088348803f09a4008401d960200e200cc00f0de601dc08e81d5051a160c0228384802f003c3734011800e003c3798077023a06940ea858306c60102007c00f01f60062007c019001e010c008400f8c7a006400786310241003e00c801d0e6218f400380110c62032c2ee802b003e0d2400782a500420fa421580610cd6180427086f30e6e005c0ee86050e81008600380110056032c15287cf0f021cfc00b83bb0745003e008802b0eee1d9439a819b0326069405d844307a2003c0e680b506a9007e379800702f6004408e826900460754226847a80330044010807500320b1413780568033001c00880210dae014c01680d700ea00640d984d9005e112c00f8033012601bc00380930896177402980cb021217dc365886b012200e4058819f0ede1c8430840398ece033c39c4033800e1774084876d06ba027c0c681bb03861b2c38e8794805f008401e80108033001c2ee801100421b5c029802d01ae1cc40658001084600f437984d9005e06ec35f86cb0d821b0c450886b104203d400f80190eca011c0d181fd084e076451f4019800e014c0658bef01221d9c3b78175003100be016801f022100b60088075049200fc2b340218022008412983d680431b5c003801d002218c40158021043a18f437981a502f6005c20d83870672103c5054021800e0044318802b003a035c4488731060e108c31e86f3023a06940bd80bb0042005c21383d1050e0ce42078a0b070e106c1ac85a903520454016802f047e08f43c0402f81ae03743b6402d8f8e02e403240178626004408e817b002d007600e83d6804308b4008401d820e00440bd811d051a07cc5da800c8023004437a4019871602a2009c0a10e210046008823301f5004600c80110c5a18d411986f30072004c0e48167060a112c03981ab000e05ec04281c1038a0552009c0070de6008401c801d02f608cc1be85dd00261ba421785c3023200b438486fb09c2180435084030d96016418b8661047600bc37f8167060a112c38b807306ba04040d781cc805f001c270844302c21602016c0070042) (q (ReplayFast.packedGroup 2 0x18b40a0800700020024002830502ce05dc161825903c608bc08c856f00160034007810102aa02bc0018716801f0524002400d800e15bc004800b000a0c1400081e304b2059c118844b001e0cdc1ea8011001a056c54940118002001412c81ab00f100360038001000a09640f1830502ce08bc00481190e2e) (ReplayFast.packedGroup 0 0xff0dca000c37a800900be0002001c00901f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2447005 : (runProg 6 (evenMask 217) (s2447005,get4 s2447005 0) p2447005).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h3 h64 h80 h124 h125
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u16 := (R u80 Z758 80)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u60 := (R (R u3 Z3933 3) u124 124)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have good : Claims4 f s2447005 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z1313,Z2254,(R u60 Z3076 60)⟩,⟨Z492,(R Z1497 u125 125),(R u57 Z2499 57),Z3656⟩,⟨(R u65 Z840 65),Z1600,Z2683,Z3944⟩,⟨Z1064,Z2056,(R Z2910 u128 128),Z4041⟩⟩,⟨⟨Z186,(R (R Z1365 u11 11) u19 19),(R u101 Z2317 101),(R (R Z3258 u125 125) u128 128)⟩,⟨(R (R Z572 u4 4) u16 16),Z1515,Z2579,Z3763⟩,⟨Z892,Z1752,(R u101 Z2745 101),Z3968⟩,⟨(R u71 Z1161 71),Z2139,(R u121 Z2930 121),Z4063⟩⟩,⟨⟨(R u71 Z367 71),Z1400,Z2368,(R u64 (R u60 Z3283 60) 64)⟩,⟨(R Z647 u69 69),Z1537,Z2627,Z3859⟩,⟨Z915,Z1846,Z2794,Z3991⟩,⟨Z1213,(R (R Z2195 u11 11) u35 35),(R u57 Z2951 57),Z4110⟩⟩,⟨⟨Z459,Z1426,Z2420,Z3515⟩,⟨(R u71 Z751 71),Z1580,(R u60 Z2656 60),(R u3 Z3905 3)⟩,⟨(R (R Z995 u4 4) u19 19),(R u101 Z1932 101),Z2843,Z4015⟩,⟨(R u57 Z1248 57),Z2230,(R u60 (R u57 Z3003 57) 60),Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1326,Z2262,Z3158⟩,⟨Z526,Z1501,(R u121 Z2525 121),Z3708⟩,⟨(R u65 Z849 65),(R Z1627 u16 16),Z2692,Z3952⟩,⟨(R Z1073 u69 69),Z2064,(R u57 Z2916 57),Z4045⟩⟩,⟨⟨(R Z192 u67 67),Z1381,Z2341,(R Z3262 u128 128)⟩,⟨(R u80 Z579 80),Z1519,Z2586,Z3780⟩,⟨Z899,Z1758,Z2766,Z3974⟩,⟨(R u71 Z1169 71),Z2148,(R u121 Z2936 121),Z4071⟩⟩,⟨⟨(R u65 Z415 65),Z1406,Z2372,Z3337⟩,⟨Z685,Z1541,Z2644,Z3863⟩,⟨Z948,Z1865,Z2798,Z3995⟩,⟨Z1220,Z2218,(R u57 Z2955 57),Z4133⟩⟩,⟨⟨Z476,Z1437,(R Z2434 u103 103),Z3569⟩,⟨(R u80 Z791 80),Z1584,(R u60 Z2661 60),(R u3 Z3921 3)⟩,⟨Z1005,(R u101 Z1937 101),(R Z2855 u103 103),Z4019⟩,⟨(R u121 Z1271 121),(R u60 Z2235 60),(R u57 Z3015 57),Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1337,(R Z2273 u124 124),(R (R Z3205 u125 125) u128 128)⟩,⟨(R Z540 u67 67),Z1505,Z2541,Z3715⟩,⟨(R u65 Z856 65),(R u80 Z1644 80),(R Z2698 u124 124),Z3958⟩,⟨Z1094,(R u121 Z2096 121),(R u57 Z2921 57),Z4050⟩⟩,⟨⟨(R Z297 u69 69),Z1390,Z2353,(R u64 (R u60 Z3270 60) 64)⟩,⟨Z628,Z1529,Z2591,Z3786⟩,⟨Z905,(R Z1763 u97 97),Z2783,Z3979⟩,⟨(R u71 Z1175 71),Z2166,(R u121 Z2943 121),Z4075⟩⟩,⟨⟨(R u65 Z424 65),(R u60 Z1410 60),Z2382,Z3433⟩,⟨(R u80 (R u71 Z736 71) 80),Z1546,Z2648,Z3876⟩,⟨Z961,Z1869,Z2806,Z4000⟩,⟨Z1224,Z2222,(R u121 Z2979 121),Z4138⟩⟩,⟨⟨Z482,(R Z1446 u124 124),(R u80 Z2465 80),Z3577⟩,⟨(R u80 Z798 80),Z1589,(R u60 Z2665 60),(R u3 Z3929 3)⟩,⟨Z1021,(R u101 Z1941 101),Z2886,Z4027⟩,⟨(R u121 Z1279 121),(R u60 Z2239 60),(R u121 Z3039 121),Z4157⟩⟩⟩,⟨⟨⟨Z181,Z1341,(R u37 Z2285 37),(R Z3209 u125 125)⟩,⟨(R (R (R Z567 u4 4) u11 11) u16 16),Z1511,Z2564,Z3722⟩,⟨Z877,Z1726,(R u101 Z2732 101),Z3962⟩,⟨Z1121,(R u121 Z2109 121),(R u57 Z2926 57),Z4058⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1394,Z2361,(R u64 (R u60 Z3277 60) 64)⟩,⟨Z635,Z1533,(R Z2615 u35 35),Z3830⟩,⟨Z909,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2790,Z3983⟩,⟨Z1195,Z2170,(R u60 (R u57 Z2947 57) 60),Z4106⟩⟩,⟨⟨Z440,Z1421,Z2411,Z3458⟩,⟨(R u71 Z745 71),Z1553,(R u60 Z2652 60),(R u3 Z3897 3)⟩,⟨Z970,(R u101 Z1892 101),Z2836,Z4010⟩,⟨Z1228,(R u60 Z2226 60),Z2999,Z4142⟩⟩,⟨⟨Z486,Z1475,(R u80 Z2476 80),Z3615⟩,⟨(R u80 Z802 80),Z1594,Z2676,Z3939⟩,⟨Z1054,Z2051,Z2897,Z4032⟩,⟨Z1309,(R u60 Z2243 60),(R u64 (R u60 Z3057 60) 64),Z4163⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1314,Z2256,(R u57 Z3112 57)⟩,⟨Z522,(R Z1498 u125 125),(R u121 Z2516 121),Z3663⟩,⟨(R u65 Z843 65),Z1603,Z2685,Z3945⟩,⟨Z1067,Z2057,(R Z2911 u128 128),Z4042⟩⟩,⟨⟨Z187,(R (R Z1366 u11 11) u19 19),(R u101 Z2320 101),(R (R Z3259 u125 125) u128 128)⟩,⟨(R u80 Z573 80),Z1516,Z2580,Z3775⟩,⟨Z894,Z1753,(R Z2748 u125 125),Z3971⟩,⟨(R u71 Z1163 71),Z2140,(R u121 Z2932 121),Z4064⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z1402,Z2369,Z3324⟩,⟨Z652,Z1538,Z2641,Z3860⟩,⟨Z916,Z1848,Z2795,Z3992⟩,⟨Z1215,Z2203,(R u57 Z2952 57),Z4112⟩⟩,⟨⟨Z469,Z1428,Z2424,Z3563⟩,⟨(R u80 Z787 80),Z1581,Z2657,(R u3 Z3907 3)⟩,⟨(R Z996 u4 4),(R u101 Z1933 101),Z2847,Z4016⟩,⟨(R u121 Z1265 121),(R u60 Z2231 60),(R u57 Z3012 57),Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1331,Z2264,(R u64 Z3173 64)⟩,⟨Z529,Z1502,(R u121 Z2529 121),Z3710⟩,⟨(R u65 Z851 65),Z1634,(R Z2694 u124 124),Z3953⟩,⟨(R Z1074 u69 69),(R u57 Z2067 57),(R u57 Z2917 57),Z4046⟩⟩,⟨⟨Z284,Z1384,Z2342,(R Z3263 u125 125)⟩,⟨(R u80 Z583 80),Z1520,Z2588,Z3782⟩,⟨Z902,(R Z1759 u97 97),Z2771,Z3975⟩,⟨(R u71 Z1171 71),Z2161,(R u121 Z2937 121),Z4072⟩⟩,⟨⟨(R u65 Z418 65),(R u60 Z1407 60),Z2374,Z3339⟩,⟨(R u80 Z690 80),Z1542,Z2645,Z3864⟩,⟨Z950,Z1866,Z2799,Z3997⟩,⟨Z1221,Z2219,(R u57 Z2956 57),Z4134⟩⟩,⟨⟨Z479,(R Z1443 u124 124),Z2435,Z3570⟩,⟨(R u80 Z794 80),Z1585,(R u60 Z2662 60),(R u3 Z3923 3)⟩,⟨Z1017,(R u101 Z1938 101),(R Z2856 u103 103),Z4022⟩,⟨(R u121 Z1274 121),Z2236,(R u121 Z3036 121),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1338,(R Z2274 u124 124),(R (R Z3206 u125 125) u128 128)⟩,⟨(R Z541 u67 67),Z1506,Z2544,Z3716⟩,⟨Z859,(R u80 Z1646 80),(R u37 Z2719 37),Z3959⟩,⟨Z1095,(R u121 Z2100 121),(R u57 Z2922 57),Z4053⟩⟩,⟨⟨(R u71 Z320 71),Z1391,Z2356,(R u64 (R u60 Z3271 60) 64)⟩,⟨Z629,Z1530,Z2592,Z3789⟩,⟨Z906,Z1799,Z2784,Z3980⟩,⟨Z1177,Z2167,(R u121 Z2944 121),Z4077⟩⟩,⟨⟨(R u65 Z430 65),(R u60 Z1412 60),Z2388,Z3434⟩,⟨(R u80 (R u71 Z739 71) 80),Z1547,(R u60 Z2649 60),Z3877⟩,⟨(R Z964 u67 67),Z1870,Z2807,Z4001⟩,⟨Z1225,Z2223,(R u121 Z2980 121),Z4139⟩⟩,⟨⟨Z483,Z1469,(R u80 Z2468 80),Z3578⟩,⟨(R u80 Z799 80),Z1590,Z2666,(R u3 Z3931 3)⟩,⟨Z1022,Z2011,Z2888,Z4028⟩,⟨(R u121 Z1280 121),(R u60 Z2240 60),(R u121 Z3040 121),Z4158⟩⟩⟩,⟨⟨⟨Z183,(R (R Z1362 u11 11) u19 19),(R u101 Z2304 101),Z3211⟩,⟨(R (R Z569 u11 11) u16 16),Z1512,Z2565,Z3724⟩,⟨Z879,Z1749,(R u101 Z2736 101),Z3963⟩,⟨Z1126,(R Z2112 u97 97),(R u57 Z2927 57),Z4059⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z1396,Z2365,(R u64 Z3279 64)⟩,⟨Z641,Z1534,(R Z2616 u19 19),Z3833⟩,⟨Z910,Z1818,Z2791,Z3984⟩,⟨Z1200,(R Z2191 u35 35),(R u60 (R u57 Z2948 57) 60),Z4107⟩⟩,⟨⟨Z452,Z1422,Z2414,Z3508⟩,⟨(R u71 Z746 71),Z1554,Z2653,(R u3 Z3899 3)⟩,⟨Z981,(R u101 Z1901 101),Z2837,Z4011⟩,⟨Z1235,Z2227,(R u60 (R u57 Z3000 57) 60),Z4143⟩⟩,⟨⟨Z487,Z1476,(R u80 Z2479 80),Z3616⟩,⟨(R u80 Z803 80),Z1595,Z2677,Z3940⟩,⟨Z1056,Z2053,(R Z2906 u128 128),Z4034⟩,⟨Z1310,Z2250,(R u64 (R u60 Z3058 60) 64),Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1319,Z2258,(R u57 Z3123 57)⟩,⟨Z523,(R Z1499 u125 125),(R u121 Z2519 121),Z3666⟩,⟨(R u65 Z845 65),Z1604,Z2686,Z3948⟩,⟨(R Z1070 u69 69),(R Z2059 u103 103),(R u57 Z2914 57),Z4043⟩⟩,⟨⟨(R Z188 u67 67),Z1372,(R Z2325 u125 125),(R (R Z3260 u125 125) u128 128)⟩,⟨(R u80 Z577 80),Z1517,Z2582,Z3776⟩,⟨Z895,Z1754,Z2753,Z3972⟩,⟨(R u71 Z1165 71),Z2141,(R u121 Z2933 121),Z4067⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R u60 Z1403 60),Z2370,Z3331⟩,⟨(R Z678 u16 16),Z1539,Z2642,Z3861⟩,⟨Z945,Z1849,Z2796,Z3993⟩,⟨Z1217,Z2214,(R u57 Z2953 57),Z4113⟩⟩,⟨⟨Z470,Z1431,Z2427,Z3564⟩,⟨(R u80 Z788 80),Z1582,(R u60 Z2658 60),(R u3 Z3909 3)⟩,⟨Z999,(R u101 Z1934 101),Z2850,Z4017⟩,⟨(R u121 Z1268 121),(R u60 Z2233 60),(R u57 Z3013 57),Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1335,Z2267,Z3183⟩,⟨Z535,Z1503,(R u121 Z2532 121),Z3712⟩,⟨(R u65 Z853 65),(R u80 Z1635 80),(R Z2695 u124 124),Z3954⟩,⟨(R Z1075 u69 69),(R u57 Z2070 57),(R u57 Z2918 57),Z4048⟩⟩,⟨⟨Z287,Z1388,Z2345,(R u64 (R u60 Z3265 60) 64)⟩,⟨Z596,Z1527,Z2589,Z3783⟩,⟨Z903,(R Z1760 u97 97),Z2780,Z3976⟩,⟨(R u71 Z1172 71),Z2164,(R u121 Z2938 121),Z4073⟩⟩,⟨⟨(R u65 Z421 65),Z1408,Z2375,Z3341⟩,⟨Z703,Z1544,Z2646,Z3868⟩,⟨Z952,Z1867,Z2802,Z3998⟩,⟨Z1222,Z2220,(R u121 Z2977 121),Z4135⟩⟩,⟨⟨Z480,(R Z1444 u124 124),Z2462,Z3572⟩,⟨(R u80 Z796 80),Z1586,Z2663,(R u3 Z3925 3)⟩,⟨Z1018,(R u101 Z1939 101),(R Z2858 u103 103),Z4025⟩,⟨(R u121 Z1276 121),(R u60 Z2237 60),(R u121 Z3037 121),Z4154⟩⟩⟩,⟨⟨⟨Z87,Z1339,(R Z2275 u124 124),(R (R Z3207 u125 125) u128 128)⟩,⟨(R Z544 u67 67),Z1507,Z2562,Z3718⟩,⟨Z864,(R Z1654 u128 128),Z2722,Z3960⟩,⟨Z1104,(R u121 Z2102 121),(R u57 Z2923 57),Z4056⟩⟩,⟨⟨(R u71 Z321 71),Z1392,Z2358,(R u64 (R u60 Z3275 60) 64)⟩,⟨Z631,Z1531,Z2593,Z3792⟩,⟨Z907,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2786,Z3981⟩,⟨Z1182,Z2168,(R (R u121 Z2945 121) u125 125),Z4078⟩⟩,⟨⟨(R u65 Z431 65),(R u60 Z1413 60),(R (R Z2406 u15 15) u39 39),Z3437⟩,⟨(R u80 (R u71 Z740 71) 80),Z1550,Z2650,Z3881⟩,⟨(R Z966 u67 67),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2833,Z4002⟩,⟨Z1226,Z2224,(R u121 Z2981 121),Z4140⟩⟩,⟨⟨Z484,Z1470,(R u80 Z2470 80),Z3579⟩,⟨(R u80 Z800 80),Z1591,(R u60 Z2667 60),(R u3 Z3935 3)⟩,⟨Z1032,Z2048,Z2889,Z4029⟩,⟨Z1282,Z2241,(R u121 Z3041 121),Z4160⟩⟩⟩,⟨⟨⟨Z184,(R Z1363 u19 19),(R u101 Z2311 101),Z3255⟩,⟨(R (R Z570 u4 4) u11 11),Z1513,Z2567,Z3746⟩,⟨Z882,Z1750,(R u101 Z2738 101),Z3964⟩,⟨Z1128,Z2117,(R u57 Z2928 57),Z4060⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z1397,Z2366,(R u64 (R u60 Z3281 60) 64)⟩,⟨Z644,Z1535,(R (R Z2618 u19 19) u35 35),Z3840⟩,⟨Z911,(R Z1844 u4 4),Z2792,Z3987⟩,⟨Z1210,(R Z2193 u11 11),(R u60 (R u57 Z2949 57) 60),Z4108⟩⟩,⟨⟨Z453,Z1423,Z2415,Z3509⟩,⟨(R u71 Z748 71),Z1560,Z2654,(R u3 Z3901 3)⟩,⟨(R Z992 u19 19),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2839,Z4012⟩,⟨(R u57 Z1239 57),Z2228,(R u60 (R u57 Z3001 57) 60),Z4145⟩⟩,⟨⟨Z488,(R Z1495 u125 125),(R Z2482 u128 128),Z3620⟩,⟨(R u80 Z804 80),Z1597,Z2679,Z3942⟩,⟨Z1058,Z2054,(R Z2907 u128 128),Z4035⟩,⟨Z1311,Z2251,(R u64 (R u60 Z3059 60) 64),Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1322,Z2260,(R u57 Z3124 57)⟩,⟨Z525,Z1500,(R u121 Z2523 121),Z3707⟩,⟨(R u65 Z847 65),Z1606,Z2689,Z3951⟩,⟨(R Z1072 u69 69),(R Z2061 u103 103),(R u57 Z2915 57),Z4044⟩⟩,⟨⟨(R Z189 u67 67),Z1378,Z2329,(R (R Z3261 u125 125) u128 128)⟩,⟨(R u80 Z578 80),Z1518,Z2583,Z3778⟩,⟨Z897,Z1755,Z2757,Z3973⟩,⟨(R u71 Z1167 71),Z2143,(R u121 Z2934 121),Z4070⟩⟩,⟨⟨(R u71 Z370 71),(R u60 Z1404 60),Z2371,Z3335⟩,⟨(R u80 Z681 80),Z1540,Z2643,Z3862⟩,⟨Z947,Z1852,Z2797,Z3994⟩,⟨Z1219,Z2217,(R u57 Z2954 57),Z4132⟩⟩,⟨⟨Z472,Z1432,(R Z2430 u103 103),Z3568⟩,⟨(R u80 Z790 80),Z1583,Z2660,(R u3 Z3915 3)⟩,⟨Z1000,(R u101 Z1936 101),(R Z2853 u103 103),Z4018⟩,⟨(R u121 Z1270 121),Z2234,(R u57 Z3014 57),Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1336,(R Z2272 u124 124),Z3204⟩,⟨Z538,Z1504,(R Z2537 u97 97),Z3713⟩,⟨(R u65 Z854 65),(R u80 Z1638 80),(R Z2697 u124 124),Z3956⟩,⟨Z1076,(R u121 Z2093 121),(R u57 Z2920 57),Z4049⟩⟩,⟨⟨Z293,Z1389,Z2348,(R u64 (R u60 Z3269 60) 64)⟩,⟨Z599,Z1528,Z2590,Z3784⟩,⟨Z904,(R Z1761 u97 97),Z2781,Z3978⟩,⟨(R u71 Z1174 71),Z2165,(R u121 Z2942 121),Z4074⟩⟩,⟨⟨(R u65 Z422 65),(R u60 Z1409 60),Z2377,Z3432⟩,⟨(R u80 (R u71 Z733 71) 80),Z1545,Z2647,Z3875⟩,⟨Z958,Z1868,Z2803,Z3999⟩,⟨Z1223,Z2221,(R u121 Z2978 121),Z4136⟩⟩,⟨⟨Z481,(R Z1445 u124 124),Z2463,Z3574⟩,⟨(R u80 Z797 80),Z1588,(R u60 Z2664 60),(R u3 Z3927 3)⟩,⟨Z1020,(R u101 Z1940 101),Z2859,Z4026⟩,⟨(R u121 Z1277 121),Z2238,(R u121 Z3038 121),Z4156⟩⟩⟩,⟨⟨⟨Z179,Z1340,(R u37 Z2278 37),(R (R Z3208 u125 125) u128 128)⟩,⟨Z546,Z1508,Z2563,Z3721⟩,⟨Z875,Z1712,(R u101 Z2729 101),Z3961⟩,⟨Z1107,(R u121 Z2106 121),(R u57 Z2924 57),Z4057⟩⟩,⟨⟨(R u71 Z330 71),Z1393,Z2359,(R u64 (R u60 Z3276 60) 64)⟩,⟨Z632,Z1532,Z2594,Z3805⟩,⟨Z908,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2788,Z3982⟩,⟨Z1193,Z2169,Z2946,Z4105⟩⟩,⟨⟨Z436,(R u60 Z1414 60),Z2409,Z3439⟩,⟨(R u71 Z742 71),Z1551,Z2651,(R u3 Z3895 3)⟩,⟨(R Z969 u67 67),(R u101 Z1891 101),Z2834,Z4009⟩,⟨Z1227,Z2225,(R u121 Z2982 121),Z4141⟩⟩,⟨⟨Z485,Z1474,(R u80 Z2474 80),Z3589⟩,⟨(R u80 Z801 80),Z1592,Z2674,(R u3 Z3937 3)⟩,⟨Z1051,Z2049,Z2892,Z4030⟩,⟨Z1288,(R u60 Z2242 60),(R Z3050 u124 124),Z4161⟩⟩⟩,⟨⟨⟨Z185,(R Z1364 u11 11),(R u101 Z2313 101),Z3257⟩,⟨(R (R (R Z571 u4 4) u11 11) u16 16),Z1514,Z2573,Z3752⟩,⟨Z891,Z1751,(R u101 Z2742 101),Z3965⟩,⟨(R u71 Z1158 71),Z2138,(R u57 Z2929 57),Z4061⟩⟩,⟨⟨(R u71 Z366 71),(R u60 Z1398 60),Z2367,(R u64 (R u60 Z3282 60) 64)⟩,⟨(R Z646 u69 69),Z1536,(R (R Z2619 u19 19) u35 35),Z3858⟩,⟨Z912,Z1845,Z2793,Z3990⟩,⟨Z1212,(R (R Z2194 u11 11) u35 35),(R u60 (R u57 Z2950 57) 60),Z4109⟩⟩,⟨⟨Z456,Z1425,Z2418,Z3512⟩,⟨(R u71 Z749 71),Z1566,(R u60 Z2655 60),(R u3 Z3903 3)⟩,⟨(R (R Z994 u4 4) u19 19),(R u37 Z1910 37),Z2841,Z4013⟩,⟨(R u57 Z1242 57),(R u60 Z2229 60),(R u60 (R u57 Z3002 57) 60),Z4146⟩⟩,⟨⟨Z489,(R Z1496 u125 125),(R u57 Z2490 57),Z3653⟩,⟨(R u80 Z805 80),Z1598,Z2680,Z3943⟩,⟨Z1060,Z2055,(R Z2909 u128 128),Z4038⟩,⟨Z1312,Z2253,(R u64 (R u60 Z3064 60) 64),Z1312⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2447005 ok2447005)
