import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2446910 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 10201096216) (lf 286725) (lf 286725)) (lf 8707709976289488437388) (lf 16711885001) (lf 141303956185305)) (node (node (lf 1433759) (lf 125356540198966) (lf 1433759) (lf 1433759)) (lf 94902964506261946789871642) (lf 106993846205060452603936802) (lf 3227907)) (node (node (lf 85837127663781805736280084) (lf 139653010145376) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1613893) (lf 136905372803273) (lf 3227975)) (node (lf 125905424130181) (lf 15906480269) (lf 140203773485287) (lf 3424627))) (node (node (node (lf 11074183301) (lf 10469531676) (lf 11074183301) (lf 11074183301)) (lf 16040583343) (lf 68725718491165) (lf 14020088513050675347548)) (node (node (lf 11879587985) (lf 138550948364346) (lf 11879587985) (lf 11879587985)) (lf 16980091067) (lf 108203214782563847118798918) (lf 3326223)) (node (lf 12819112095) (lf 56630687899719) (lf 62129722712165) (lf 3359063)) (node (lf 127004935774371) (lf 53331750395921) (lf 13577312604388730732592) (lf 3473789))) (node (node (node (lf 79791760533807327459983364) (lf 109962437656616) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879686289) (lf 105785658228184424664121374) (lf 14093884496544902398014)) (node (node (lf 1237015) (lf 131954818023496) (lf 1237015) (lf 1237015)) (lf 69823216705567) (lf 66528037642343) (lf 3309863)) (node (lf 123705863954585) (lf 128106595131529) (lf 139104127639781) (lf 3490145)) (node (lf 128104447402149) (lf 8265082710607389065360) (lf 8892402629997261095088) (lf 11543085063))) (node (node (node (lf 24740957888517) (lf 13892943916) (lf 24740957888517) (lf 24740957888517)) (lf 1499191) (lf 123710025212065) (lf 141304358904033)) (node (node (lf 972865490711134356) (lf 16912449615) (lf 972865490711134356) (lf 972865490711134356)) (lf 9371806279240076607646) (lf 132506789404901) (lf 3522871)) (node (lf 93469629776035) (lf 1679437) (lf 9298240007367613317292) (lf 3359083)) (node (lf 129204361715875) (lf 103367511432038939215052822) (lf 8121131109) (lf 15301640199)))) (node (node (node (node (lf 1335429) (lf 10201251864) (lf 1335429) (lf 1335429)) (lf 7449468971) (lf 123709622395033) (lf 16712007896)) (node (node (lf 1187857) (lf 138550679928886) (lf 1187857) (lf 1187857)) (lf 94905178115550791936065562) (lf 107598382910851810972958756) (lf 3522821)) (node (node (lf 8117288054694580748428) (lf 138553766936676) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 55530505150469) (lf 8855486620552901755048) (lf 3424585)) (node (lf 8412490009117514285188) (lf 647239) (lf 9372022478413690945710) (lf 3408249))) (node (node (node (lf 319495) (lf 10469687324) (lf 319495) (lf 319495)) (lf 62125695688745) (lf 16980353229) (lf 114852565098911132447113276)) (node (node (lf 10109040946669330530323) (lf 15033172035) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 1548461) (lf 131407277777063) (lf 3326231)) (node (lf 14966579355) (lf 113263121064070) (lf 68726792478765) (lf 3490135)) (node (lf 100617059360931) (lf 62127843385361) (lf 132507192107185) (lf 3383707))) (node (node (node (lf 92919001325701) (lf 123156577386536) (lf 92919001325701) (lf 92919001325701)) (lf 132503030800529) (lf 1843297) (lf 140203773386943)) (node (node (lf 84022336846697872777953286) (lf 704591) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12819325111) (lf 66527500754985) (lf 3506473)) (node (lf 15100813469) (lf 8560262138234951729288) (lf 132507057823949) (lf 3375461)) (node (lf 792726454291169416) (lf 1777813) (lf 974965) (lf 12482723847))) (node (node (node (lf 774704907479523460) (lf 126455380754476) (lf 774704907479523460) (lf 774704907479523460)) (lf 34638307581975) (lf 123709890961569) (lf 141304224751841)) (node (node (lf 32437673631771) (lf 15033172054) (lf 32437673631771) (lf 32437673631771)) (lf 12685025441) (lf 136905372803303) (lf 3440955)) (node (lf 55528357404707) (lf 6241755205) (lf 69826572574823) (lf 3285391)) (node (lf 1417261) (lf 66526963769431) (lf 8121147479) (lf 16107044871)))) (node (node (node (node (lf 4630585349) (lf 131951596797976) (lf 4630585349) (lf 4630585349)) (lf 11879702695) (lf 12765696389844770185242) (lf 8389615723)) (node (node (lf 5436219409) (lf 12482895930) (lf 5436219409) (lf 5436219409)) (lf 104466155389082) (lf 129757943210180) (lf 3211529)) (node (node (lf 6375612447) (lf 138553901154406) (lf 6375612447) (lf 6375612447)) (lf 125907840344261) (lf 1925227) (lf 3195211)) (node (lf 56628540153895) (lf 1695943) (lf 62129856946225) (lf 3506553))) (node (node (node (lf 1368199) (lf 131951865233436) (lf 1368199) (lf 1368199)) (lf 62125695639569) (lf 53332690034775) (lf 140754468700348)) (node (node (lf 10537345173) (lf 16643981379) (lf 10537345173) (lf 10537345173)) (lf 12684992669) (lf 127558852591782) (lf 3522845)) (node (lf 1318945) (lf 48933703852101) (lf 68727060930637) (lf 3211615)) (node (lf 8486285992611741450374) (lf 101553901350691461298487312) (lf 132507057856721) (lf 3506559))) (node (node (node (lf 110511187435657) (lf 136350717116456) (lf 110511187435657) (lf 110511187435657)) (lf 3959840803) (lf 53332690018337) (lf 1153061708313116862)) (node (node (lf 100066162565254) (lf 15301640271) (lf 100066162565254) (lf 100066162565254)) (lf 12819292335) (lf 62129454227497) (lf 3457325)) (node (lf 15100813457) (lf 745549) (lf 132507057627309) (lf 3506533)) (node (lf 1044931881915957384) (lf 14832836757) (lf 1007735) (lf 13422878792))) (node (node (node (lf 647199) (lf 139649520484396) (lf 647199) (lf 647199)) (lf 12752183446) (lf 9445746397716005126304) (lf 17249050849)) (node (node (lf 10604478619) (lf 16643981398) (lf 10604478619) (lf 10604478619)) (lf 140750240579760) (lf 136904835915945) (lf 3547567)) (node (lf 125905424130211) (lf 14027432133) (lf 69826438291503) (lf 3408241)) (node (lf 90673421238059478307651620) (lf 66526426882073) (lf 8523800631) (lf 16912449543)))) (node (node (node (node (lf 11074084997) (lf 92369446043676) (lf 11074084997) (lf 11074084997)) (lf 12819226795) (lf 68725718605853) (lf 8523833435)) (node (node (lf 14026940557) (lf 125356808634426) (lf 14026940557) (lf 14026940557)) (lf 68723570860061) (lf 1062977070777794724) (lf 3211535)) (node (node (lf 6375858207) (lf 139654083887216) (lf 6375858207) (lf 6375858207)) (lf 15369609413) (lf 16040960235) (lf 3178833)) (node (lf 88859811084653856798556166) (lf 53331750395977) (lf 62129722499121) (lf 3375485))) (node (node (node (lf 22541666230281) (lf 94569274638376) (lf 22541666230281) (lf 22541666230281)) (lf 11879702697) (lf 69825498701855) (lf 69826975227967)) (node (node (lf 1253525) (lf 13422477384) (lf 1253525) (lf 1253525)) (lf 34638576148527) (lf 62129454243941) (lf 3391779)) (node (lf 53328528744465) (lf 99135754527523827993837576) (lf 68726792233005) (lf 3375457)) (node (lf 26940786663461) (lf 132506252353737) (lf 141303419314353) (lf 10469212167))) (node (node (node (lf 7379382255801213173892) (lf 102266124582956) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1540260) (lf 12986944728738600517664) (lf 17249067261)) (node (node (lf 84628054144109948558278664) (lf 16107044943) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 17114325151) (lf 66528037642313) (lf 3359031)) (node (lf 87650737709102135901454371) (lf 1695949) (lf 9298240007368016167084) (lf 3424615)) (node (lf 32438613270563) (lf 52232775720983) (lf 1007667) (lf 704519))) (node (node (node (lf 1302673) (lf 12214460470) (lf 1302673) (lf 1302673)) (lf 8120623145) (lf 7181475939) (lf 9482770506747171700960)) (node (node (lf 51129505521691) (lf 126458870415456) (lf 51129505521691) (lf 51129505521691)) (lf 140750106263712) (lf 132506789388457) (lf 3293509)) (node (lf 11611218085) (lf 15906480325) (lf 140203907735787) (lf 3506545)) (node (lf 130303739125925) (lf 66526426767385) (lf 2039929) (lf 92369177608216))))) (node (node (node (node (node (lf 286727) (lf 109961363914776) (lf 286727) (lf 286727)) (lf 4228259887) (lf 14564270233) (lf 140754200363224)) (node (node (lf 1695903) (lf 126456051843126) (lf 1695903) (lf 1695903)) (lf 94905178124558541550665770) (lf 1876069) (lf 3252619)) (node (node (lf 85837127663781805736280076) (lf 126459138850916) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 55530505183301) (lf 136905372803241) (lf 3293511)) (node (lf 11611185285) (lf 8707854109071898083468) (lf 140203773452463) (lf 3506547))) (node (node (node (lf 13221798021) (lf 109961632350236) (lf 13221798021) (lf 13221798021)) (lf 1450033) (lf 15101305037) (lf 14020088513050675347516)) (node (node (lf 14027202705) (lf 139650460008506) (lf 14027202705) (lf 14027202705)) (lf 12685107373) (lf 108203214782563847118798886) (lf 3490065)) (node (lf 14966595743) (lf 98530627489893313900199942) (lf 68727060930667) (lf 3408215)) (node (lf 100617059377319) (lf 62127843418129) (lf 132507192107241) (lf 3506557))) (node (node (node (lf 79791760605864921497911300) (lf 11274936360) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16174686381) (lf 140202833862815) (lf 14093884496544365527102)) (node (node (lf 47830433718291) (lf 136352864600136) (lf 47830433718291) (lf 47830433718291)) (lf 69823216672815) (lf 62129454243913) (lf 3326247)) (node (lf 15100813471) (lf 8560262142083443769540) (lf 130307900350637) (lf 3514795)) (node (lf 128104984289447) (lf 8855446076609906966672) (lf 9445818464107209818288) (lf 11543830572))) (node (node (node (lf 42334217805837) (lf 11543429164) (lf 42334217805837) (lf 42334217805837)) (lf 4228309031) (lf 123710025179297) (lf 17249067249)) (node (node (lf 972861642219094152) (lf 16913129596) (lf 972861642219094152) (lf 972861642219094152)) (lf 12819341489) (lf 136904835916005) (lf 3227961)) (node (lf 1351717) (lf 5436448837) (lf 1957999) (lf 3457387)) (node (lf 1053937981860438178) (lf 12618104422856248573974) (lf 8389566565) (lf 15301927012)))) (node (node (node (node (lf 1335431) (lf 123155503644696) (lf 1335431) (lf 1335431)) (lf 4228243495) (lf 136904298930329) (lf 140754200363224)) (node (node (lf 5435957261) (lf 139650191573046) (lf 5435957261) (lf 5435957261)) (lf 104466222637226) (lf 107598678058756990325784612) (lf 3547567)) (node (node (lf 8117414157133615939732) (lf 139653278580836) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 11953832472922519257092) (lf 9150634525732254580904) (lf 3457353)) (node (lf 1368103) (lf 778319) (lf 1974385) (lf 3424633))) (node (node (node (lf 581639) (lf 123155772080156) (lf 581639) (lf 581639)) (lf 26941055115281) (lf 16980353181) (lf 14020088509751603462204)) (node (node (lf 1220629) (lf 15301640259) (lf 1220629) (lf 1220629)) (lf 1548445) (lf 130857454854342) (lf 3375385)) (node (lf 12819095703) (lf 126457663250566) (lf 68727060930661) (lf 3539287)) (node (lf 127005875298467) (lf 62128917192721) (lf 132507192074417) (lf 3408255))) (node (node (node (lf 110511187370117) (lf 125355600674856) (lf 110511187370117) (lf 110511187370117)) (lf 16174686353) (lf 53332690051161) (lf 140754603065566)) (node (node (lf 84023517546408279781031942) (lf 1695830) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12819325103) (lf 57731273269289) (lf 3522857)) (node (lf 10805780625) (lf 8560262142083443769480) (lf 132507057823917) (lf 3391845)) (node (lf 1044931881915957412) (lf 1810629) (lf 1007733) (lf 12483354682))) (node (node (node (lf 918828892453707908) (lf 131952938975276) (lf 918828892453707908) (lf 918828892453707908)) (lf 93696104730988573316399126) (lf 123709622460577) (lf 17249050873)) (node (node (lf 32437539397651) (lf 15301640278) (lf 32437539397651) (lf 32437539397651)) (lf 17248526513) (lf 132506789404873) (lf 3522875)) (node (lf 55528357437477) (lf 5167947789) (lf 62129856897071) (lf 3309935)) (node (lf 26941055131685) (lf 53332287348761) (lf 8121147447) (lf 16107233392)))) (node (node (node (node (lf 4630618117) (lf 136349643374616) (lf 4630618117) (lf 4630618117)) (lf 12819243183) (lf 1810525) (lf 8389615707)) (node (node (lf 82209907429036952849055752) (lf 13893058618) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1548349) (lf 129757943210148) (lf 3227913)) (node (node (lf 6375596059) (lf 139653412798566) (lf 6375596059) (lf 6375596059)) (lf 15369576645) (lf 7449976939) (lf 3244363)) (node (lf 56628540137507) (lf 1827023) (lf 62129856913489) (lf 3539321))) (node (node (node (lf 1630343) (lf 136349911810076) (lf 1630343) (lf 1630343)) (lf 11215841098488869093392) (lf 69825498701915) (lf 139104060407996)) (node (node (lf 10537345173) (lf 16912449603) (lf 10537345173) (lf 10537345173)) (lf 16980091053) (lf 1071984270166769830) (lf 3440927)) (node (lf 53328528793629) (lf 48933703852041) (lf 68727060930605) (lf 3244383)) (node (lf 8486322024707362447494) (lf 123709085556937) (lf 132507057856689) (lf 3539327))) (node (node (node (lf 110512261177481) (lf 138549740404776) (lf 110512261177481) (lf 110512261177481)) (lf 3959840787) (lf 53332689952801) (lf 140203706269886)) (node (node (lf 1253401) (lf 15302516836) (lf 1253401) (lf 1253401)) (lf 12819292319) (lf 66527500738633) (lf 3522861)) (node (lf 8264866511433774596240) (lf 745551) (lf 139104127590605) (lf 3539301)) (node (lf 1044931881915941000) (lf 14564237461) (lf 974947) (lf 1695751))) (node (node (node (lf 647215) (lf 102266795671606) (lf 647215) (lf 647215)) (lf 12282282134) (lf 9445746397715736690848) (lf 17249018097)) (node (node (lf 12483543195) (lf 16912449622) (lf 12483543195) (lf 12483543195)) (lf 140750240579744) (lf 128108608430249) (lf 3178821)) (node (lf 11611185315) (lf 14832771277) (lf 110620845065368920025317422) (lf 3441009)) (node (lf 90673421238057828838834188) (lf 66526963769417) (lf 7986798679) (lf 16912539772)))) (node (node (node (node (lf 13221568645) (lf 94568469331996) (lf 13221568645) (lf 13221568645)) (lf 16040452267) (lf 68725987057741) (lf 8523833403)) (node (node (lf 10805715081) (lf 126456320278586) (lf 10805715081) (lf 10805715081)) (lf 68723570745373) (lf 1892455) (lf 3244303)) (node (node (lf 86441664369572614550798358) (lf 138555109113976) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 15369543813) (lf 15906726059) (lf 3211601)) (node (lf 88859811120685952352403462) (lf 62127843418185) (lf 13577312605488510992464) (lf 3391869))) (node (node (node (lf 40133852274697) (lf 100066832859176) (lf 40133852274697) (lf 40133852274697)) (lf 132503030849705) (lf 69825364451415) (lf 69826438225983)) (node (node (lf 10537312389) (lf 123158724870216) (lf 10537312389) (lf 10537312389)) (lf 34638576148511) (lf 66527500755045) (lf 3162407)) (node (lf 10625473221738958618640) (lf 99135754527527676485877768) (lf 132507057873125) (lf 3408225)) (node (lf 57727649128487) (lf 123709085524113) (lf 132506789224625) (lf 10470088732))) (node (node (node (lf 7379454313395251101828) (lf 11543273516) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1540244) (lf 12986944728738332016672) (lf 141304358969585)) (node (node (lf 119307280507029) (lf 16107823216) (lf 119307280507029) (lf 119307280507029)) (lf 140200551866551) (lf 66528037642281) (lf 3408183)) (node (lf 11208532131) (lf 1925325) (lf 8855504637150434525356) (lf 3457383)) (node (lf 58827831877675) (lf 12618104422856315822150) (lf 811059) (lf 1106006))) (node (node (node (lf 1433745) (lf 13893025846) (lf 1433745) (lf 1433745)) (lf 8120623129) (lf 6778806307) (lf 3162371)) (node (node (lf 15944730714125) (lf 131956428636256) (lf 15944730714125) (lf 15944730714125)) (lf 565315) (lf 136904835899593) (lf 3342661)) (node (lf 125905692598437) (lf 13758931085) (lf 140203907735783) (lf 3539313)) (node (lf 130304812884139) (lf 15101272265) (lf 8121131113) (lf 94568200896536))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10201194520) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449485359) (lf 16711884953) (lf 17181909224)) (node (node (lf 1695919) (lf 131953610063926) (lf 1695919) (lf 1695919)) (lf 94905178124558541550665754) (lf 107598678076773038304280644) (lf 3350935)) (node (node (lf 85837127663781805736230924) (lf 131956697071716) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 42336097181701) (lf 132506789159081) (lf 3342663)) (node (lf 15369347237) (lf 1695823) (lf 8855513644349823500462) (lf 3252619))) (node (node (node (lf 73735) (lf 10469629980) (lf 73735) (lf 73735)) (lf 26941189365801) (lf 16980386013) (lf 14020088513050675216444)) (node (node (lf 7674638256168252833928) (lf 13422362691) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685107357) (lf 108203214755541699262988326) (lf 3490067)) (node (lf 10671579287) (lf 98531217785703672605851654) (lf 62129722712109) (lf 3424599)) (node (lf 127005338443943) (lf 62128917192777) (lf 141303419363565) (lf 3539325))) (node (node (node (lf 84122371432581) (lf 13892911144) (lf 84122371432581) (lf 84122371432581)) (lf 11879653521) (lf 123160269275294) (lf 14093884494345342271550)) (node (node (lf 47830836387863) (lf 138551887888456) (lf 47830836387863) (lf 47830836387863)) (lf 69823216672799) (lf 62129454243881) (lf 3408169)) (node (lf 10805813401) (lf 7969930299079227113608) (lf 139104127639725) (lf 3539297)) (node (lf 128104447402121) (lf 1810649) (lf 9445818464106941382832) (lf 12214255623))) (node (node (node (lf 9887797112474236461060) (lf 123156845821996) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 4228309015) (lf 123710025113761) (lf 17249067233)) (node (node (lf 972865490711134344) (lf 17046683727) (lf 972865490711134344) (lf 972865490711134344)) (lf 12819341473) (lf 128108608659657) (lf 3359035)) (node (lf 24741763391523) (lf 7315529805) (lf 62129856929895) (lf 3211631)) (node (lf 1053944579064430763) (lf 1777753) (lf 8523817079) (lf 15435874311)))) (node (node (node (node (lf 10872733828) (lf 125354526933016) (lf 10872733828) (lf 10872733828)) (lf 7449468967) (lf 136903761928345) (lf 140754200363224)) (node (node (lf 5435957257) (lf 12482797626) (lf 5435957257) (lf 5435957257)) (lf 104466222637210) (lf 107598678076773038304034852) (lf 3383707)) (node (node (lf 8117414157133615890572) (lf 131956831289446) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 11953940561512599404548) (lf 9150666052579047833768) (lf 3490121)) (node (lf 56627600613411) (lf 909391) (lf 62129856946281) (lf 3449251))) (node (node (node (lf 1122439) (lf 125354795368476) (lf 1122439) (lf 1122439)) (lf 62125695672361) (lf 1135030266232406172) (lf 140754468831452)) (node (node (lf 15944596496403) (lf 15435874371) (lf 15944596496403) (lf 15944596496403)) (lf 2072765) (lf 130857454854310) (lf 3490073)) (node (lf 14966579351) (lf 1646665) (lf 62129722662989) (lf 3359067)) (node (lf 127005875364007) (lf 101553310987325458780586000) (lf 132507191877809) (lf 3441023))) (node (node (node (lf 110512261111941) (lf 126455112319016) (lf 110512261111941) (lf 110512261111941)) (lf 8855234388183685070992) (lf 53332690051153) (lf 140754603065534)) (node (node (lf 100615985504407) (lf 15033172047) (lf 100615985504407) (lf 100615985504407)) (lf 12819325087) (lf 66528037642341) (lf 3326251)) (node (lf 123705863905425) (lf 8560262142083443753096) (lf 139104396091597) (lf 3424613)) (node (lf 8560081976655523119240) (lf 1810581) (lf 958563) (lf 1105987))) (node (node (node (lf 385041) (lf 136350985551916) (lf 385041) (lf 385041)) (lf 104465886920854) (lf 9445746397716005191888) (lf 141304224686305)) (node (node (lf 50031738724379) (lf 15435874390) (lf 50031738724379) (lf 50031738724379)) (lf 17248526497) (lf 132506789404841) (lf 3277119)) (node (lf 55528357404677) (lf 7315628109) (lf 69826572574767) (lf 3342703)) (node (lf 33538393350181) (lf 66526426882121) (lf 8523800679) (lf 16643981319)))) (node (node (node (node (lf 78582687194285503361908741) (lf 138548666662936) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 16040468655) (lf 68725987057755) (lf 8389615675)) (node (node (lf 9731940489) (lf 12482953274) (lf 9731940489) (lf 9731940489)) (lf 33539064438813) (lf 127558718357668) (lf 3178765)) (node (node (lf 4228112407) (lf 136355548954736) (lf 4228112407) (lf 4228112407)) (lf 13490495621) (lf 7449960547) (lf 3342667)) (node (lf 56628540203047) (lf 1958095) (lf 62129856716849) (lf 3187075))) (node (node (node (lf 1122313) (lf 138548935098396) (lf 1122313) (lf 1122313)) (lf 11216124826914795094032) (lf 69825498701911) (lf 2089087)) (node (node (lf 10268876933) (lf 13422420040) (lf 10268876933) (lf 10268876933)) (lf 16980091037) (lf 130857387475110) (lf 3277089)) (node (lf 53328528777241) (lf 99135754527527676485877828) (lf 68726792429613) (lf 3318163)) (node (lf 8486322024707295297670) (lf 132505178579145) (lf 141303419347121) (lf 10200743943))) (node (node (node (lf 110512261243017) (lf 139649252048936) (lf 110512261243017) (lf 110512261243017)) (lf 12684927125) (lf 12986944728738600517712) (lf 141304359002361)) (node (node (lf 18143619768329) (lf 15435874383) (lf 18143619768329) (lf 18143619768329)) (lf 17114325175) (lf 66527500738601) (lf 3178801)) (node (lf 1335331) (lf 876623) (lf 130307497500845) (lf 3359079)) (node (lf 1400875) (lf 14832672917) (lf 974899) (lf 1105999))) (node (node (node (lf 9961593105864873607174) (lf 12214362166) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 104465886920854) (lf 9445746396616225063072) (lf 17249018081)) (node (node (lf 1286173) (lf 17046683734) (lf 1286173) (lf 1286173)) (lf 1153025970829394080) (lf 136905372803301) (lf 3195205)) (node (lf 125905692565667) (lf 15906513101) (lf 110621361574202983892762670) (lf 3457393)) (node (lf 90673421238059478307602444) (lf 53332287234073) (lf 7986798647) (lf 17046757502)))) (node (node (node (node (lf 10000375941) (lf 100066027552796) (lf 10000375941) (lf 10000375941)) (lf 12819226791) (lf 53332555702301) (lf 8255266875)) (node (node (lf 11879456905) (lf 131953878499386) (lf 11879456905) (lf 11879456905)) (lf 1548475) (lf 61029942616135) (lf 3260687)) (node (node (lf 10805829787) (lf 139654620758136) (lf 10805829787) (lf 10805829787)) (lf 1026932878649892996) (lf 16040943787) (lf 3244369)) (node (lf 96218610196643) (lf 44535388905489) (lf 13577312605488510992432) (lf 3416479))) (node (node (node (lf 40134926016521) (lf 102265856147496) (lf 40134926016521) (lf 40134926016521)) (lf 16174686383) (lf 69825364418591) (lf 14093884496544902529118)) (node (node (lf 1286293) (lf 125357748158536) (lf 1286293) (lf 1286293)) (lf 69823216705591) (lf 57731273498697) (lf 3211559)) (node (lf 10805829789) (lf 99135754527527676485861384) (lf 139104396091627) (lf 3440993)) (node (lf 89464347790445215167578120) (lf 132505178546321) (lf 9445818464107210014928) (lf 11274616839))) (node (node (node (lf 7379454317793297612932) (lf 109962706092076) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1343636) (lf 12986944727638820388896) (lf 141304358969569)) (node (node (lf 88520954912905) (lf 16643981391) (lf 88520954912905) (lf 88520954912905)) (lf 140200551833775) (lf 62129453998121) (lf 3424567)) (node (lf 11476967587) (lf 1925327) (lf 9298240007368015970476) (lf 3506535)) (node (lf 10994736881380318601250) (lf 12618104422856315822102) (lf 13651140118578578866226) (lf 15033171975))) (node (node (node (lf 1302663) (lf 12214517814) (lf 1302663) (lf 1302663)) (lf 8120508441) (lf 7181492323) (lf 3187075)) (node (node (lf 51129505521677) (lf 136354475212896) (lf 51129505521677) (lf 51129505521677)) (lf 581699) (lf 136904835899561) (lf 3162439)) (node (lf 11342749829) (lf 15906611405) (lf 132507192058031) (lf 3359091)) (node (lf 6936768500368374268044) (lf 16711950553) (lf 8121131097) (lf 100065759117336))))) (node (node (node (node (node (lf 1106053) (lf 13892780056) (lf 1106053) (lf 1106053)) (lf 3154468903) (lf 136904298930377) (lf 17181909208)) (node (node (lf 927837191354318982) (lf 136351656640566) (lf 927837191354318982) (lf 927837191354318982)) (lf 94905178124558541550600218) (lf 107598678076773038304280612) (lf 3416479)) (node (node (lf 121506572230805) (lf 136354743648356) (lf 121506572230805) (lf 121506572230805)) (lf 55530236715013) (lf 136904835670185) (lf 3375433)) (node (lf 15369281669) (lf 663631) (lf 9372026984762365821102) (lf 3375481))) (node (node (node (lf 188423) (lf 13892812828) (lf 188423) (lf 188423)) (lf 62125695688749) (lf 15101304989) (lf 14020088513050138345532)) (node (node (lf 1812127763) (lf 704579) (lf 1812127763) (lf 1812127763)) (lf 16980091067) (lf 108203214782563847118569510) (lf 3522835)) (node (lf 12819095707) (lf 98531217821735768159698950) (lf 59930565189677) (lf 3473751)) (node (lf 127005875314855) (lf 53331750363153) (lf 132507192107217) (lf 3359103))) (node (node (node (lf 92918464454789) (lf 11274993704) (lf 92918464454789) (lf 92918464454789)) (lf 16174686377) (lf 139652943691934) (lf 115457101795695841518534718)) (node (node (lf 47832447000599) (lf 139651399532616) (lf 47832447000599) (lf 47832447000599)) (lf 11732412989545260630046) (lf 66527500755017) (lf 3424553)) (node (lf 10805813393) (lf 8560226109437932765320) (lf 139104396091621) (lf 3228003)) (node (lf 128104984289445) (lf 1777861) (lf 9445818463007429755056) (lf 12214919222))) (node (node (node (lf 95118293049477) (lf 125355869110316) (lf 95118293049477) (lf 95118293049477)) (lf 3691307031) (lf 123709890961617) (lf 141304224751857)) (node (node (lf 972865490711117960) (lf 17047347326) (lf 972865490711117960) (lf 972865490711117960)) (lf 17248542909) (lf 128108608659625) (lf 3391803)) (node (lf 55528088969251) (lf 5436448781) (lf 69826572574827) (lf 3244399)) (node (lf 1053944579064422562) (lf 53332287348809) (lf 8121147495) (lf 15436144742)))) (node (node (node (node (lf 1089541) (lf 126454038577176) (lf 1089541) (lf 1089541)) (lf 7449600047) (lf 6376104027) (lf 8523849851)) (node (node (lf 5436088337) (lf 109963645616186) (lf 5436088337) (lf 5436088337)) (lf 103366643761306) (lf 130307766132901) (lf 3178761)) (node (node (lf 4228128799) (lf 136354877866086) (lf 4228128799) (lf 4228128799)) (lf 13758963909) (lf 9150666052578913616040) (lf 3162443)) (node (lf 56628003282983) (lf 1712335) (lf 62129856946257) (lf 3473785))) (node (node (node (lf 1237127) (lf 126454307012636) (lf 1237127) (lf 1237127)) (lf 62125695672337) (lf 1826911) (lf 140754468831420)) (node (node (lf 15944596496389) (lf 16107044931) (lf 15944596496389) (lf 15944596496389)) (lf 16980091053) (lf 1071984270166769830) (lf 3522841)) (node (lf 14966841503) (lf 44535120453701) (lf 62129722662957) (lf 3391835)) (node (lf 6715398561535624495238) (lf 101553901283135817486237712) (lf 141303419347177) (lf 3473791))) (node (node (node (lf 92919001391241) (lf 131952670539816) (lf 92919001391241) (lf 92919001391241)) (lf 3959873587) (lf 53332690018385) (lf 140754602934462)) (node (node (lf 86871620378758) (lf 15034081376) (lf 86871620378758) (lf 86871620378758)) (lf 17114325179) (lf 62129454227529) (lf 3391789)) (node (lf 15100813465) (lf 647245) (lf 139104396091565) (lf 3457381)) (node (lf 1044928033423917192) (lf 1613973) (lf 958515) (lf 13422362631))) (node (node (node (lf 647185) (lf 138550008840236) (lf 647185) (lf 647185)) (lf 12752183462) (lf 9445746397716005191840) (lf 17249050865)) (node (node (lf 102815008792731) (lf 16107044950) (lf 102815008792731) (lf 102815008792731)) (lf 104466222547104) (lf 136904835915977) (lf 3350935)) (node (lf 11342749859) (lf 100344827939109294114897932) (lf 69826438324327) (lf 3375473)) (node (lf 59927477723173) (lf 48934106505241) (lf 8523800663) (lf 16644104312)))) (node (node (node (node (lf 10000343173) (lf 139648178307096) (lf 10000343173) (lf 10000343173)) (lf 11745452199) (lf 53332555816989) (lf 8523833451)) (node (node (lf 10805715085) (lf 123157785346106) (lf 10805715085) (lf 10805715085)) (lf 68723570860077) (lf 129757741613220) (lf 3162383)) (node (node (lf 6375596055) (lf 138554572243056) (lf 6375596055) (lf 6375596055)) (lf 125907571875973) (lf 109412288176133265261609002) (lf 3457357)) (node (lf 88858040197222780681601030) (lf 1712209) (lf 62129722695761) (lf 3219847))) (node (node (node (lf 40133852209157) (lf 139648446742556) (lf 40133852209157) (lf 40133852209157)) (lf 11879702701) (lf 53332690001951) (lf 69827243663423)) (node (node (lf 10268876933) (lf 13893173320) (lf 10268876933) (lf 10268876933)) (lf 1564735) (lf 1908841) (lf 3359011)) (node (lf 53328528777233) (lf 99135164195684672269221896) (lf 59930162339885) (lf 3342687)) (node (lf 1384489) (lf 132506252353741) (lf 132507057660081) (lf 10201653272))) (node (node (node (lf 6198790635083801870468) (lf 100067101294636) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12617810068) (lf 106389051217826615441096736) (lf 141304359002353)) (node (node (lf 1677910025) (lf 15436734566) (lf 1677910025) (lf 1677910025)) (lf 17114325167) (lf 57731139051561) (lf 3309873)) (node (lf 2886000675) (lf 12175328519692063703106) (lf 139104127393965) (lf 3408231)) (node (lf 32438747504683) (lf 120960776175764) (lf 1007715) (lf 1695879))) (node (node (node (lf 1187975) (lf 109963377180726) (lf 1187975) (lf 1187975)) (lf 3691323417) (lf 6913040483) (lf 17248952545)) (node (node (lf 33537319477275) (lf 125359358771296) (lf 33537319477275) (lf 33537319477275)) (lf 140750240481440) (lf 132506789388489) (lf 3227973)) (node (lf 15369281699) (lf 14832738501) (lf 132507192090855) (lf 3482023)) (node (lf 97318390292645) (lf 66526963769369) (lf 7986667575) (lf 85772107743256)))) (node (node (node (node (lf 11074117765) (lf 102265050841116) (lf 11074117765) (lf 11074117765)) (lf 16040452263) (lf 68725987057693) (lf 2072701)) (node (node (lf 14026940553) (lf 136351925076026) (lf 14026940553) (lf 14026940553)) (lf 12685107357) (lf 61029808365639) (lf 3293455)) (node (node (lf 10805829783) (lf 139654889193596) (lf 10805829783) (lf 10805829783)) (lf 1630279) (lf 1941613) (lf 3342673)) (node (lf 100616656707747) (lf 62128917192781) (lf 13577312605488242360368) (lf 3441021))) (node (node (node (lf 40134926082057) (lf 11274838056) (lf 40134926082057) (lf 40134926082057)) (lf 11879686313) (lf 105784551419033653416149022) (lf 14093884496544902529086)) (node (node (lf 1220741) (lf 126457259802696) (lf 1220741) (lf 1220741)) (lf 69823216705583) (lf 57731273498665) (lf 3227943)) (node (lf 10805829785) (lf 114912455598217) (lf 132507057873069) (lf 3473761)) (node (lf 92919941079177) (lf 132506252353681) (lf 9445818464107210014896) (lf 11275395112))) (node (node (node (lf 24740957921293) (lf 11543371820) (lf 24740957921293) (lf 24740957921293)) (lf 12617810068) (lf 123710025212121) (lf 17249067257)) (node (node (lf 720660063086346376) (lf 16644694136) (lf 720660063086346376) (lf 720660063086346376)) (lf 140200551833759) (lf 66527500509225) (lf 3473719)) (node (lf 11476983971) (lf 15705161932) (lf 9298226494919463764140) (lf 3539303)) (node (lf 102815948431523) (lf 12618104419557713690646) (lf 8389599349) (lf 15033491552))) (node (node (node (lf 1433735) (lf 123157516910646) (lf 1433735) (lf 1433735)) (lf 171527438139416) (lf 6913024035) (lf 3195139)) (node (node (lf 51129237020685) (lf 138553498501216) (lf 51129237020685) (lf 51129237020685)) (lf 811075) (lf 128108474212521) (lf 3211591)) (node (lf 15369314469) (lf 14832738445) (lf 140203907735727) (lf 3391859)) (node (lf 8707709976289488486564) (lf 15101272217) (lf 13872496543863466164312) (lf 102264782405656))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x248626684bb1219 0x248448184c11209 0xfa41fb88089247 0x23a41f688ba924b) (w 0x24a61f988b8924f 0x1162493c92707d2 0x1172495c4170862 0x128a496c39f083a)) (q (w 0xf7a0cac1950ad6 0x24be2fb80c707d6 0x32498c17d0019 0x5bc498493382ba) (w 0x5e40c2850a9263 0x1a5c3ca86d4926b 0x24de3ce87888dab 0xa4c31149398f36))) (q (q (w 0x24f630a86229277 0x7440e9815b0369 0xefc0a88472927f 0x18ba4a0c3e5124e) (w 0x1e143894943855a 0x251600283570d02 0x18b44a3c42906bd 0x15341af4949916e)) (q (w 0x22dc2bc89491297 0x1ddc3a749498c96 0x143418680929b 0x19fc3cb86988d03) (w 0x3a4341c00500ea 0x414080806101d6 0x25462818604929f 0x9240e9809f0b8d)))) (q (q (q (w 0x1ea436c495389f2 0x25563d487548db3 0x121c25189578e92 0x17d423b816b0322) (w 0x60c0b9800c92b3 0x25761df847092b7 0x181a4a9c17f12a5 0x2544420495f880a)) (q (w 0x258e3ce879a92c3 0x121a4b2c42306bd 0xb5432749678a6a 0x152c0c2849292d3) (w 0x1a1c3bf85dc92d7 0x11dc25187570eff 0x13d40c888bd0bc6 0x17d44a886051082))) (q (q (w 0x24fe027893e92db 0x223c30a824f12d9 0x22fc2b1864f059e 0x2524462864b0af6) (w 0x21a4b6c96910ee 0x24fe16c8247127e 0x50c23983b706bd 0xf944a08927010e)) (q (w 0x21a4a0c7d1116e 0x200a4b7c14302a2 0x107c22c4971809e 0x4fc0a5808692e7) (w 0x1d434286a092eb 0x259a350c7050d0b 0x58c0bf88bd08ee 0x7440e4893510ba))))) (q (q (q (q (w 0x1c1646185df117e 0x11dc0e984f91179 0x62c0da84a302de 0x21dc2fa87d10e0a) (w 0x1e1c3468755117e 0x13c3c486870e96 0x2f412f47058492 0x3be077828c926b)) (q (w 0x259e123813f05ed 0x17724bac97505ed 0x17fa3bec68d0efa 0x21c38285df1282) (w 0x200c123897505b2 0x230c13c827b1082 0x25a443b85f512da 0x22dc2bc857f0ac6))) (q (q (w 0x192c2bd88bf0fa2 0x24fa382c949118a 0x1814461493f85aa 0x12dc45f84c91283) (w 0x2526325857b0e0a 0x9724b4c14d010d 0x25d60bf896d8172 0x1254249837906bd)) (q (w 0x12dc45f84bb117a 0x15e445b857b0e0a 0x5c400643798c96 0x21043e883790302) (w 0x22fc25d88bd1292 0xde6382864b0af6 0x25024a4c7a90f31 0xde638284b706f2)))) (q (q (q (w 0x32382c3f11171 0x128a4a0c177030e 0x147c31749778322 0x17342e4897692f3) (w 0x25ee2a9835e92ef 0x1eb4392c78d0e49 0x1b763c686dc92fb 0x15044bd497f8f5a)) (q (w 0x260621a845892f7 0xf724c1c5690b39 0x1e1a346c68d0e42 0x261e251898592aa) (w 0x324c4c78d0f15 0x24c412c498b8042 0x1e9e3d487a6931b 0x22f42f0866b1185))) (q (q (w 0x26464a08258931f 0x2e44c9c94104b9 0x1b8634586e0932b 0x2e44cbc2ad04b5) (w 0x1d663c687589333 0x1f444c782ad1321 0x26463d3876e931f 0x10d44cdc59d0c7a)) (q (w 0x19d446388bb0ad2 0x12dc2e585c90cbe 0x13d446084e3117e 0x177c46185e3117a) (w 0x21724cec98f118a 0x1dc24cfc22d0552 0x267445c49a192c6 0x147c1e78496933b)))))) (q (q (q (q (q (w 0x2104460899f133a 0x97412c84fd09ea 0x178c45e85df1186 0x18224cec98f118a) (w 0x9744ce849507a6 0x177c46185e3117a 0x1cea4cec98f118a 0x11644cfc79b0f3a)) (q (w 0x269620286089347 0x26723a0c7430e81 0x23142f188bd1282 0x18124c7c7d1131e) (w 0x13d4301499d89c6 0x26a61e38494934f 0x9bc139812b019d 0x178c4c988bc9357))) (q (q (w 0x264e3e882ad118a 0xd5c34c87970e21 0x15ac2b289ad80ea 0x26c61e48606935f) (w 0x19024c9c993131e 0x1ea43b749b3857a 0x181c1e4825a936b 0x3c24c7c993131e)) (q (w 0x1e9c39c49938252 0x18324dcc63d136f 0x91c2e249bb89fa 0x2e420180e2937b) (w 0x270612381d0937f 0x16fa4e1c14f1091 0x2e41eb49c5848e 0x27261568630938f)))) (q (q (q (w 0x1d324e5c7cb0019 0x1f44498474d8f1a 0x19dc1dc8474939b 0xc4c24849cf8806) (w 0x274e335860c93a3 0x100428386670c19 0x275e0bc886693ab 0x12524ecc2a904b1)) (q (w 0x277627f89db8626 0x18224efc7c30019 0x91c43549e189f6 0x5e40e449e3847e) (w 0x1fbc00649e5847e 0x1b3e3ce86ce93cf 0x27824f4c51906bd 0x153c31749e1881a))) (q (q (w 0x27b6206860893d7 0x10344f7c5070c11 0x27ce156825893e3 0x27d614d82951141) (w 0x1d2a4fbc16f04b1 0x27ee3b889f98f3a 0x1d2a4fec239010d 0x1ddc368474b926e)) (q (w 0x1a2c35846d18f42 0x24de20689d28d63 0x274e1c783910695 0x27fe11c81a303a1) (w 0x21a500c2d104d9 0x28161098a038242 0x2802503c7430f45 0xc40064a018346))))) (q (q (q (q (w 0x282e16680869413 0x1932506c17913b1 0x284632c8a0f85aa 0x1014509c66b0c0d) (w 0x11dc25d848a942b 0xd2418783c2942f 0x10043044a198696 0x28763bb87a09437)) (q (w 0x1b460fa86d10c45 0x282250fc2d504e1 0x18543124a0982b6 0x183c29a86229443) (w 0x2896498825c9447 0x1e242ff4a278172 0xf0a343c6871453 0x274c1a4834b0622))) (q (q (w 0xf0e2bd864c8697 0x962515c57f010d 0xb7c13842b38566 0x28b62f4884685bf) (w 0xd7a517c17304bd 0x19cc3064a318a7a 0x28ce10c80868c1b 0x9c251ac1a3010d)) (q (w 0x141c50d4a378592 0x1d564da87549473 0x26d60e8815b03a5 0x28ee16b82d9010d) (w 0x190451ec7a70f31 0x28c62a68a30947f 0xf5a4c6c7b71319 0x4845194a418626)))) (q (q (q (w 0x47608e828d051e 0x282a519c4350c81 0x5fc12e4a0b8596 0x291632a86309487) (w 0x9c2523c71106ad 0x19643174a49856e 0x293628f86329497 0x211a527c5690b35)) (q (w 0x8ec2e24a5187d2 0x17643204a538afe 0x186c14145d58baa 0x19142e8864294ab) (w 0xce404683348c87 0x19163078622811b 0x295e19584f30651 0x121a52cc3ab0b41))) (q (q (w 0xd5a52dc5e108ee 0x21a33ec67d0e1e 0x21a10ac0a1042a 0xb5c326470f877a) (w 0x92c11e808694bb 0x29861f8882894bf 0xd221e1c2d50785 0x1242531c04b062a)) (q (w 0x1b643cc4a658a76 0x29a6189834294cf 0x1b92535c5770959 0x33404349499292) (w 0x29be2bb84aa94db 0x28ae0a181511455 0x29c60c0831b0929 0x292a539c4e513b5))))))) (q (q (q (q (q (q (w 0x2840434a75855a 0x24e43114a778246 0x133429585ff14f3 0x1a743b486ec94f7) (w 0x29fe14e825894fb 0x2a060a5824505ed 0x1c82541c2c90519 0x19cc30247218f52)) (q (w 0x288a543c4f5150b 0x175c3114a238bc6 0x28fc3114a89890e 0x28fe30a82bd0be2) (w 0x2a2e26e83a50675 0x121a4b4c14112d1 0x1252546c6290bae 0x1d0c3564a8f862e))) (q (q (w 0x3ce09280f29523 0x2a4e10b815f03cd 0x171a54ac19f04dd 0x179c4894a978a0a) (w 0x2a6e29784869533 0x1172389c71306ad 0x199c4a84a9d874a 0x2a862708492953f)) (q (w 0x9621bdc37b092d 0x1e343634aa382fe 0x2a9633586048d8f 0x2a9e2ff874b14b5) (w 0x180a554c1a704dd 0x2f412d4aab89de 0x2abe05c825a955b 0x2ac619084770941)))) (q (q (q (w 0x1aba34cc69900e9 0x14ac311468b8d16 0x281c35646af8bc6 0x281e1fa8a9c8d5b) (w 0x11723a7ca1d0e9d 0x2a761d28a1d826a 0x8ce11986d500e9 0x8de1208237010d)) (q (w 0x26aa36ac3210949 0x26842d04ab3833e 0x26aa55bc623156b 0x19cc4a84ab98356) (w 0xc0428f84969577 0xac61588258957b 0x18a455fc74f090d 0x2b062f185d90bb6))) (q (q (w 0x9ba561c2ab04ad 0x8745014ac58346 0xcea501c27304e2 0x17a447a4ac7874e) (w 0x2b2e1f488f49593 0x1262566c2771115 0xa8c12f4acf8a96 0x1c5638a835695a3)) (q (w 0x1854569c41f0c49 0x2b5e4aa879895ab 0x26c00b80dd00b1 0x2b66390870681bb) (w 0x12aa56dc33507b6 0x1e143494add8af6 0x2b7e06083de8d27 0x1e2e3c5878d0ee5))))) (q (q (q (q (w 0x17fa570c05503a1 0x1bda571c5e9099a 0x19ec00246f78f0a 0x17a42ff467b8f2a) (w 0x2b9e307864095cb 0x742574c43107b5 0x2bb61248aeb80a6 0x1242577c51d03c5)) (q (w 0xe942d04af189ee 0x14d4299890495e7 0x2bde122808695eb 0x2be624385d30bfd) (w 0xe3c2e24afb899a 0x13c0524afd872a 0x27f612289fc95ff 0x2c063df84df0fa1))) (q (q (w 0x2c0e42084c9117d 0x2c0c26f84c71099 0xb4c16880869607 0xadc0608274960b) (w 0x2c2606083dc960f 0x21a54cc5e51531 0x158c31f4b0b8256 0x136445f4b0d856e)) (q (w 0xdf44f44b0f8982 0x28d24f4c5c50b8e 0x28d6138826f019a 0x12ca343c6870f35) (w 0x170a3cdc3950722 0x1712588c5790a7e 0xbd2589c4eb0af6 0x10d444a42f5859e)))) (q (q (q (w 0x2c5e44b88a3162b 0x2c662f485eb10f9 0x1d234ec7690d39 0x304070476994fa) (w 0x2c6e307862494fb 0x2c760c88569094d 0x11ca58fc9390c49 0xf6a590c393071e)) (q (w 0x297a591c455065e 0x3be167829f01de 0x2c9621e843b1359 0xbd2593c0f10519) (w 0x170a077c29f01de 0x17fa17ac24b077e 0x170a594c5e70982 0x2402595c37306fa))) (q (q (w 0x24e43104b2d85aa 0xbc018826c965f 0x2cce2bf85c29663 0xdfc59ac01d00d5) (w 0x2cde0278aff01ce 0x1d9259cc7a70f0d 0xd5c2b987110f2e 0x1c462d6865086af)) (q (w 0x281259dc4c70bfd 0x1ea43724a058142 0x1bae37886ea8dcb 0x16842b382311359) (w 0x136c4824b3d8b36 0x11c0e44b3f89aa 0x1633f8004808f 0x8c433fc769058d)))))) (q (q (q (q (q (w 0x8a431e859d0232 0x1d23b4c63f0b3a 0x199417b469d8d3a 0x131c4474b4185aa) (w 0x11dc2514b439136 0xbda5a3c569168b 0x3c25a4c2d50cc6 0xb406e4107820e)) (q (w 0x2bbe10d8aee81bb 0x162202ec02d00b9 0xe4c2224589872a 0x111e1c98446888b) (w 0x6d22c3c3950b0d 0xc40d741b58062 0x16161ca8584835f 0x6ca0d8c0310361))) (q (q (w 0xbc06841b38062 0x33e01780ce81a3 0x1621e0c38f0781 0xb402b4059805a) (w 0x16e016805a80af 0x85253bc39314ed 0xb6c3294215872a 0x32e01380ca85b7)) (q (w 0xeb21d8c3870761 0xac19143ad870e 0xc9601583248647 0x102193c02b064d) (w 0x940214041804a 0x10e17d830a804b 0x1102185c2fb0619 0xe2c21f430d8716)))) (q (q (q (w 0x11061c68574887f 0xeba2b9c38d0ae5 0xbfc24043af870e 0x66601481988903) (w 0x65a064c0270191 0xa40cd41978052 0x15d62f08a168337 0x298a50bc4bb14b5)) (q (w 0x53c4e74a5b8806 0x298e2828aec939f 0x2b8a0cac5f50329 0xfa45724ae38bc2) (w 0x256625f895895cb 0xd5a08ec0830239 0x178c53d4357871a 0x27a657e89e894f7))) (q (q (w 0x2c8a576c5e115f5 0xa544a74afb87ce 0x563448014929f 0x1d2344c69b00e9) (w 0x1a7c03a46978d2e 0x24e351809280eb 0x2a234dc6a50151 0x1acc08d40a98d4e)) (q (w 0x1a7e35c81588237 0xdba0acc6b702b1 0x1cbc208436f8e2e 0x104639684108d47) (w 0x145a240c7470901 0x1d8428b46a58ec6 0x1a9e3c085dc8a2f 0x5622eec7830bb9))))) (q (q (q (q (w 0x1ea420841598f52 0x145e3d485168823 0x1d6a359c7770e15 0x1ddc3ba46b78eee) (w 0xdbe3bb836e8d73 0x1c32352c7770d49 0x1d0c394470b8e86 0x24e3a180928e1b)) (q (w 0x1b9a34dc7430d35 0x1e7434f46e78f3a 0x1a8e3ce86a28d3f 0x1a9a384c78d0e11) (w 0x1bc436946a78f1a 0x1b2e37886ca8da7 0x2a200ac6f10029 0x1e5437e40a98de2))) (q (q (w 0x1aee3ca86ba8de3 0x1bd234bc7950d2d 0x1e5c00246f58f2e 0x1bf63cb8a46800b) (w 0x1afa380c7850e01 0x1e1437146bf8f0a 0x12063c284808dc7 0x1be2381c7350e05)) (q (w 0x1cd403a46f98e6a 0x1aa637786a880eb 0x1b32361c6ef0d85 0xbf419146cd8dde) (w 0xc9617e83248647 0xc8a193c2fd064d 0xe2419243238712 0xc9e1c48326864b)))) (q (q (q (w 0xca2377c7d70019 0xe4419543298722 0x1c5e3e6800c8657 0x295a394c7d50019) (w 0x1f44006472d8722 0x1cd63df800c8e5f 0x323a1c7f50019 0x1eec00647478fc6)) (q (w 0x1d863f3800c8eb7 0x323b1c7db0019 0x1edc00647758f8e 0x1e063f9800c8eef) (w 0x323c1c7df0019 0x177c57247858fd6 0x1f603e811c8f1b 0x24fa077c66301dd))) (q (q (w 0x34406f411d85ae 0x1441de80a48f2b 0xfdc1f988028f2f 0x202c1fc88ba8f3b) (w 0xfe440447a98f3a 0x1c1440147cd87da 0xfe43fe47058f9a 0xfa446547cd90ee)) (q (w 0x23a41f8880a8fab 0xfcc46747db924a 0x1f5446747f5916e 0x24fe06682708fab) (w 0x291e1df866108e9 0x212252bc12501a1 0x932572c8f709aa 0x13a43014b2380f2)))))))) (q (q (q (q (q (q (q (w 0x2d3628c85869697 0xc9e1c486a1064d 0xf7a5a7c22d0b41 0x19ac4e44b518e1a) (w 0x2d560eb868296a7 0x2a2a5abc42f08b1 0x18125acc03f07ea 0xe7c4d64b5b89d2)) (q (w 0x2d7e0b9825896bb 0x2d8603a876b0ae5 0x8ae115805f03e9 0x5624acc56312b1) (w 0x26b25b1c1d908fe 0x1eb25b2c4330872 0x11dc2524b678e12 0x2dae384877296d3))) (q (q (w 0x2db634487010649 0x2dbe2f685690c7d 0x1bf2519c5ef1465 0x25f41ed4b718ace) (w 0x18fa5bac63d16e7 0x87c2c34b778bde 0x2dba2c3c4ab0962 0xa4c12d4b798c36)) (q (w 0x2df6271849296f7 0x1de25bfc61b1465 0x27ec2ce4b818e82 0x2e0e43d835e93f7) (w 0x9bc139812b019d 0x16125c3c18b170b 0x5ac2434b898a32 0x122e3a9848a9717)))) (q (q (q (w 0x18ca5c6c4b511ad 0x26442ce4b8f8a82 0x2e4e2b48b791723 0x266a5cac5ef11e1) (w 0x12424cdc4c50ad2 0x2bc25cbc31109ca 0xb0432043118622 0x148423c848695e3)) (q (w 0x15a42f6863c9733 0x2e761698a5e9737 0xd7a5cfc18304ad 0x15b431f4ba1908a) (w 0x2dc25d1c61b057e 0x2dc62d0859d073e 0x2e9630d843915e1 0xe411883ab0125))) (q (q (w 0xe341c5863c8073 0x43c08886408127 0x186c08b8af08223 0xe609c8038822f) (w 0x116a578c65911c9 0x167a5d3c3870716 0x1a625d4c387071a 0x2dc62d08b710756)) (q (w 0x121a5d5c13708b9 0x304138416782ce 0x62c2514bad87ba 0x2414469894a975f) (w 0x2ec646d835e9297 0x2ec25d9c5470aa6 0x252a2a7c54f0aae 0xb5413745579766))))) (q (q (q (q (w 0x1d963b284409297 0x2e7617c8b9d05e5 0x20ea5d8c72107bd 0x1f844d64bb5857a) (w 0x59a5dbc8d11156 0xe342cd416788f6 0xe2c22a4bb9870e 0x5dc4ef4bbb870e)) (q (w 0x206a5dec187030a 0x18fa5dfc2ab0552 0x22bc4d64bc18ace 0xaf431f4bc38fd2) (w 0x2f1e0cd81bc978b 0x12b25e4c18513b1 0x2f362758bcb8356 0x2f3e3dc88211359))) (q (q (w 0x2f46389847b0d01 0x28ea5e9c5790c95 0x90617982f90482 0x18925eac4791715) (w 0xae43444bd792c6 0x6e425142bb8576 0x2f662b485ed0b3a 0x18125edc7090f3d)) (q (w 0xe7c4d74bdd8cbe 0x26be2d0859d0756 0xe245d48b6b0675 0x2ec3974b6b870e) (w 0x26e422a4bdf9046 0x90615482409373 0x2f86299822d156d 0x12c4255821f035d)))) (q (q (q (w 0x2f96155825a97c7 0xbe25f3c5351715 0x166a5f4c2430552 0x18f25f5c6231342) (w 0x188a5f6c5ef086a 0x14d45f7c94d0f42 0x5cc4e54bf197ce 0xcea5f9c2590306)) (q (w 0x167256cc3db15b2 0x2fde3228bf59342 0x2f6635c8bd9090d 0x2fe631e89910b35) (w 0x2b425fdc2ab103d 0x1c341ed4bfd8172 0x1c341ee4bff8eba 0x10c37a86909803))) (q (q (w 0x31406186828d23 0x1bd62938bd48d07 0x9bc13881ad14d9 0x1adc36f4a6d960a) (w 0x63c35083228dbf 0x1c4a350c4a30942 0x9625eac3230e02 0x1932601c1790546)) (q (w 0x1252602c21d043e 0x1a9c3cf4c0782fe 0x21cc30a88889813 0x303601f833c9817) (w 0x18ba607c17f04ad 0x265c45045478a8e 0x61c0bb89ca9823 0x2f6e5ed86269827)))))) (q (q (q (q (q (w 0x25ea60acc1304b9 0x19543034c179126 0x306e359873e9833 0x30760be816f1395) (w 0x304260fcb9117d9 0x304660a88990bc6 0x18ba60ac5190c5d 0x1c343ae4c21982e)) (q (w 0x251e44989469847 0x309630483c91821 0x178c4508c1d13e5 0x309661284fd1132) (w 0x2264613c2ad1545 0x227c2ef85e11142 0x5dc4ed4c25984a 0xf4c0bb84949853))) (q (q (w 0x30ae60885e31132 0x223a301c4010c05 0x30ac3044c2d8802 0x227a615caa51142) (w 0x309441e8c2b04fa 0x1ffc05c8c109857 0x28c43174c2b9856 0x26c46084c2f9126)) (q (w 0x18c42a289469863 0x19ac6184c338c5e 0x128419088949863 0x8b42ce876f12aa) (w 0x15a45e488590a66 0x178c44c85cd0b92 0x2f6a61acc25107a 0xc8444b8a8b083e)))) (q (q (q (w 0x14cc44a83e507fa 0x96442c86070526 0x22642e58bc90cbe 0xfc05e881f0bc6) (w 0x20f460880b90ffe 0xff43034a8b984a 0x30d454588a297b7 0x13ec44d889d111e)) (q (w 0x22640bb84e309ea 0x12dc61888a10bc6 0x305c24b4a8b9856 0x177c4508c11079e) (w 0x227c2f0889902ee 0x2fc4e54a8b9516 0x2a2e5458c11182f 0x2f6a608c3211761))) (q (q (w 0x91417c46698cd2 0x1282615c147184b 0x19ac6174c3197fe 0x1d542504c2f855a) (w 0x30de2b48a4f186b 0x192c32682d90889 0x228c31889470a32 0x11dc1d28321186e)) (q (w 0x13f42838899111e 0x2a9425b8669112e 0x18bc28f8c2f113a 0x22542f982ad0cd6) (w 0x30e62008a12928f 0x30bc24d89470a12 0x19ac55282ad1842 0x6f40c589aa928f))))) (q (q (q (q (w 0x21cc2d0877b0d96 0x5ac01f83a504ee 0x13bc41e888f045a 0x22644a3889b09e2) (w 0x18bc42c851f1842 0xab4617889d1866 0x2a9425b8a150ffe 0x19a444b87cb0cd6)) (q (w 0x251e4af87fe8cd3 0x1672555c4011555 0x13742cf4c218a5e 0x141c3014c2f874a) (w 0x30ee27886049867 0xf6a61ec3210941 0x310639c8c3f8e42 0x2d72621c5010c05))) (q (q (w 0x186431e4b5d8756 0x311e1908b72988b 0x58c01a82230391 0x312e18183349893) (w 0x26b2626c3030909 0x25543834c4f8c32 0x313e30b8c4e98a3 0x2252629cbed1129)) (q (w 0x12aa62ac88f07ce 0x1a540324c578652 0x5e415940658d2e 0x2dbc2eb84a08567) (w 0x31661d2845a8d2b 0x2fb2611cc2307c1 0x15a4307833b16ce 0x225c45183e7074a)))) (q (q (q (w 0x39433a865f006a 0xc8433488a10c0e 0x225444784b7080a 0x2d9c0a58a0296cf) (w 0x2f62501c8930f96 0x1eac3d789f90d6e 0x2c5c2b4860f0c7a 0x14ac33a865f1146)) (q (w 0x20f444c860708ee 0x280c28384fb081a 0x12dc54588950be6 0x2762501c6691142) (w 0x121c42c8b6782c6 0x19a44508a8b17ce 0x15a4307876897b3 0x316e32f895e8ed3))) (q (q (w 0x1dcc3b48c5d9146 0x2f643a4874d0f4e 0x20f425b87c91122 0x226429584770a0e) (w 0x19a445085f309f6 0x15a45fb476984c2 0x317e27a849497b3 0x2fb44bec97d07c1)) (q (w 0x225458b832107ce 0x228c2f685690182 0x280e224865f1406 0x228c58b897d15cd) (w 0x9bc45082b705aa 0x112413e889f0cd2 0x62c19083e70be6 0x22524bec19110e6))))))) (q (q (q (q (q (q (w 0x19d417882b716ee 0x2ddc629889696ef 0x2cbe59785fe96ef 0x2252629c5d30bae) (w 0x318633a889707d6 0x13bc44d87691129 0x1ffc1f286090ed3 0x3186339889d18c2)) (q (w 0x315633a8c55112d 0x3152631c52b1131 0x15a45584c5598c2 0x12e45a34ab18bde) (w 0x225c501889c968f 0x182444e8769111e 0x183c32f88a28ed3 0x19a445087691407))) (q (q (w 0x280c45047698ce6 0x105459e4a038cd2 0x316422a810f0836 0x197c4518b171466) (w 0x8143d386b90e82 0x2adc3cc87a10f46 0x2234448862317d6 0x19a44508a8b0f92)) (q (w 0x2cf644b83a5112a 0x43400d809500b5 0x2cc0a283d701ce 0x436209841f103e) (w 0x3186310899f08a9 0x197c58b810d821a 0x14ac5018b3d0526 0x223c44c883d074a)))) (q (q (q (w 0x13bc27184f1113a 0x2a2c3b4889b09d2 0x225c62a86691142 0xcea3b4c609096e) (w 0x1da2501c4c30642 0x2b5c3224769880a 0x1da2558c52b1562 0x133c55b47698cea)) (q (w 0x62c2534ad78a56 0x12ce27884b298cb 0x14ac42c8bc91131 0x319e33488a10a66) (w 0x207c634c13512e5 0x6ac60b825b0556 0x1d045f685691136 0x183c3cc87a30f4e))) (q (q (w 0x2ab440f4c6b9146 0x1884311841f0526 0x31545458c6718d6 0x19cc44e87690ffe) (w 0x225433a8b17112e 0x228432f88a30c1e 0x130c5274c558cd2 0xc8461b4c6b874a)) (q (w 0x226c4478477074a 0x17bc25b84f10a0e 0x30de33488a10a56 0x1da43e58c551355) (w 0x5c01081ce8ed3 0x268e4d1862498ab 0x31b62b685671359 0x2c5c30785690c79))))) (q (q (q (q (w 0x188a637c65f1146 0x286a291c5230c22 0x158c5d74c7189de 0x31ce27a8604975f) (w 0x18aa63ac5d70c41 0x13f43024ab5956a 0x31e608f827098ef 0x31ee63c84450c9d)) (q (w 0x305a63ec5ab141d 0x252a63fc7cb1566 0x228c63f825d0382 0xff444a8897186e) (w 0x2264302860712be 0x257a63fc76918ee 0x107c55a4c818ed2 0x2a2c1fe8897074a))) (q (q (w 0x12dc30386691142 0x207c63387690c0a 0x2f2442c822d0556 0x31fc41e82590526) (w 0x225a609cc13113a 0x1da45ed4c8387fa 0x283c254826e990b 0x321e30788a305aa)) (q (w 0x2fce42c82a917e5 0x321444b83a517c2 0x12dc33488a11516 0x31fc41e87690c0a) (w 0x1f2c55c8c16990b 0x321255ccc8104b6 0x14246438ab90526 0x19a4450832d1826)))) (q (q (q (w 0x227463f87690c0a 0x2ae63b48607185a 0x62c4be80c104e5 0x27e45f38bf292fb) (w 0x17cc4be84a50eae 0x11dc4478a8b0642 0x12dc33488a1112a 0x226c2808951107a)) (q (w 0x31cc44c860509d2 0x181c64187691572 0x1da63b489470ed2 0x251e21b84311359) (w 0x181a4becc4108a9 0x4b40684ab98cbe 0x304e33a895e97e7 0x257c2b486731139))) (q (q (w 0x228c58b860f16ea 0x304c44b83e718b6 0x21cc2fb86691142 0x257a616c3210ed2) (w 0x138c3044c418cba 0x432640c40518ff 0x2c5c3078b3d0526 0xf9c26b8a8b1146)) (q (w 0x19a4450852b12be 0x1824274889d074a 0x6dc64084051132 0x225c616889b065a) (w 0xbba086cc1318b6 0x225258bc2b70262 0xf5a086c7ff021a 0x38259ec3010826)))))) (q (q (q (q (q (w 0x2272616c1450166 0x13c4281889b0ad2 0x183c31f86091903 0x321633488a11146) (w 0xe942618c67149d 0x19cc33a889d112e 0x321c278889a990f 0x1822643c6070c12)) (q (w 0x318c44e4c8989fa 0x42a631c50309fa 0x2e4616814514ae 0xa4c3b4841f103e) (w 0x42e20986691142 0x32042178bf91139 0x11bc1cb84b70a06 0x19d40a784750c16))) (q (q (w 0x183c209810b112e 0x22843b488730be2 0x1ae4643410b8cd2 0x42c3104a578f42) (w 0x19a4450860f1516 0x2274281860c8217 0x42e52b810b18ce 0x18363348c631141)) (q (w 0x317252bc65b12a1 0x140c44e8895186e 0x181261bc899134a 0x10146444c638cb6) (w 0x42c5584c37986e 0x22845458c411146 0x226c25b840b0cd2 0x2264281889d09e2)))) (q (q (q (w 0x225c205860909fa 0x43441e8895186e 0x27c43ff410b8ffe 0x223a086c10b111e) (w 0x102e3ff810b13da 0x1674149822316ed 0x258c3b787ad0c46 0x128c3ab89550eb2)) (q (w 0x14ac0c8856908ee 0x13bc44e88991136 0x102c25b850109f6 0x2284545860f0be2) (w 0x223c3b488730cd2 0x3174086883d0216 0x196c621410b8ffe 0x2dbc2b48b90821b))) (q (q (w 0x2ac605686808817 0x42c3b4827710e5 0x2e465c8863e96ef 0x26de32089b708b1) (w 0x129261bc4e915b9 0x19cc62146df8dbe 0x228433a8c6e98bb 0x1da443985f50cd2)) (q (w 0x321e33a8bda98df 0xf82186c7310619 0x1d3c32247318642 0x216429a88989917) (w 0x323e25c840a991b 0x28ec1798a770c9d 0x29de12282390cbe 0x158c6408a3918ad))))) (q (q (q (q (w 0x183c6378bed1136 0x225444b86691142 0x1f2c5bb883d0cea 0x184429486228f97) (w 0x19cc3e5889c8c23 0x2ddc60e883c8f97 0x321458a8c8298af 0x20f43cc87a715ce)) (q (w 0x19a4450863516ee 0x2c563b488730be2 0x19146338abb1139 0x22845458b1518cf) (w 0x2c565bb883d0cd2 0x2284545896318cd 0x319e5bb883d0cd2 0x319c30287ab0f95))) (q (q (w 0x226c5a288988f97 0x12dc27884fd1902 0x20f463387570f96 0x2c5413185f116ee) (w 0x962131c76910e6 0x1f2e149876998ae 0x320a58ac1b50391 0x258c3158c57883e)) (q (w 0x2ae433488a11516 0x98c4518bdd0c1a 0x207c5bb883d0f96 0x2282306c7690556) (w 0x228c55c866918ae 0xaac40f87cb04c6 0x2a7444b46698ed2 0xf94306873b07fa)))) (q (q (q (w 0x223c52b889d1572 0x98c4518bdd0a0e 0x207c5bb883d0f96 0x19a408587690556) (w 0xbdc51586508217 0x18364c284a684c7 0x171216fc0cd05bd 0x2e40734669872e)) (q (w 0x25bc2328b328ed3 0x1f2e17b826384c6 0x19324c2c32107b5 0x28ae2bd864b025e) (w 0xc2a54ec4e115b9 0x31e410a4add8022 0x2cce16a82f305e2 0x1c3e5898a2b0e1d))) (q (q (w 0x17125bbc2931545 0x21a62bc6770772 0x6fc1a34c67827a 0x31be12381ca837f) (w 0x25aa633c14718cd 0x1afc344496b89c2 0x24408c86889903 0x246101845d08b2)) (q (w 0x2972641c57b0959 0x1d2c2434a5d8b06 0x19ec37980428e97 0x105c21984548cf7) (w 0x2afe55f8a22990b 0x2c1404380cd04e9 0x2f4213ac2450472 0xe9422a4bd188f2))))))))) (q (q (q (q (q (q (q (q (w 0x324e0d382729923 0x325620b843308b1 0x96264bc2950509 0xe041bd4c9982ee) (w 0x20c04282e086f7 0x228c14c88369937 0x28c646f8a30993b 0x26f24bdc8df12f5)) (q (w 0x175c5ba4c9f8cde 0x17bc1f384351862 0x13c43044ca18642 0x8e011800c9947) (w 0x2b4a652c82706bd 0x107c4d14ad38c1e 0xca420689aa994f 0x18240d384b10066))) (q (q (w 0x2740e749ab89e2 0x5c0724ca98396 0x16c0724cab81c2 0x293c227863c995b) (w 0x1e643d384b90ad2 0x12d2227c7a10d72 0x100c1eb4caf8aee 0x4940674cb18166)) (q (w 0x32ce02981d2824b 0x32d623b84b90945 0x32de12782bd04d5 0x15a465a8c010eb9) (w 0x255465a4c01886a 0x288a65cc5690f32 0x54c17b4cbb92c6 0x32fe28c8588997b)))) (q (q (q (w 0x192a356c6ad01b1 0x32e2660c3950726 0x330e3108cb98bda 0xaf465b897f1465) (w 0x23ea4bfc5ef018e 0x19cc48c4cc58ce6 0x17b45a34cc78cbe 0x14ac3078cc2968f)) (q (w 0x18842cc84549987 0x1eac3d889630e82 0x16542c88c608b33 0x183c21a859917da) (w 0x11dc25c84868b23 0x16662f1852b0b2b 0x318616b857f0c99 0xbc2664c6550c09))) (q (q (w 0x19cc3c24ccb8592 0x333e15e8b78999b 0x2432668c67311dd 0x19ac48b4cd38ce6) (w 0x322c2cc4cd58ce6 0x5f43c24c8b8a56 0x5f412b4cd782de 0x322e2f18c8a99b3)) (q (w 0x336e2f1852b17ed 0x336266ec2bd16fd 0x5f43a14cdf8176 0x5fc4ed4ce182de) (w 0x183c2958c8e99c7 0x33960be8776991f 0x307e25c8569183d 0x9bc4aa818b1969))))) (q (q (q (q (w 0x323c2ce82b70ede 0x17b42b4852b0972 0x13418b8346991f 0x18ac2e58626862f) (w 0x4960928270868f 0x189e2958bef0b31 0x9ba315cb510eb9 0xd1a16ec1a305ba)) (q (w 0x4d420f845d133e 0x2d461d283f5133f 0x9ca5f7c0bf0019 0xd1a65ac02f0062) (w 0x58c3134ce78e9e 0x16840c58c4899d3 0x1ae4252833b0b32 0x1e844aa87090e9a))) (q (q (w 0x14ac23b87990f3e 0x10bc2b18c309893 0x42c167864f0c9a 0xc8462486230c2a) (w 0x202c1d288090be6 0x12dc51c880307fa 0x11dc30383e50c0a 0x14ac2f18c3b101e)) (q (w 0x25444088c77101a 0x11143254c318cbe 0x11a4090835f0a32 0x18c417c82f106fa) (w 0x11a63038a771496 0x201c3db8ceb855a 0x33be61a859a99db 0x197c6188ced1029)))) (q (q (q (w 0x33b605f87769863 0x263661882931319 0x29da618c3211011 0x267a678c23f0f86) (w 0x31ec17b4cf3874a 0x4b41364c7b85aa 0x70e12281c3010e 0xb54302864f18f6)) (q (w 0x20411c8cbc98f7 0xe4c63d4cbd80f6 0x31ee16a8cbd0c9e 0x118c2218af71681) (w 0xb7416a864f0726 0x70c17b4af78c0e 0x181457b8c7b18ce 0xb5416e864f0726))) (q (q (w 0x16120e1c2d51662 0x1fcc32682ad182a 0x3304675407f80fe 0x31c61184a095ef) (w 0x23cc5a0c5f50642 0x2314488888908ee 0x1934217856315ee 0xf9430284b70c9e)) (q (w 0x162c61d807f0c0e 0x197c0e1898d1472 0x192c22f844480ff 0xdf44f2855b0a32) (w 0x18c4317802d0062 0x31dc66082ad08d2 0x1e02234c6070b16 0x24ba57bc16f02fa)))))) (q (q (q (q (q (w 0xc8450187070e42 0x1b7c1354c15874a 0x2bdc0e446df8bea 0x305401a86df0316) (w 0x23cc47f8321018e 0x11dc127824507fa 0x231448888891476 0x42c23487f311c6)) (q (w 0x1fc15b82d9059e 0x30ec4c68a390386 0x181c1f28605096e 0x35c1f0407f8cbe) (w 0x11a639e845681af 0x1f8c4698ceb1211 0x1fe32f8c7700fe 0x20b467983fd11ed))) (q (q (w 0x1b7e1f282930556 0x23dc416829719e5 0xb3c4b78c670216 0x29dc17c82f105ae) (w 0x283443385330dbe 0x31dc45e87e311a6 0x33c417846df87ca 0xa6c08582cf1982)) (q (w 0x305667982930532 0x1f0a63dca0d1035 0x1f0e016803113ca 0xbe417882d718cd) (w 0x1f0c6788c7b197b 0x2f40bc8ac28f87 0x30543e18861104e 0x29dc17847c38a56)))) (q (q (q (w 0x24d2678ca3b18f7 0x24d20e3c2f1038e 0x185414b862702c6 0x1f9c0e382cf0216) (w 0x1f0c2f18c2b19e2 0x185414b8ce8838f 0xb3c0da810b0392 0xbc403d809b13ee)) (q (w 0x1eec53b8cf105f2 0x30ec30281c7105e 0x1f0c2958c150bc6 0x1bba0e3c60707ca) (w 0x209c3ddc9f719be 0xf942958c15038e 0x312431141c78c0e 0x42c41486150642))) (q (q (w 0x207441785f5053a 0x30540e382930556 0x181425b8c3b074a 0x14ac2f1860707ca) (w 0x1f0e6048622838f 0xf7c2eec70d0bb9 0x129434f8756982b 0x17d40c981d902d2)) (q (w 0x30520c9c24f08ee 0x178c34fc0c70642 0x93c30a84770bea 0x31ea615c3e511d2) (w 0x42a624c29d059e 0x23e43ef8c491856 0x181c0e388cf10fe 0x26c58a41c79876))))) (q (q (q (q (w 0x29dc67882f900f6 0x19ea3efcc3b13ee 0x24b41d5894f015a 0x208c20f8135133e) (w 0x65424287df0556 0x2554358874d0e82 0x1e8c0b1816902da 0x189c3cc87a50f3e)) (q (w 0x42c30a82970c46 0x11dc5068c4910ba 0x1f4445f88bb10ee 0x22d43e788a5116e) (w 0x181425b8c3b038e 0x1b7c29585e307ca 0x28e40e183fd0c0e 0x1fc32f8607131a))) (q (q (w 0x71e32f8bda80ff 0x178c55c83e50d3d 0x30ec48685f508ee 0x2414442824f0c2a) (w 0x236c624810b18ee 0x23044778a570fd6 0x197c51c8a570386 0x245a0e1c07f131a)) (q (w 0x197c3f588db19d6 0x1fe52b81c300fe 0x9ba0e1c60f0c79 0x251234fc2730256) (w 0x268a36fc303060e 0x99c25247df8bc6 0x29de05f825c931b 0x11dc36a4b1582fa)))) (q (q (q (w 0xe9c22d46d5897a 0x145e0ed8516874f 0x1eaa5b4c4bd16d1 0x6842564c2b9976) (w 0x31ee51e8b789893 0x96265dc1630b31 0x15a46504ce982fa 0x10043034ceb8986)) (q (w 0x33ce27d8a1a99e3 0x49615081251505 0x73a541c2c904dd 0x27fa654cca900b2) (w 0xca267ac07b00b2 0xb2409243298066 0x33d400c81ca824b 0x68e4ff81a30472))) (q (q (w 0x211a11cc5410c5d 0x139c25849ff99d6 0x14bc113859c99eb 0x10d42198bd499ef) (w 0x33e667588f097ab 0x32ca023c245008d 0x69c67a4cb3848a 0x33f61f388f099f7)) (q (w 0xb2c147815d03c5 0x11dc25e84868597 0x39606880e499ff 0x18a2680c079009e) (w 0x130c19a4d038e9e 0x15143174d05874a 0x342633586309a0f 0x246466385030c15))))))) (q (q (q (q (q (q (w 0x34360be825c9a17 0x199c4f54d0f816a 0x151e156854693d7 0x227a0afc15f0361) (w 0xcc195489f8216 0x1cb6019872c8657 0xd7a5a1cb43113d 0x224c1af4d1191be)) (q (w 0x2ece2a08bb29127 0x33122a2c5450a9d 0x1e403e454f8cea 0xc9e015832680fb) (w 0x3182188c5490621 0x17c465b4c618cc6 0xc5e27f8316996f 0x27225b1c25116c5))) (q (q (w 0x178c5f34cc58cde 0x338e27f8ce297cf 0x2aca56ac29915a9 0x20945e74ab38016) (w 0x2f0e46c8bc2979f 0x19ea629c5cd18a5 0x186c4bf467b85f6 0x330e2f18cc292ff)) (q (w 0x2f52313c5e30c4d 0x17cc5d84bd58716 0x274e4e98a189a27 0x2dd250cc38b16c9) (w 0x178c5f84b658bde 0x2c961c58b2496eb 0x1a0a4cdc5ed1335 0xe2c4a34027804e)))) (q (q (q (w 0x251e2f18ad68d07 0x31b256bc38716b9 0xfbc5a04b5d871a 0x1b7e17d86de9683) (w 0x98a5f8c5b918f9 0x19dc3e542638cee 0x2465d380908f97 0x26ba600c5f31801)) (q (w 0xd6c2b049af9752 0xbf45ea435b8ab2 0x113e2f6844e8ab3 0xa422b0c04f01bd) (w 0x173425242918a36 0x31b625f8b7497ab 0xbcc109809d1615 0x2e0a585c02d05f2))) (q (q (w 0x31f6317854d0a7a 0x125a68ac53b0925 0x9f441d4d178a76 0x1904107863c9a33) (w 0x198c2bc86509a37 0x14d40b586d09a3b 0x15e42e14d1f8bc6 0x24e45114d218a76)) (q (w 0x17141ba85be9a47 0x5bc0be877486eb 0x349e3b9859c9a4b 0xa2a4fdc56913f5) (w 0x5dc3ba4d29859e 0x163c22a4d2b830e 0x163e30c84330c7a 0x2b1a30cc4291705))))) (q (q (q (q (w 0xdf4318403d807a 0x34be32a8d2d8c5e 0x2302698c52b0919 0x22f2699c90509ae) (w 0x34ce69984d109ba 0xac269ac55506bd 0x150c69a4d3782e6 0x34cc267884a9a6b)) (q (w 0x183c5194d398b16 0x34f613b88129a77 0x8140de4d3f910e 0x27ec2ca4d41841a) (w 0x213c59f89148b2b 0x350e50d832893f7 0x9626a2c40501cd 0x79c0f2815d03f6))) (q (q (w 0x32920f3c08506ba 0x53c0a288cf083e 0x32926a3c35d06b2 0x33044734d498562) (w 0x35361f888ca9a97 0xe442554d4f900e 0x2fc3774d51872a 0xd0c3fa4d5384be)) (q (w 0x12142ff830107ca 0xe441c7874d1312 0x7e40fd8d529aab 0x32920fcc1e703be) (w 0x1914149829b126a 0x2cea0fdc35d06b2 0x276a59dc8b70fea 0x262459d8d5389ee)))) (q (q (q (w 0x7ee2f681fb0f3e 0x2bf627c824715f9 0x78c2af829d1931 0xd741ac81e703f2) (w 0xa9c12c41e7810a 0x7940f1815d03f3 0x2141ae81e70a8a 0x9640be86ee83c7)) (q (w 0xab40f2c25902de 0x151601086ee83cf 0x31ba32bc6571981 0x157c660c4f902fe) (w 0x34ea6abc35d06b2 0x79c6ab4d59856e 0xf4c6444d5791b6 0x157c0bf8c5f04ba))) (q (q (w 0xf4e1ae83590c3e 0x236c1e98a9f11c5 0x157c0e089f287a7 0xe541238afd0b8a) (w 0x236c1ae838f06b2 0x67c3774afd9aae 0x154403827b10f6 0xc5e1c8838f062e)) (q (w 0x2cec62fc4ab11ad 0x19143cf8989062e 0x17940bf81d316ee 0x238c2af88e70bbe) (w 0xe5433786630cee 0x147c1c8835d06b2 0x237c57e85af0b6a 0xc5e46d8d5707a6)))))) (q (q (q (q (q (w 0x177c2f0855711c5 0x2a7446b43d386ba 0xe442f285e711ce 0x283418b88448b6b) (w 0x24ec12c4317908a 0x2bf616a86509277 0x183c44982db11cd 0xe4c1ac83950c2a)) (q (w 0x256c12c42db86ba 0x2dde154895b8fae 0xd642af86670c09 0x326a644c48306ba) (w 0x5140788657051e 0xbe41788277100e 0x21ec3338083055a 0x9cc06d80ce8caf))) (q (q (w 0x96c010818902b6 0x120c0db808304b2 0xf2412e40838c0e 0x20a1e4c15b01b7) (w 0x32242d98657055a 0x120c5bb855f0cce 0x78c46d835d06b2 0x56c4d44083862e)) (q (w 0x214304826f0362 0x2a1c46940859aa2 0x1512041c8db0106 0xa4c12d82591932) (w 0x195e0a78b208a8b 0x201c2ff83e50faa 0x19143cf827d1312 0x201a590c4c90a8a)))) (q (q (q (w 0xfc43ea8c898cae 0x2c8462f4c9b87ca 0x16d62da8391072a 0x317e14d8aad1949) (w 0xd741ac86230526 0x1e344654d5790c2 0x13246ab879f1312 0x19dc4678d5111ae)) (q (w 0x21ea2dac60f0b6a 0x194416a8d5784f2 0xe542da88e70cc6 0x152c5d988e30726) (w 0xf4c18b851f11b6 0x235a2dac08311be 0x10942364d5b9aa2 0x35761c7839307ca))) (q (q (w 0x357e40383ff0cad 0x358613e8999100d 0x358e3c487d50bfd 0x13542f38a1713f2) (w 0x35745144d6591a6 0x179c50b8d6513f2 0x157c0b58d5111ae 0xe542e2824310c2)) (q (w 0x147c1ae838f06b2 0x3522514c8d309aa 0x58c3cf8621083e 0xd6423b8d651aaa) (w 0x1354467860f06ba 0x157c6ad85e511a6 0x19dc33788e711c6 0xd642da8a290cc6))))) (q (q (q (q (w 0xc5c28f88db06ba 0x16d604188df07a6 0x1bbc033818303f9 0x1884149841f194a) (w 0x2d9c4fc89631512 0x233c3fa85ff0f12 0x201a033c35d06b2 0x104c2388d4704fa)) (q (w 0xe4c3c489630c42 0x3222514c2db071e 0x2d9e2ff827d07ca 0xb6c0338a299452) (w 0xe4c1ca8afc80cf 0x17940d580669913 0x28a2033cc8911ce 0x28a664488e70bca))) (q (q (w 0xe5427580670969 0x24ea033c4b70722 0x27e44b18a1702c6 0x351e6b1893b85b6) (w 0x351c5b3893b0f11 0x239c2f2806711ae 0x157c6ab84b71912 0x147c1ae835911c6)) (q (w 0x237c1e9831703c6 0x16d42d785b30106 0xc5c6b088d311b6 0x1bba033c08311be) (w 0x232a0f1c1730306 0x7ec473493b8bd2 0x9e443d8c891452 0x123c43088e311ae)))) (q (q (q (w 0x19c2a58bb309c2 0xf4c2da84b70b5e 0x147c18b808311be 0x2c8446b406791b6) (w 0xbca041c93b09c2 0x329444981450592 0xd64149829b052e 0x195c3fa41fb86ba)) (q (w 0x235c2ff84eb07ca 0x2dd43cf84771312 0x20c46981fb1446 0x322412188e710c2) (w 0xe3c1ca85c31276 0x201c25b806711b6 0x9e443d82db04fa 0x1e341498a788107))) (q (q (w 0x233c05c88cb04b6 0x236c16d80830cee 0x201c13c887b096e 0x19bc4a1408384fa) (w 0x2f5a18bc06711b6 0x2d9c23887890826 0x24ec1c78393029e 0x152e0588be487a7)) (q (w 0x2c6c2d7c41f194a 0x233c59d878912c6 0x13dc27088d707a6 0x21840fd853511a6) (w 0x24ec644824311ce 0xe3c1ac83950b86 0x12dc03388db06ba 0xc5c471808305b6)))))))) (q (q (q (q (q (q (q (w 0x9e443d827d100e 0xd741ac85ae8107 0x28cc58b845883f7 0x2c6c14988cb086a) (w 0x1e443d389630e82 0x1f542ff87870f12 0x239c46785e503f6 0x20c2dc86630cee)) (q (w 0x201c18b88e305b6 0x236c13c827d10f6 0x2f45f24083896e 0xf4e3318afc83f7) (w 0x18ba2d7c393072a 0xe1433f45b58542 0x20c46f43858fa6 0x16e60bc82568107))) (q (q (w 0xa4c1548a2310c1 0x1e244b181e583ca 0x239c59d88e30caf 0x179c33186770cde) (w 0x91c46988d70b86 0x211427c84ed0a0a 0x236c1c783950106 0x96a041c8df00ce)) (q (w 0x19bc2de467f854e 0xe3c03388db0106 0x14d46b247d3872a 0x326446b884511a6) (w 0x1bbc4308bcb02de 0x96405a816303c6 0x237c471839504b6 0x355c42241e385d6)))) (q (q (q (w 0x170446f81e3048e 0x19c46d80830b7a 0x19dc3e98395071e 0x19c46d80830b7a) (w 0x2b0a0f1c395071e 0x61c37747d3817a 0x9f412388448feb 0x20c2e081e3100e)) (q (w 0x19c46d838f072a 0xc5c471408391be 0x237c04185df03c7 0xc5e0bb87f48107) (w 0x20c27a86730b79 0x19c46d838f072a 0x24ee339895e8feb 0x250a514c08311b6))) (q (q (w 0x3141c24a798ce6 0x35041f08a33007a 0x1e9c365870b052e 0x1d445ba8ca10e42) (w 0x2f9c16d87490ea6 0xfc1fa816b08ee 0x9dc43d83210be6 0x16bc47381e3086a)) (q (w 0x1fd4469827710f6 0x235c2818845096e 0x16f428088b709d2 0x19cc2e1824310c2) (w 0xe3c03383950106 0x232c514880711b6 0x78e64388ce80cf 0x22da033c08300ce))))) (q (q (q (q (w 0x138c6a8408389de 0x16be0678270870b 0x31623fac401116d 0x14bc09a85a11702) (w 0x7ec4308ca5045a 0xd741ac880716ee 0x257c03383a507ca 0x33ac46b838511a6)) (q (w 0x19c30284b70c0e 0x352c30387f5086a 0x2c456147f59196 0x1fd63fa81e28163) (w 0x25da46dc15b1709 0x14cc5fb859d0eaa 0x1d562b484c5045a 0x96446981630c4d))) (q (q (w 0x1d5443082a91792 0x19ac471860f00ce 0x1d563fa865f11ce 0xe945f08b7710c1) (w 0x234c69988b70bc6 0x235c1c28d5109de 0x233c033858b0eaa 0x19ac471860f0cea)) (q (w 0x1d563fa865f11ce 0x317a4bbc0b504ad 0x19ac471835d06b2 0x28a63aa82930fea) (w 0xa4c514895b10c1 0x56c54147558eaa 0x151414b8189113e 0x96c010895b10c2)))) (q (q (q (w 0x17e40db829304b2 0x21ec3fa866b11c6 0x56c5c645458eaa 0xe5446981890c4e) (w 0x256e0b180670722 0x844ad8c990ddd 0x260a377c25904b6 0xe1404288d7096e)) (q (w 0x20c255408580ce 0x323c5f088d7074a 0x21446984d10bc6 0x107c1a387a10d72) (w 0x1bbc17382ab194a 0xe54430822d0a66 0x19c1c8835d06b2 0x183c33a88cf036e))) (q (q (w 0x197c473866b11c6 0x15143aa887b0fea 0x32040cd408396ee 0xe1607a80f0810b) (w 0x237a177c14505dd 0x151647180831ac2 0x188a165c2cb0519 0xb3c32946ef8a66)) (q (w 0xd644498393072a 0x10841a3435986ba 0x53c073435d8a62 0x2bb400c83e50faa) (w 0x58c18b88d312b6 0x1e7c3a6898904ba 0xaa443085330c46 0x177c0db825b0526)))))) (q (q (q (q (q (w 0xb6c13e880700ce 0x237c13c887b0a8a 0x9f440380b90106 0x194a041c08311be) (w 0x139c25542db85aa 0x20c4228391072a 0x2112298c8d7062f 0x13c425540838106)) (q (w 0x197c325454591ae 0xe542a2465391ce 0x12122a2c0830722 0x14ac2f184770972) (w 0xd0c180831311a6 0x1eac28389f90802 0x232c6758bed116e 0xe441c7860f0ad2))) (q (q (w 0x151603385450106 0x194e1c983950ca5 0x78e329854503c5 0x9a415b826d10f5) (w 0x129c5b780c10316 0x1e1c4aa87a71822 0x177c1f683211652 0x237c26085e50c1e)) (q (w 0x1516033856903c6 0x234c430817b04b1 0x1884149852b0a66 0xfec23684131636) (w 0x1e9c4b18bed119e 0xe3c1c987870f12 0x78c46f85df0106 0x22dc03385690c1e)))) (q (q (q (w 0x326c46f46538a8a 0x194c594475583c6 0x19c0f188df0bbe 0x6fc53946538eaa) (w 0x234c3cd88b70626 0x17fc57184b709b2 0x177c0418391071e 0x6fe03381e311be)) (q (w 0x258c18b81e511a5 0x194c46b81bf0f12 0x237c2f280830eaa 0x17fa0dfc8cb03c6) (w 0x13342f285df0cae 0x20c03381e311be 0x237c0a78d4e83cb 0x18d430f81bf0cf2))) (q (q (w 0x194e033858b03c6 0x195e12e816f0019 0x201c05c80e70092 0x7941f286531a9a) (w 0x237c46980830fae 0x151429841e583c6 0x19e41fd88cb116e 0x78c31a861f037e)) (q (w 0x6fe0f280670b16 0xc5c46b85451195 0x13fc534453183ca 0xe3e0418391071e) (w 0x6fc1c78531116d 0x1d5446541bf83ca 0x78c46f87d50cca 0x237a0f2c1bf11ce))))) (q (q (q (q (w 0x322443d81e304f6 0x19946af81bf11ce 0x234a1c7c1bf11ce 0x17fc46b84cd062e) (w 0x78c46f85df1652 0xd6218bc1e500ce 0x237c2ef882715aa 0x233c0df88e703c6)) (q (w 0xe3e3c48963071e 0xe4604182930f75 0x14cc430817b0561 0xe4453d862311a6) (w 0x237c2ef80830c2a 0x258c0f2806703c6 0xd6447340678f12 0x19e1c78067037e))) (q (q (w 0xe542f582db10f5 0x239c0f188df0726 0x19c18b41bf837e 0x5f44bb4067837e) (w 0x238c0f38082837f 0xeac5d5406780ce 0x78e2b386a48107 0x26920f2c3211a09)) (q (w 0x26c02b41e789e2 0x14bc2688b8a8563 0xc5e268848685b7 0xb6e2e985c905b5) (w 0x28e04f80a303a1 0x2faa1acca711951 0x227a1c7c4cf0a56 0x6c18e43919506)))) (q (q (q (w 0xe4e18083d6863b 0x21a1afc06706bd 0x19c08e408780ce 0xe560338a0a823b) (w 0x25a2298c06712dd 0x19c52f454580ce 0x1a960338a348ca7 0x28ea077c06701dd)) (q (w 0x19c502475580ce 0x1eee0338b048f37 0x2e7211bc067046d 0x19c53647d580ce) (w 0x90603382408faf 0x1c3a3fac06718cd 0x19c131470f80ce 0x1f2e03387ca84c7))) (q (q (w 0x259213ac06704e9 0x19c65e480780ce 0x21160338d34904f 0x2c2a430c06713f9) (w 0xc641af406780ce 0x224e2f988ee90f7 0x21a245bc42906bd 0x23a2465c8630be6)) (q (w 0x17cc41748cf8be6 0x4d423448d39052 0xe941fa8b590e12 0x6be0ad81ae88d3) (w 0x240246bc2b704d9 0x2cca46fc6750cbe 0x2152471ca0f196a 0x6c2473c8c70a0e))))))) (q (q (q (q (q (q (w 0x136c460495b980a 0x17cc478496589be 0xc541eb4969921e 0x25de2f488f292df) (w 0x23c24c1c1ab1709 0x34b468849fd87de 0xf0e33183c2940b 0x155618c85550931)) (q (w 0x22f2505c3af08a9 0x320a514c4df09aa 0x21ec24a4a3589da 0x136426688bc9477) (w 0x241426988c094bf 0x17a44764a5f94be 0x24724b4c9690bce 0x15ec2574a699532))) (q (q (w 0x1cb425644af89da 0x17bc40444ad896a 0x2e5448e472d902e 0x2a665fa862294db) (w 0x39a57ec051010d 0x19544af4b05808a 0x2c5e0d584b09617 0x12c2590c3ff01cd)) (q (w 0x14ec6884b3389c6 0x14fc6884b3b8a92 0x23ba2a8c86d0aa2 0x21a5b3c9190bde) (w 0x279a5bbc14b027e 0x2dc0734b818042 0x2e560d38274971b 0x28d2042c0290109)))) (q (q (q (w 0x2e0412c4a35834e 0x279a5c0c9f704b6 0x12c25cec16f02fa 0x16a5d5c1a709da) (w 0x279a5ebc01900f2 0x279a602c177030e 0x6402d4c5f816a 0x1e409080df18cf)) (q (w 0x2db61c48b6c9907 0xf721d3c137074d 0x61c3c04115822a 0x178412e890902ee) (w 0x2b5440c4c898bbe 0x13542ff4c8f907a 0xb457e4c9b8bc2 0x329629e835e95fb))) (q (q (w 0x9bc0afc21702bd 0x101441942178516 0x61c0bb8782997b 0x34d661f87869a0b) (w 0x17fa2a6c54d1949 0x131c1908d479a6a 0x352e05a825c9a93 0x35362ef85e11211)) (q (w 0x1d8a6a7c7410f21 0x1a1a6a8c16f02fa 0x5f43c14d558976 0x1a1c3124d5782de) (w 0x35761cb845c9ab7 0x26da6afc4f713a1 0x13dc1a14d61886a 0x12fc5f34d638626))))) (q (q (q (q (w 0xadc5d64d6588ee 0xc4429d835e975b 0x27426b4cd5f1acf 0x61c3c14d679ace) (w 0x2174675886a9ad7 0x33ac4114d6d90c6 0x3c26b7c82f1062 0x308a6b8c28d019a)) (q (w 0x308e36a83e70642 0x35ce19083e707b5 0xd226bac02d01c5 0x1546bbc31309fe) (w 0x353e6a785fe9af3 0x2c1a6bdc68d0e71 0xbc4984b07833e 0x38e05c80e304ba))) (q (q (w 0x195a6bec6b30f1d 0x38c024802d0172 0x61c0bb873481c7 0x2d861c68b608caf) (w 0x18ba6bfc53d1741 0x132c461448f891e 0x2ab26c0cb03121e 0x61c3b042b5856a)) (q (w 0x13bc4f64d8382ee 0x3c609380f093db 0x49e5ae8c4f0c7d 0xd5c3b683a10d09) (w 0x27421d0cad70ae6 0x3c41474d8589f6 0xf9c64840f18516 0x17342464d87886a)))) (q (q (q (w 0x1c346b944898912 0x684258448d8f62 0xe341c586429b13 0x36366a882569b17) (w 0x317e4fb8c5f04b5 0x221443e8ceb10ed 0x36461498aae9b1f 0x38a6b7cd6f1051)) (q (w 0x1d5c4c64d93880a 0x12f423b877f182a 0x126c195498d8642 0x25543d386949b2b) (w 0x13c46c446958ad2 0x365e4a08a729b13 0xda61b4836d0911 0x128a652cca50c5d))) (q (q (w 0x1c7c5054d998416 0x339238fc6851432 0x2ec3c24a0b82de 0x366e51e862099cb) (w 0x23a26cec1770925 0x5cc39a4d9f964a 0x277a6d0c8390306 0x368e0bc816f02fa)) (q (w 0x1040de4da19b42 0x11dc25f8b8a9b4b 0x195e0bf86569b4f 0x36a640c817d0eb5) (w 0x288c29a874f142d 0x36b65ce88509b57 0x36be0b5852f0b29 0x336a6d8c53317b1)))))) (q (q (q (q (q (w 0x17fa6d9c5690972 0x131c190863b0c1a 0x262c33f460d9a92 0x61c3c24db583f2) (w 0x2d43ad4db782ee 0x2dbc59c8b289b73 0x39c0668afc9b77 0x1516204854501c2)) (q (w 0x36f60c1817313cd 0x32a2518ca310c5d 0x67c0e54c5598aa 0xdc00a848a9b7f) (w 0x96200ac06102da 0x1cdc21f448b9b42 0xbec17f84848e6f 0x55e0ab81989b83))) (q (q (w 0x2b426e1c07901a1 0x5fc1ac4ad18306 0x2d43c0435989fa 0x34e61968d389b8b) (w 0x27da2dcc2a90b71 0x6dc6c04dc7855a 0xbd633b82f49b03 0x33f22b0c14b0ac1)) (q (w 0x17cc36a4cfd87e6 0x2db60158b6c8dab 0x3042698c5e31a61 0x4ac6414c118be6) (w 0x308e2f98c229907 0x311a5e8c2ff17a1 0x17cc2464c478be6 0x1a562f68694891b)))) (q (q (q (w 0x35ca544c5e31511 0x12fc6d74dc98be6 0x165625c85949b5f 0x521d0c38d0741) (w 0x17cc4c64015860e 0x49e6c58126931b 0x151a38fcbbb0e3d 0xfb462345478cde)) (q (w 0x362e1168dae988f 0x36a200ac0af0029 0x317c4094daf93ee 0x2cc44c54c5f90a2) (w 0xa9c12c825b13ee 0xac01484a49317 0x2d40c3825c8057 0x372e602825c9663))) (q (q (w 0x37364048ceb1005 0x9726e7cceb1011 0x1f8c5124dd19b06 0x1f9c5124dd39096) (w 0x214a6eac0b903ce 0x32926ebc7f3144a 0x47c0674ca58852 0x361628f8d849bb3)) (q (w 0x1e126edc0b71609 0x1245c640b7816e 0x32607580c88093 0x2e362b484c30941) (w 0x23c26eec1a904d9 0x345451d4ddf8642 0x2afa6f0c4f91477 0xf6a55fc5e30a6a))))) (q (q (q (q (w 0xfbc4744de3881e 0x30c1ef4de587ea 0x1d6c0d5882e9bcf 0x34ec45c4de9970a) (w 0x37b605f87849bd7 0x37be05e8cd704b9 0xcea152c2a51559 0x261260dc45b1836)) (q (w 0x2fc3c04df18e42 0x37d60c58b469be7 0x21026fbc0c71761 0x37226fcc4c3098a) (w 0x11f42504dc9886a 0x37f613b887e9bf7 0x22ec6f283eb1171 0x2fc3c14de59bca))) (q (q (w 0x38062a484909bff 0x13f4304817f1351 0x14e429487149c07 0x381e05f89e69c0b) (w 0x3392704c2771039 0x146c1474ce59932 0x2e065c08850851f 0x3a421c85d5192d)) (q (w 0x183c35745d58c36 0x180e27d86029c17 0x2e14040821d0b5d 0x38360198d968b5f) (w 0x27c02b801913b5 0xd0e18983490686 0xd263c2817310d5 0x383e20084fb0685)))) (q (q (q (w 0x18ca708c8b70c61 0xfac4c04e13854e 0x385600387769303 0x17fa1a4c1830691) (w 0x385e2f084d307da 0x386612881d914a9 0x386e049860f11c1 0x21c4436807f1071)) (q (w 0x23c452b88469c3b 0x229c3ec89ac9c3f 0x6345b14e219192 0x86c2c2416582ca) (w 0x14641af418d8a3a 0x147667082588437 0x6c22c2c4d910ed 0x17dc6fb45af8b5e))) (q (q (w 0x155c29e890496c7 0xef454b45579766 0x21164228496952f 0x1d0a5d9c0bb13bd) (w 0x276c6544df78176 0x2d8e1908b629c47 0x23c24aec64912b9 0x9a45b44e2587d6)) (q (w 0x2da60b881ca84d3 0x3802257c1a7095d 0x14ac5a84e0190f6 0xf261e48b849c4f) (w 0x14140bd8313159d 0x150e2a1849282f7 0x1e02567c5490b8d 0xea40934e2994e2)))))))))) (q (q (q (q (q (q (w 0x131c25241278736 0x256a1cdc5e90642 0x56c137495b933a 0x2c7e58f8b289c57) (w 0x38b60bf84f903a5 0x1222590c0b91641 0x32d45124e2f8e9e 0x38ce30a8b749c63)) (q (w 0x18941a386151919 0x38d61f88846991b 0xbc6ba4e378ff2 0x2a2629a8a889aeb) (w 0x158271cc66b10d9 0x356a00ec01d01a2 0x135c5f34e3b883e 0x190c1018c4e9c7b))) (q (q (w 0xfdc64d42038c7a 0x75c11281f0989f 0x1b4c115894f044b 0x185431487a50d62) (w 0x38fe14a85e30a6a 0x18fa720c135083e 0x390e15f82830412 0xd7a2d7c5af1709)) (q (w 0x1334698430f861e 0x37ee2b28dfa9c8b 0x1902723c78b0bfd 0x44e16082850226) (w 0x392629d854906bd 0xf82725cc9919d9 0xef42e24e4d886a 0x394637b871c9c9f)))) (q (q (q (w 0x394e299829b068d 0x18541278c090c51 0x35ee6bd89809813 0x359272ac73918d1) (w 0x2fc5cf4e578e9e 0xf84392811a973f 0x2f1208dc43701d2 0x173461a4bc58c36)) (q (w 0x30d62b48bf70b3a 0x63e2b5818f094d 0x1222139cadf04e5 0xdae29b81f506d6) (w 0x10c0ee86cd0df5 0x1d544ae82f483bb 0xabc4f542f58cca 0x1b544ab8cfe8d9b))) (q (q (w 0x27c46b988c08df7 0x10d469d87b10e1a 0x101462d8d0b0bda 0x19cc66a854f19a2) (w 0x79e0f3895f19a6 0x4c44abc0b901c1 0x2c24616883112e6 0xf9c3d8870d0e82)) (q (w 0x33445b384351a76 0x230462d8919080a 0x28544af89170a9e 0x23ec2a78bda92bb) (w 0xaa41a4825693d7 0x3614482434990d6 0x27e44b18d65068e 0x20c469d841f0f56))))) (q (q (q (q (w 0xa4c15682ab122e 0x27ac4868c5b1232 0x213c55780b90692 0x257463888ef12ba) (w 0x257629a8d028693 0x30ac69d49eb9c7a 0x285632982f693e3 0xd2256fccab1959)) (q (w 0x2d520f3c1e71276 0xa1452a80e901d6 0x2dcc32343498c36 0xbc40a583948c8f) (w 0x25746b24b0985f2 0x107c729495d8bc6 0x186c0ed81e296ab 0x177c629848683c7))) (q (q (w 0x2f6e49c834696e7 0x2a364fc89631519 0x178c29584cf0909 0x27e40b58a889857) (w 0xd419e4a8992c6 0x32ae1f488ec98e3 0x188a656c65f0c9d 0x1d824a4c2851292)) (q (w 0x21a4669c18302e6 0x342e07684109a07 0x2b424486df0862 0x1e643cf8e3f0e9a) (w 0x27ac314847b08f2 0x23b42f1853502d6 0x2a1445f8903096e 0x1f944868c5d150e)))) (q (q (q (w 0x107c30a88d5115a 0x342c4d64a85826a 0x159c16d8ba51432 0x244c1d5839f0ada) (w 0x2ae42d0859d1206 0x286c20084b709f6 0x1e9c3a686b9117e 0x1e643cf87a116a2)) (q (w 0x2a141168b550a66 0x185446a88ad0fca 0x12c3b04a85883e 0x97407385091c56) (w 0x265417382ed0ce6 0x10144d2895f0172 0x20bc4348a85101e 0xa7415582a91136))) (q (q (w 0x244414987e7109a 0x389c55d890c950b 0x364c4078e031206 0x24445428a39117e) (w 0xab4155882f0526 0x342e16085d4950b 0x2a146b9cc8711f1 0x361646d8760950b)) (q (w 0x96412d80210172 0x360c4814a85950a 0x5bc0be87609b07 0x38fe0b58e409b27) (w 0x360a681c2971a05 0x29dc3b04e418a6a 0x243427c8d9c9cb3 0x14d4299851f1206)))))) (w 0x276414988690c46 0x2a1448785df13ee 0x1cb7 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14499438098204019703812),(10,2353017036080757964170407656497157),(14,55012360503615404773580933),(17,108312969625734),(18,9740205152083120300036),(19,1764762774112797123438590556241924),(21,13208400238713586335751),(28,129661463554701342867070988),(30,812120101421584147896101838865),(32,9740205143287027277828),(33,1459208065542299652),(35,761199607497760901),(36,972870438983245957),(43,756688309946753156),(44,900803498022609028),(45,900812294115631236),(46,900812294652502148),(50,1582216129874555527191914881269764),(51,1153024869438513289),(58,14942214005766452543494),(62,103366643687583),(63,140204444033176),(65,106389641527147773028442129),(66,252563344060155608334577418256),(67,95668115996806),(70,99135754527523827993837585),(72,8032705742153564118512365650313222),(73,1720444884832141391),(81,1044950023857815697),(84,15975105562108967944211),(88,11007139993),(91,1080952981279645808),(100,688312495490894232518423412759),(101,10256777044239291965458),(103,10604445847),(104,12215107735),(107,846786653651262990049712742409),(109,1777828),(110,109961968525449),(113,14496899225),(114,7969813182946242404488),(119,9408924947917143515270),(120,103366643761308),(121,12483518615),(131,121506639339669),(133,16711630906),(134,140204444623049),(136,14093884496544901898271),(137,7748657933327505630536693407170591),(138,103367511432038939214995487),(139,14093884494341919203351),(141,160629395861199314706343932094713879044118),(142,631422266376500904736559669382),(146,139100771770520),(147,4259615215970149929739173861203024712002945030),(171,10847144907794861588519),(172,124825206662251983023669283),(175,126455314186407),(178,15237474508084322050083),(179,107598678076773038303813667),(189,1085493417767968937),(198,131957436235947),(199,886400735609443500037578809385),(201,257522661737771761182796259363),(202,108203030288100962167349295),(203,10846928735012546469922),(204,10847144907794660253730),(205,10847144912193109418018),(209,8560190070743765426328),(215,819750800968704165),(216,1035923583082487970),(217,1035927981531660455),(218,1035927981531652258),(223,103365435662469),(225,14093884498194169970782),(227,17114800353),(238,2150123606636259107719760406921220),(241,1052287420956796606389116428333),(242,812122821726079750340384202820),(243,136899466231870),(252,16980074660),(253,157),(257,4259615215970089092412976636790541391918923782),(266,1076457628526428294),(267,8486358061202238005416),(269,16040960204),(274,742796666782232786991896141860),(277,742796666782169733297973993489),(281,193133457167108237248782532614),(283,97318390186118),(284,1153060608600219836),(288,1153061703950532742),(305,631422266524052338778813243526),(308,7261394823090135787698842665148439),(313,103369909833044187369103430),(314,6752305561031614341254),(327,1067482316921069722),(328,1067482317055287450),(338,1532061),(344,756693258285949060),(345,16979959977),(346,2072733),(349,119686534117683002794442758),(357,8633923006041897083034),(365,13134617770966043172905),(366,140200014897321),(367,140200014766233),(375,855787295105851545),(378,631422266524052355272494284934),(389,1459221259950268420),(390,14462814860124271362078),(391,15705120965),(392,132506520756425),(395,881448370989410184924271812644),(398,1026932878649893001),(401,179226167279687),(402,179227241021511),(403,3763523139640452431888),(404,1638599),(405,1884359),(417,70126147119322284827148440),(419,1711436585126035516),(420,234974296769479821985978733210093401540263387787739140),(421,4868352778273897605365469352689800),(427,277332120402588647808542720046),(428,9187509982984530083992),(429,1135039063399366828),(430,14020088508100255383581),(431,1917132),(436,13134550210374026240036),(437,7221280614359363798183568682098724),(439,128452353245149422426816524),(442,9445818464106941358256),(444,9445881516150320857160),(445,125907840041101),(450,10604470301),(455,2535603292889062664216875939471420),(456,100616454996026),(457,120960775782469),(458,105015910989958),(461,108203325431499792375685158),(464,18445188629502782599727253331441336326),(467,106389051217824415410790417),(470,12396644407632368042000),(471,12396716465226405969936),(472,12396716473473078755344),(480,1008921229187940496),(481,140203907670199),(484,119309293871256),(489,1148550412104351927),(517,314473646385435442613838135344),(520,15237560095721850101786),(543,12913153249393756520478),(544,13503584176538450182190),(546,15034212510),(547,17047478430),(551,7727912532637671866965966688362585),(564,2292152473993411412333976445231129),(576,14647192232167689969698),(580,13134568226422339960868),(581,12616826920),(582,14130669884555758592073),(583,9445872504553489268901),(598,130857387237542),(599,9408924972108949676201),(601,9187550532425552830630),(651,1022575348745992497062811754541),(654,139650594578558),(657,14020088509751939129404),(664,123706736386182),(673,1058473471150235812),(674,68009493768694921906258054),(675,16980517093),(677,1286297),(678,16980517101),(679,141303955193952),(680,1117025214644813868),(682,1044961021390069924),(683,139104126632036),(684,38387305919409498479984711),(688,761192459732680849),(697,13503521126143666995246),(698,13134626772667739963428),(706,7379517351144039718966),(707,9372026982013452738758),(708,1144045712696983726),(711,63477776521382655778766344296101273688),(712,2576175539736601658794677415632945),(714,314471832996706020120185929764),(716,13134644792563942072356),(727,1035928530884771992),(730,140754468831419),(732,11611218068),(746,7748657933326583041130878101348381),(750,12655015938598263078962),(769,140754200338633),(774,21103948896836493255013447606647382054),(776,14020088509751536091181),(780,1139539363417735222),(787,37783433377474536360345636),(789,13245293718063838445590),(801,1720444884026638398),(802,14020097521899197530172),(803,2576168112700718162342902378315838),(809,132503030710406),(811,15369281576),(820,9445818464106941120593),(829,22972247214591635689095172),(830,14352044320389790793794),(831,16980074644),(832,14647012050793696116740),(833,2150175607069896720337866078683142),(834,15089787958356128956422),(835,14056963984600561680472),(836,14610172612439680614406),(837,3547417),(838,15237542081323072151574),(840,1193495687527440388),(841,3252489),(842,124826276857169123924820030),(843,14351918195407746891782),(844,14462598659850004201478),(845,15827531609519291531283),(846,14794640053176776130566),(847,12282282143),(848,32702415028987189600061777988242621852080230498310),(849,15385134048311526514714),(850,7010586999660439797894),(851,15532708014096953131058),(852,3350807),(854,115153431089379335219609608),(855,14020088513050473963580),(856,3547421),(857,3481929),(859,3481959),(860,3481969),(861,3186983),(863,3252519),(865,3350823),(867,3449129),(869,3547433),(870,139104932995245),(871,3416365),(872,2535603292888877971567018068181004),(873,3547437),(874,13208332683068834390054),(876,3383607),(878,3449143),(879,2150185509078721673959301611405318),(880,3547447),(881,3252537),(882,3383611),(883,3416379),(885,3547451),(887,114852565098911132782395437),(888,3187015),(890,107598678072269438676475945),(891,3252549),(892,3318085),(893,287234733911822009344501006372),(894,14499618272979467206722),(896,3252551),(897,3318087),(898,109961364316249),(900,3449161),(901,3514697),(902,3514711),(903,633902378027486218912896761990),(904,77380661380303429066801329),(905,14610298737421724516418),(906,15053020595190753755202),(907,10872717379),(911,263409273004556988532299159350387844598478189591920646),(912,3383639),(914,3449175),(916,10872717391),(918,139648178249752),(919,109962035494984),(920,846786653983331405525145952278),(922,92369849450536),(923,15052975561944064507934),(928,3514721),(929,139648849444990),(931,125355198283876),(933,113945538629749841471488036),(934,3449189),(935,3121509),(938,140200551514246),(940,3449191),(941,89070911914012),(944,126454709911654),(945,10872717398),(946,14462814868371346866222),(948,118757994471560),(954,100066430844982),(955,89070643478552),(958,15237560108917600305202),(959,15385134061507276718130),(960,138549337817212),(961,123156175028320),(962,131952268050544),(965,3088753),(966,13872514559910437724247),(970,6715335505642343530632),(971,72845197015620544632070284),(973,105015240040582),(974,900803496478777433),(979,3383679),(980,1008916277895307353),(989,105015642554502),(993,309521886412797393247043813426),(997,77077913394049357761085574),(998,7379517368187006689334),(1001,1343645),(1002,9445818436615861960838),(1003,1040432129505362054),(1005,123155503849561),(1007,2535603288355000472789116525183008),(1018,95668317429894),(1027,15705317597),(1043,9445881487010175361158),(1058,125907236135076),(1072,97318121750662),(1085,15705350341),(1097,131949382205543),(1103,12483231802),(1115,16980459741),(1125,126455380893740),(1127,123153289109600),(1129,126454307151900),(1131,100616455241791),(1133,100616388239512),(1135,141303955308640),(1137,140754602655927),(1139,9372067513853228417064),(1168,1080990362527146085),(1169,1080990369707925609),(1170,83571004678233),(1171,123158725075033),(1172,900786452437868630),(1173,106389051204313617468227613),(1174,106389641527145573267013661),(1175,12618009843414642122777),(1176,11342749830),(1177,94019318235268),(1178,12617810077),(1179,1139547610493296793),(1180,3121529),(1181,16712081561),(1182,14020088509751603200059),(1183,104465886863513),(1184,15369281670),(1185,17181941996),(1186,2150158270771006118228631549427716),(1187,309521886228262383120697229360),(1188,2535603292888877980580815332327450),(1189,17114259622),(1190,3481957),(1191,25942680003081725013854013281011702741382419578886),(1192,140754200436905),(1193,9445818463007228108945),(1194,3383655),(1195,118757994471574),(1196,591770401612141241859758727209),(1197,77380661416336071624810658),(1198,309521885859327508242703425577),(1199,17181909145),(1200,9445854494551079190568),(1201,3416445),(1202,1080973869852729385),(1203,9445818437714434056345),(1204,16644882551),(1205,132506655170733),(1206,1343641),(1207,990910678767403141),(1208,7379458817544633778200),(1209,106390084249006641569333277),(1210,15369314457),(1211,138546787590263),(1212,140754468438125),(1213,1139547061073256568),(1214,292183169190877665041144479814),(1215,38386973832960382815485977),(1216,106390158035981836828803097),(1217,127005875265688),(1218,103367511472574634463518793),(1219,113945612425733335698653222),(1220,3449209),(1221,1139515171880231081),(1222,2474741204868184493689532695633970),(1223,136902620389448),(1224,3137905),(1225,14966554779),(1226,15369183366),(1227,2072724),(1228,2072729),(1229,314473646385435442063478226985),(1230,140754200355045),(1231,309517654397539374763851620377),(1232,3121521),(1233,2535603292888472296343975930331168),(1234,16712007833),(1235,1153058409979617496),(1236,127558718529700),(1237,136904701305001),(1238,2150158270771006118235229424582662),(1239,500914421643819640010762882085025894088710),(1240,17181909141),(1241,115457101795695840444506167),(1242,1044931881915932808),(1243,2576168112700238546999185020272672),(1244,2576168112700718175857000131002448),(1245,1153058409174204585),(1246,9445818464106941382825),(1247,110511187476616),(1248,1085495064887869576),(1249,756693258352721960),(1250,9445818464107210014889),(1251,120960776175769),(1252,17181941980),(1253,102265454100538),(1254,109962505527368),(1255,1085491220020011161),(1256,129757943210185),(1257,594281344819634413499311063176),(1258,1139547611097276585),(1259,1026913634846801964),(1260,1417380),(1261,127558718398628),(1262,125907571646628),(1263,94568872706092),(1264,136904567234713),(1265,97318121373740),(1266,95119098560648),(1267,136350314561656),(1268,9445818460807668302000),(1269,20771662175343574125043409793786945577),(1270,136904701452441),(1271,136903694819497),(1272,314474552637028746872188534829),(1273,2072740),(1274,1135009364772757533),(1275,12617851043),(1276,3416421),(1277,9150666049826107293801),(1278,1116958684258836505),(1279,50779570405772536815624232),(1280,100617059377302),(1281,812122821726039217393512292360),(1282,9445872512800162021496),(1283,106389641527147772021833753),(1284,11208532100),(1285,92919806754840),(1286,1417385),(1287,140754603065527),(1288,140204713033911),(1289,16980582616),(1290,9445818437713830068358),(1291,13134626775416653520932),(1292,2576128492272046993798200480104454),(1293,16712007881),(1294,106389051208817216625811481),(1295,17114259606),(1296,14020088509750529458235),(1297,14020097521898190503981),(1298,11342610566),(1299,11342651526),(1300,1026930674324283433),(1301,1153061708514517151),(1302,92367097880616),(1303,103365704179860),(1304,9445872512800631783544),(1305,14093884496543493054526),(1306,1148550411634270377),(1307,12550856854),(1308,16711753897),(1309,132506722279588),(1310,3137917),(1311,314474553190480612527532630071),(1312,1031445275444060308),(1313,15369314452),(1314,1148557009912299708),(1315,77077913344507014825640081),(1316,12282150975),(1317,140204713017532),(1318,139102986403949),(1319,111225861386506744800010320),(1320,756671264362012712),(1321,77380661380308926557708457),(1322,94905362591999278646181930),(1323,140204444623017),(1324,111225344855152483302244369),(1325,1044945627757355141),(1326,140754603008175),(1327,1080989268317249641),(1328,702628068296196121),(1329,1085478022457639057),(1330,1085496718383685828),(1331,3121463),(1332,1144050660230021239),(1333,1085496718383702182),(1334,139654620708983),(1335,1085496718383702214),(1336,127558718136453),(1337,127008962584740),(1338,17114833132),(1339,1343621),(1340,139104932995308),(1341,309521886523486867637536489532),(1342,972865490711117847),(1343,1532068),(1344,1153025969554137233),(1345,12550856870),(1346,136904634196070),(1347,16712081637),(1348,126035128849273409461657641),(1349,12483207226),(1350,8458074324795401645828788655194148),(1351,1044961021121560709),(1352,3514649),(1353,128655344099495),(1354,104465886945443),(1355,77380144848939819975647377),(1356,2535603292889062664220725840674864),(1357,881448370989392170525762363428),(1358,1148550411634647238),(1359,139104932995241),(1360,1085497268072390820),(1361,15369470121),(1362,16980582632),(1363,2454463750953957205017653802631204),(1364,127006345191593),(1365,140754200355017),(1366,1540253),(1367,1540249),(1368,982944339723124794798035222532),(1369,100616656674968),(1370,2535588436701712380475322606780464),(1371,2535603292889062655211325952065584),(1372,17114800344),(1373,16712081577),(1374,125905088127045),(1375,314474552747727231760134938660),(1376,309517654655852345188011106340),(1377,11007139988),(1378,104465886994601),(1379,812120101421584147896101642248),(1380,139646433435767),(1381,1143983582705623129),(1382,1144014369366286361),(1383,77380144830940816776732848),(1384,102815948243077),(1385,114852638899398225428971549),(1386,14020088509750864994333),(1387,2292174757820739162940200003551238),(1388,2393581853172072248880866102132744),(1389,2393581853172072248880866102132804),(1390,1459221259950268425),(1391,65289373713512167852130448),(1392,8560194570494699421849),(1393,13872496541113680330839),(1394,8412724196295184293984),(1395,14093884498194169839678),(1396,103367511445551387431854150),(1397,8560194570494699421841),(1398,931038508405172700696701239332),(1399,131403183644834),(1400,141304223744079),(1401,111225344855152483302449200),(1402,1080989263283986477),(1403,138549807849596),(1404,7627067460855285444573468950200356),(1405,7140254967139149959708272107266117),(1406,905319193217540233),(1407,62870636635070971071570060),(1408,900812293511520361),(1409,1035937876733272169),(1410,7969714099905478402181),(1411,824251651480608791),(1412,9445579745285385691270),(1413,140204713123993),(1414,14094388937636923261046),(1415,1035937873579090025),(1416,77380661380310575825158317),(1417,77380661380308376802107568),(1418,1384581),(1419,1044962120432017571),(1420,12214804599),(1421,14020097521899197399100),(1422,7261417110544757609586150143877161),(1423,2535603294400330632711503864332348),(1424,123705796796552),(1425,8855234388183685071007),(1426,2576128491667288936085706539925510),(1427,855787295844057244),(1428,13872496542763753201752),(1429,9445818464106203160752),(1430,1008911332173398112),(1431,2535603294400404433201347169058904),(1432,15369183365),(1433,1121523316177813670),(1434,918828892453773453),(1435,36724304899068945175001638352756875409),(1436,3137913),(1437,1117025214645706872),(1438,118757188673605),(1439,1080989263015518249),(1440,2231322579063310946032723608133657),(1441,1035937877941100602),(1442,108203214782563847118823462),(1443,13208440776058035019814),(1444,1148550408412987552),(1445,1153058409979633880),(1446,1144046262788399278),(1447,111225344855152482161369129),(1448,309519165960682791220285775897),(1449,16980582620),(1450,14020088508101597437981),(1451,12987512183940916641824),(1452,99136086609449551411879961),(1453,140754200436967),(1454,2576145827663652890332513010057222),(1455,12617883811),(1456,277332120402588623616199491590),(1457,124825391300854247319855129),(1458,38387896273766103391068230),(1459,139654083829872),(1460,8560320671284265795747),(1461,34155991723240808589426696),(1462,3763460089245669244944),(1463,14093884496544566927422),(1464,33615953909756450349072306871418365109981552033798),(1465,7220847340483807024486292795359268),(1466,309521885896220999688657412137),(1467,95668317397126),(1468,14093884491596093177915),(1469,1212477),(1470,1121526065091354788),(1471,14093884482798926413883),(1472,136352059293736),(1473,128656552149046),(1474,12282282136),(1475,12282167335),(1476,1080995318115123374),(1477,881448370804924729788666847273),(1478,886403455877045606088843010118),(1479,1139539913710731452),(1480,2576168112700828914875934930616368),(1481,314470926117855854010082746416),(1482,8523220018103743357062),(1483,1062976521022054601),(1484,107598678099292685909925924),(1485,14093884496544566927454),(1486,136350784594040),(1487,12617883781),(1488,128656552034344),(1489,14093884494345543311407),(1490,14093884494344469569567),(1491,1585320401054588960),(1492,1657386792259280944),(1493,1085494517078352041),(1494,103369909616858211115786303),(1495,108207679151342560238952546),(1496,15237542078024470020118),(1497,774708206886887468),(1498,6715371517390891737128),(1499,564532698138107373520033136656),(1500,1657386792527921231),(1501,1585320401323098191),(1502,15369281580),(1503,12683935772),(1504,115457101795695841719967806),(1505,594245072691046850945888796688),(1506,14093884494345341984823),(1507,402943173672859391269022351191967659212808),(1508,1876141),(1509,1071984270166646947),(1510,8892402627246401446051),(1511,386269332112014665571836854288),(1512,250093812170447533423001124868),(1513,1153061708514549982),(1514,108203214814089044510162982),(1515,900812295525097609),(1516,2576175539736601708340871392886832),(1517,1697925786243924028),(1518,17114800360),(1519,900808995915759644),(1520,2535603292889062637183731960750121),(1521,8560329690579020873890),(1522,1286292),(1523,107599010100150317097525289),(1524,140753663008928),(1525,2535603292889062664220725840838716),(1526,14093884496544365551703),(1527,10872856710),(1528,1148550411768488113),(1529,14966767767),(1530,14056927951404959334448),(1531,2576175539736601717350269737992240),(1532,2576168112700828914875934930878544),(1533,103916331548700),(1534,102815948374169),(1535,13245293721362440577094),(1536,2576145825246207174060566898851862),(1537,12550774953),(1538,136354811125880),(1539,127558718357673),(1540,2535593389368563859685794977898551),(1541,1135009372893569078),(1542,812120101089506725772176728089),(1543,125906699231380),(1544,15237474524030059487254),(1545,16711950489),(1546,2474746160557239868493734651248662),(1547,102265454239802),(1548,140204713124056),(1549,2109610787560398836092710112460808),(1550,102265924132922),(1551,2576168111189487141387865214869552),(1552,111225344864159682825420845),(1553,255046177048825342514161827862),(1554,1153024870042566801),(1555,16980418729),(1556,127558718398627),(1557,107599010140682713744089156),(1558,118757793144982),(1559,111225344864155832655675433),(1560,684603773108674584),(1561,140754200109225),(1562,21104030026474001351869939550796611632),(1563,1148554810352263366),(1564,16980582601),(1565,140754200354985),(1566,886400735498763035597200875593),(1567,15237542081323072151622),(1568,140204444491929),(1569,140754200436937),(1570,14093884494345342271579),(1571,14130750952647586144329),(1572,1071984270166532259),(1573,812120101569158104334538973254),(1574,881448370804924729788667109449),(1575,113643491687321268010688537),(1576,2941257),(1577,37783396461468940426248280),(1578,70125076996477583451422869),(1579,8892402627797768020144),(1580,106389641527148872540430368),(1581,17114800281),(1582,16712081609),(1583,1116996069734285336),(1584,17114734767),(1585,140204444623080),(1586,108205022599515166275854406),(1587,900812295524974729),(1588,106390084249006641569308697),(1589,111225861386506744732852297),(1590,309521885859327511541238308905),(1591,1085495064887869604),(1592,99136972084698533870510148),(1593,140754200436965),(1594,14020088509751603519580),(1595,140754200338601),(1596,104465886879903),(1597,14056991003448674074683),(1598,9445872508948784267318),(1599,136904701681880),(1600,10883930309550351187974),(1601,60453338393663073563123860),(1602,106390158035981287140491293),(1603,2040033),(1604,138548398202997),(1605,38388006967746293205008420),(1606,940903345491570526069415706684),(1607,940890651106309728215499546664),(1608,106389641527148872808988745),(1609,127005875314838),(1610,106390158035981287140098077),(1611,777463219196379063835288641562),(1612,15369470115),(1613,13872496543862459400233),(1614,9371783744745506840637),(1615,9335137999664684073129),(1616,38387453524891685003911241),(1617,136904701575337),(1618,1153060609002807484),(1619,2535603292888472296341775027798045),(1620,70125076996477583451422852),(1621,1035894441594593369),(1622,140204444467390),(1623,1085496718316322982),(1624,990902432094724249),(1625,1044945625811288209),(1626,1499271),(1627,11437553315291882373142),(1628,14056991003448674394150),(1629,13134824943146777763941),(1630,977366891315003420),(1631,1144045712898310318),(1632,132506520461478),(1633,38388006967746293205270566),(1634,16980517084),(1635,141303955308656),(1636,140204713124072),(1637,1153024871250714800),(1638,1157562004304593008),(1639,14093884491596093153335),(1640,141303955193942),(1641,126455448379494),(1642,141303955292272),(1643,131952738082928),(1644,103365435621509),(1645,314474553079809160784839671856),(1646,14093884482798926389303),(1647,103365435695237),(1648,139649319477374),(1649,15369576617),(1650,8855468583059882942576),(1651,1607853793696514108),(1652,12617851013),(1653,4685981958111478079561),(1654,89070643617816),(1655,2393604140929220610521119094079558),(1656,17181909193),(1657,16711983305),(1658,1040457421292904614),(1659,111225344864159682825412653),(1660,74958086829595815662329929),(1661,1040457421293019305),(1662,136345952133193),(1663,107598678076772488548261924),(1664,7969813187894178947217),(1665,8486245436571232215099),(1666,125909115117664),(1667,1153060608599883949),(1668,139104932823228),(1669,945881095376780154737839562781),(1670,11342610565),(1671,11342651525),(1672,136355146989688),(1673,15237474524030059462678),(1674,1085496718383685796),(1675,1085496718182088868),(1676,819747499278778393),(1677,14093884496544902397999),(1678,1148550411903025342),(1679,309521885785355860172880551948),(1680,77380661380310577234706608),(1681,13909417057455933194285),(1682,100066900877366),(1683,15495773989154304360496),(1684,140200350539946),(1685,125906296545334),(1686,140754468577468),(1687,1148557009912176828),(1688,107599010140684363212816420),(1689,1080989268317118505),(1690,13909376508015984435270),(1691,11611168925),(1692,1026913081601368137),(1693,14093884498192760496190),(1694,1116976278525108265),(1695,1116992773347541033),(1696,89464606297067124970258440),(1697,16712007879),(1698,1121484278414344328),(1699,299617157098853709231057199174),(1700,299617157098849205631429828681),(1701,11007107205),(1702,138553766912117),(1703,13023946316472826789976),(1704,11342749782),(1705,132506520723620),(1706,115154648961847801219424344),(1707,123156645060704),(1708,14094172729670302965847),(1709,2535603294400404433199147340464188),(1710,12987449133546133454880),(1711,132506990715081),(1712,2576168112700238537989786675167264),(1713,8892362086603887812806),(1714,13134644787066249257001),(1715,132506722279625),(1716,16175112393),(1717,1031447471044444256),(1718,72542928649196196112113708),(1719,72544035579957352780800028),(1720,57430913249740346692411543),(1721,136904633532512),(1722,118757524668551),(1723,8449581673792694198408),(1724,8449581673792694198425),(1725,21103887997607551152179954134307512342),(1726,3088713),(1727,9335137999113048883240),(1728,1117019164847710249),(1729,126454910992484),(1730,8486326523358113464422),(1731,106390158108042179981795401),(1732,1121523314097201315),(1733,38387674926352966432956457),(1734,103365435621462),(1735,72542928694232192385818678),(1736,1253437),(1737,126455179944038),(1738,1630311),(1739,127008962584710),(1740,886400735498763035597200678959),(1741,14130768977492932657244),(1742,129757943210147),(1743,37220960010469614256845492231036076038),(1744,11073323048),(1745,11342749740),(1746,402938189067800919618494819228475361198084),(1747,107598678076772488548032553),(1748,743183009427292188),(1749,314474553374925539114781876260),(1750,136350515789864),(1751,6936736970771995623452),(1752,2576175539736601690325920241811501),(1753,38388006967746293205008432),(1754,139100771598470),(1755,131956764614768),(1756,729668911809863708),(1757,314473646680619381538012463166),(1758,136351053029496),(1759,8560113505701406736547),(1760,13134604257418583777347),(1761,12215050385),(1762,1134996176808091772),(1763,16979927203),(1764,12618144960201368461385),(1765,136354810986616),(1766,60451899362949148435030040),(1767,45943867127314020116799512),(1768,126459206336614),(1769,125354258497576),(1770,136900540309606),(1771,138548398227496),(1772,10805772439),(1773,972865490711093381),(1774,855784546259722390),(1775,1116958685198360647),(1776,132506520461476),(1777,103367511427536988922372166),(1778,123158724812825),(1779,103367511405016790553796627),(1780,6752210976091308605468),(1781,115459795042852448668024894),(1782,131952268189808),(1783,131952738017392),(1784,124825944770734302314553417),(1785,138549337956476),(1786,13208620927740382339173),(1787,1144003376331268222),(1788,900812292034994279),(1789,108203214796076295335501894),(1790,1008906378531905561),(1791,123156175167584),(1792,1085496168627871949),(1793,16711983273),(1794,123315045777652445849600045),(1795,136350314700920),(1796,819740896840089625),(1797,14020097521898996146236),(1798,127008962584775),(1799,9187509983536232071320),(1800,140754468815036),(1801,139104060407995),(1802,89070643503128),(1803,13872496543862459392073),(1804,94905362591999278646140963),(1805,1720513604644421711),(1806,6346364577776732045352),(1807,1148550404184391720),(1808,32039855021072293331976208),(1809,70126146907633858605416580),(1810,1116958684795838489),(1811,309519165702428374188352053273),(1812,9298203974168588075132),(1813,104465886912675),(1814,1085493416090214536),(1815,14056905430107817541668),(1816,12282306708),(1817,309516445619338737725443776553),(1818,756671263824740377),(1819,756688308402855976),(1820,1157564203998838828),(1821,20771662187728113116767417761861697565),(1822,107599010086637867270250537),(1823,11419107861322724522003086430493069305592831705094),(1824,8486245436571702313005),(1825,7748657933327505630536693407170607),(1826,107599010176718108034105380),(1827,13614242126831532441688),(1828,16175177957),(1829,1031427678962622488),(1830,846789374619841371450957676566),(1831,77380144857964063338397841),(1832,2761029),(1833,14020088508101261893661),(1834,124523971543226079189901337),(1835,14056981990751726837801),(1836,126454844375142),(1837,7707885157120298021572565133115494)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2446910,get4 s2446910 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2446910 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e4426827d101d 0x243c72c825d1cb6 0x21a272cc615150a 0x340c3118cd31c82) (w 0x1854542890f0bbe 0x326c6c14cd39cb2 0x1e7c4c48d93109a 0x2a144b4890f19a6)) (q (w 0x9f44b6880e9a07 0x388a6c1ca85121e 0x2fc05c8761033e 0x1d826c9c9031486) (w 0x31bc0e9819f009a 0x385c49088bf048e 0x340c6c1884d1b26 0x1e7c4c485ff096e))) (q (q (w 0x177c4b488ed19a6 0x1d82490ca85121e 0x2c8416880191c56 0x2e40a7854504ba) (w 0xfb447c880f117e 0x1f9c49083e907e2 0x15164768a85121e 0x24862a289991221)) (q (w 0xbe417982d310c1 0x844908d84950b 0x2444156825904b6 0xa7410b45458a8a) (w 0x24862a2889b0592 0x248453f817d1265 0xa7416487e70516 0x95a2a2c5451136)))) (q (q (q (w 0x33a43b04921817e 0x9dc407476193ee 0x1d84426825b0172 0xbc23b0c5451106) (w 0x10342844933847a 0xb2a669c6070c0a 0x7e41668107051e 0x2aec42641078cfe)) (q (w 0x7e62a2888304ee 0xd7c68e82e31a41 0x19dc211845f08ce 0xb9472482f4851f) (w 0x110c50a42cb8fce 0x11c2166c67708c6 0x15fc29882f70b5a 0xa3c16582cd0ca2))) (q (q (w 0x98a147c6770fce 0x11b432882e90b4e 0x1f2a131c67708de 0x98c22186531c92) (w 0x201a131c7e70596 0x95413183d51a2e 0x98e3b0828f1ba2 0xefc3aa871105ed)) (q (w 0x243a147c67708e6 0x220c0fc82cb84f6 0x357452941f98a8a 0x2a0417b80870262) (w 0x91c08e866312ce 0x117409b8684823b 0x10cc2b983a10eda 0x2b9c721863f03b6))))) (q (q (q (q (w 0x244c15e85d514aa 0x9e425b884d023a 0x22b43f387e51ab6 0x162c30a824f11aa) (w 0x1e9c37285eb083e 0x2b543d187410f32 0x15144418cab0bbe 0x21a414e889b0526)) (q (w 0x20bc0fc880f0552 0x1d8415689110556 0x47449d890e823b 0x79a08ec1f9101e) (w 0x243c6208913057a 0xa7444d85451106 0x7e4407858b0ec2 0x315a09bc11d11f2))) (q (q (w 0x385c2b188bf0a0a 0x1e9c4c482470c7e 0x9e43cc879f109a 0xaf42f586151446) (w 0xbd613c884c859b 0xe741b743a189f2 0x1a0434287a1060a 0x14e43b3876d1636)) (q (w 0xd5c2b9842100c6 0x325c72181db01d6 0x185431f8a551c32 0x2c0c28f89c4860b) (w 0x26243cc85ff0c46 0x158c18286e90dca 0x2b9c31f843b087a 0x185446a88ad0fca)))) (q (q (q (w 0x22fc1f685df0b16 0x17fc5138b02860b 0xfb418287ad1312 0x203c12787e7117e) (w 0x177c2f5867703f2 0xb3448183a1057a 0x21a409b811d11f2 0x20bc15689110552)) (q (w 0xa4c14e889b0556 0xc162a288830ec2 0xc141dc84091ac5 0x151444182cd1206) (w 0x244414e889b0526 0x1d841548869055a 0x47447c81f9101e 0x39a166c32b026e))) (q (q (w 0x2bf43cb8b2b166a 0xbdc16b87550c92 0x273c14784430ca6 0xc1633b814f0812) (w 0x2cdc2e282630a15 0x1d5432483bf148e 0xa3c221865305ee 0x4dc2fc8677029e)) (q (w 0x203c08e88f9060a 0x1d8415582a903f2 0xb3448983ff0fce 0x47447c81f9101e) (w 0xfcc71d411d91da 0x177c45f8b0f026f 0x98e2008ab883f3 0xa4c5a888bf0596)))))) (q (q (q (q (q (w 0x243429982ab105e 0x21a41568911023a 0x151444187610552 0xa3c0e388f8851f) (w 0x1514441827b121e 0x9ec643890e838f 0xa3e40785451106 0x107c21a8135136d)) (q (w 0xaac417828f11f2 0xaf447685f70c2a 0x1514441829d1136 0x244440781c71226) (w 0x35ca0e3c761055a 0x9ec48781c707d6 0x23b42a28883101e 0xa3e02a82f4838f))) (q (q (w 0x304c48783ed117e 0x151444188ed1642 0xbd2165c1c7029e 0x29ec481825d02fe) (w 0xb2c05c8c13121e 0x47448686150526 0x23b42fb82ad1222 0x1d8414e889b038e)) (q (w 0x34ea165c5451106 0xb2c47c8b55147a 0x226c2a28883057a 0x2444155882f053a) (w 0x1d841548869055a 0xb2e476811d121a 0xf941f48ab9121d 0xb36165891311da)))) (q (q (q (w 0x5fc02a8cb30695 0x240c25b84db109a 0x177c0fc8a7b1c76 0x20bc1498ab9121e) (w 0xab448886150556 0x24343b0829d1136 0x151444185f7023a 0x244c0e388ed0656)) (q (w 0xb3647c82cd0596 0x220c2fb840303f1 0x316c48741f98a8a 0xa4c47c82cd03f2) (w 0x244430a82ab105e 0x1d8414e889b055a 0x71c476811d121a 0x35e20fcc2cb1226))) (q (q (w 0x9e4587884d0812 0x17dc53d85ff1206 0x2c82166c5df0656 0xb341f688bf051e) (w 0x177c311879f1312 0x7e4620814f121e 0x23b40e382cb1226 0x185408e890d0a66)) (q (w 0xaa444d891110d2 0x1d84149829d055a 0x1bba08ec5451106 0x186c4d941c7852e) (w 0xa3e2998b4e83f3 0xb2e30984150c41 0xbba166c19f16d1 0x2a5a177c29f0592))))) (q (q (q (q (w 0x1ec28285c5197e 0x92c1ca42f5877a 0x24ca182c2f305f2 0xc140a387f5072a) (w 0xb24145432b853e 0xd5e2018d788697 0xd1c20d86fd0ec9 0xe7616585230c8a)) (q (w 0x4cc5ae82030b3d 0x10d420e845b074e 0x80e1d28c851b0e 0x71a1d0c2af1a0d) (w 0x264c14641c78c2a 0x9dc442443b8c9e 0x119e408884f087b 0x303a285ccb50f8d))) (q (q (w 0x1edc15687bf0172 0x1f8c285827b04f2 0x148e2ef87f30bc2 0x9ec3db80b91ae9) (w 0x15161f285318a16 0x166a2d3c6630c9d 0x9ec70a45d58a56 0x1bbe32c89c88c27)) (q (w 0x272c3f98ad50eb5 0x1c14e82ad0556 0x2c30947118016 0x195c3f147618a16) (w 0x1d823b2c4df09a6 0x1d940e6476d955e 0x26242ff84b71602 0x1db438882e90f3e)))) (q (q (q (w 0xc4016802f01be 0x1514291850b0bd6 0x1f4400580070f06 0x1d8405c85310806) (w 0x184c0a78b208a47 0x142c005802d0a46 0x91c27c85c68a47 0xc401689c08a63)) (q (w 0x151629187ef0a06 0xc426584b10fcd 0x1fba309c4b70066 0x1fba388c523190e) (w 0x2cca3b0c52317ba 0x148c3f780330062 0x1db64ce811c8ecb 0x472286c49b0a19))) (q (q (w 0x138408e44e989d2 0x162624d858889c3 0x248a2bdc57b0239 0x12ac08e47b78936) (w 0x12c6258811c8957 0x6d225ac4b50239 0x126c0d841b58936 0x6ce24d81b28363)) (q (w 0x472275c4eb0239 0x13bc08e44e589ca 0x13ce279811c89df 0x472278c4f10239) (w 0x13b408e44e789ce 0x138e271811c89db 0x472284c49b0a11 0x15dc08e41a7834e))))))) (q (q (q (q (q (q (w 0x16062c0811c8aef 0x4722c1c5830239 0x15f408e44a98952 0x6ae0d5811c8afb) (w 0x4720d0c1a10239 0x6b408e41a5834a 0x1efe539811c835b 0x2c0a3e3cb130239)) (q (w 0x126c5a147cb8936 0x1f965e5811c8fa3 0x4723f3cbcd0239 0x2e5c08e47f396fa) (w 0x1f5e3eb811c900f 0x472407cbe30239 0x30dc08e482f953a 0x21a663f811c909b))) (q (q (w 0x472441ca2b0239 0x12cc08e489b9876 0x22b6555811c8967 0x47245fcaa10239) (w 0x161c08e48d594d6 0x1c3e387811c8b0f 0x472476c96b0239 0x297408e48f99356)) (q (w 0x2436657811c9207 0x472487ccf50239 0x126c0af49119946 0x12b6256811c82bf) (w 0x472489cc930239 0xf0c08e4923962e 0x24ce24d8a688787 0x232a469c49b11a5)))) (q (q (q (w 0x2aa408e48cb8936 0x25a624d896892cf 0x4724b5c9830239 0x126c10b4983972a) (w 0x264e24d8d80842f 0x35ba4cecbab0239 0x362408e49ab8936 0x27066cb811c9367)) (q (w 0x4724e7ccfb0239 0x2d2c08e4a159892 0x28ae537811c944f 0x2e22257c4af0239) (w 0x28d408e4a3d8936 0x291e706811c946b 0x4722d7c49b0b5d 0x2d6c08e49ed93da))) (q (q (w 0x63624d818c94a7 0xbd252ec49b19a5 0x1d9408e42f58936 0x15143f5411d8fc6) (w 0x148e29187ee8937 0x12d22a2c2770eed 0x4742958bf90ac6 0x17c43078ceb086a)) (q (w 0xc41d2865f0e86 0x1c443c1850b0066 0x1cd430987630a46 0x333208ec0070016) (w 0x184e291800b000e 0x184c08e866b0f01 0x47600580070a46 0x142c3a18c5b0a89))))) (q (q (q (q (w 0x2c00387350a46 0x1cd44af85448ecb 0x142c00580070a46 0x316c291411d823a) (w 0x1d1c60087848a8b 0x383c28080c707d6 0xbc4df860b0eee 0x1c443c18033005a)) (q (w 0x47439784010ec6 0x142c0c887650a46 0xbe003800b0e6a 0x1ebc3a386b7168d) (w 0x1e044e981c309f6 0x184c33586730ad2 0xcc0168191005e 0x142c2fb873500ee))) (q (q (w 0x148c08e872f0802 0x1c443c18763086a 0xbe00580070eca 0x13bc456867313a5) (w 0x4743978401005e 0xcc016800b000e 0xb6388852300ee 0xcc01884f10961)) (q (w 0x148a017c02d0a46 0x1d8a018c02d1472 0x1de397803399d6 0x1d843a1802f0062) (w 0xb438887830936 0x1e0a018c00b000e 0xbc24d87110066 0x148c01885070e5e)))) (q (q (q (w 0x4760058007005a 0x1c08e85450e85 0x1fc3a1411d8016 0x2c003802d023a) (w 0x1cbc01780330a46 0x1e0c24d80310a0e 0x148c00580070e22 0xb5c3284007805a)) (q (w 0x1c006400b8afe 0xb615682f8801b 0x304406088d70d29 0x1672017c321098e) (w 0xa9c3184031845a 0x19cc30085868067 0x10e40888458823b 0x126e556881c8223))) (q (q (w 0x21a1a4c2950691 0x1c1ca4087800e 0x142e0038652872b 0x1a9210ac0070429) (w 0x1c0774523800e 0x1516003875481df 0x1eea300c0070f35 0x1c11b4613800e)) (q (w 0x194e00387d4846f 0x90234ac0070fad 0x1c3fa4241800e 0x1c3e003870e8d4b) (w 0x9d2388c0071261 0x1c4134275800e 0x1d8600388608eab 0x2fba3b2c0071329)))))) (q (q (q (q (q (w 0x1c5bb4785800e 0x1eee00389828f37 0x27023eac0071449 0x1c6da47d7800e) (w 0x1fae0038b088fc7 0x2502011c0070045 0x1c18247ef800e 0xcae003832a860b)) (q (w 0x2042003c0071509 0x79c40847f584f6 0x27744604827922a 0xd6e0f4835a90c3) (w 0x77e0ef8d3701e1 0x84408f80a1010d 0x10d447740a185e6 0x30fc72a8830823f))) (q (q (w 0x331c2a781fb086a 0x1d9440883ef19aa 0x230447783211126 0x24c666b8a7e91af) (w 0x2044098840512ad 0x250639c8c6912e6 0x9c448282691109 0x1e9c32082b711ae)) (q (w 0xc841f3894112aa 0x17b430780c11182 0x20c2134ca39086a 0x331c2a7826903f6) (w 0x2444477860719aa 0x20c413488f891af 0x331c0fd88fb11de 0x31c442860519aa)))) (q (q (q (w 0xec563426991de 0x105c20e8bc29283 0x3b4351872292e7 0x115c1cc8bc315d2) (w 0x15c4323445792e6 0x191a15fc61b057e 0x250422b856f1492 0x186c09a87070e72)) (q (w 0x47c6f88321057e 0x246222bca37113a 0x7ec418845700fe 0x221425b84f11126) (w 0x23ec06280c704d2 0xff447788111182 0x235c1f284050802 0x158c01842698182))) (q (q (w 0x1f94586826e8063 0x319401744578356 0x25542b484c10642 0x7bc0f6859c805f) (w 0x7be30982f683db 0x191e4b3804f0c25 0x194c17882d10f35 0x259c6fa826e9127)) (q (w 0x52c168852291af 0x184c29149738f36 0x15dc2df4523809e 0x13b433782470a7a) (w 0x265616a89669307 0x24824e0c4e513a1 0x371c4e8c7831aae 0x192a4e9c8ff055a))))) (q (q (q (q (w 0xe847084a258af6 0x292613e880a8743 0x96c4e988490172 0x142a4e9c8ff055a) (w 0x224e449813f827e 0x265c01088db0311 0x23fa534c2ad04b2 0x29ae4e988fd16a6)) (q (w 0x23fc537c3d1132d 0x23fc335860714d6 0x30d247fc9d311fa 0x212447d822d0a66) (w 0x23fc25b84fd09ea 0x219414d89010bda 0x18240fd8bc91056 0x21a447f88bb0642))) (q (q (w 0x383a27acab911d2 0x21a46ca84f513de 0x30d448044f581a6 0xbda4e9c8fb11fe) (w 0x6a46ec80cf1646 0x197c138826f12b6 0x14cc11689d305aa 0x20ac47d88650536)) (q (w 0x23fc0fd8a871792 0x37f42658849119e 0x22ec19080d31092 0x380c27a88e90802) (w 0x274e3f789a892b7 0x13d627a895b09c6 0xa4c7058a67196d 0x226c4e888df0a9e)))) (q (q (q (w 0x23fc258880f0316 0x12c643f84f511ee 0x9dc0c58b8510fd 0x203e01f80d3037a) (w 0x3f40eb802701b1 0x7c40fa816701fe 0x27e45468a910456 0x203c36286c90d9e)) (q (w 0xa74155810b1056 0x3c0c18865045a 0x14ac2f188a9119a 0x58c01f88ff11f6) (w 0x3f612d829304ba 0x96c07e82a90311 0x13d447b8dff04ba 0x25ac6fe40fd9092))) (q (q (w 0x13a4278884901fa 0x23a41f280d3096e 0x349a07fc4011176 0x203c25586c70ac6) (w 0x22ec26b832911f6 0x5ac47f85350802 0x3fc27a88f71092 0x1b3e2c5854e8d93)) (q (w 0x219407f86050d92 0x8b42a786048d93 0x212407f88650d92 0xaa45af80fc8d93) (w 0x23dc42484d70ce6 0xf94364860509ea 0x3fc20088bb11d2 0x21fc06384b08d93)))))))) (q (q (q (q (q (q (q (w 0xb9c14e89670216 0x1b2444d89b313a2 0x1004474832901fe 0x23a46f280fc81ff) (w 0x22ec27484b71222 0x3f607f860909de 0xa4c14d8aad1055 0x44c08544b191fe)) (q (w 0x21fc54180850dca 0x35043cc85db0ba6 0x2afc13b818b0752 0xa3c2ce860f1446) (w 0x1dc43d588df037a 0x5542588a890d8a 0x12dc30388cd01fa 0x22ec01f88ff0a56))) (q (q (w 0x13d447b816b09de 0x182427488fb045a 0x21607f89111092 0x219407e82a916bd) (w 0x153c3034085810a 0x3fe4fb89d081fb 0x2e6c0cb81191901 0x1e9c5a38b6f178a)) (q (w 0x89c3cc816912aa 0x189c0858865045e 0xa741548db30c8a 0x233442480ff0526) (w 0x17b430785e30fba 0x12c62b488ff0a56 0xaa412d8b5f1bfd 0x3f42588d8b10ca)))) (q (q (q (w 0x23dc2f18ab91202 0x3f604288ff09ea 0x9645c2815b1bfd 0x1c8413944b184b6) (w 0x1bec3a4818b0d93 0x219429a816b1aca 0x233c47f85e30552 0x34c6fe84b10642)) (q (w 0x22ec27a88f707ca 0x3f447480850802 0x31c1278c148963 0x34c6ff8ab310fe) (w 0x23a419088cf07ca 0x11dc14e810b0c2a 0x12c442480ff010a 0x178c07e84011176))) (q (q (w 0x3f647f84f511ee 0x2aec0b1862711f5 0x42c30a80fd04ba 0x212407f8293053a) (w 0x13d447b80850962 0x7dc577408591fe 0x34a4178864d02ba 0x227c14e8259059e)) (q (w 0x2e4207ec5f90c2a 0x1314299822d0ad2 0x153c4af40ff8c1e 0x29720fbc0851016) (w 0x202c6458d5711be 0x162c0b18293010a 0x35ac47b88ff03ee 0x202c62d89008963))))) (q (q (q (q (w 0x52c6a244f5810a 0x9543c180190d2a 0x203e042880b0962 0x42c41582bd0691) (w 0x176c23d83a90dca 0x2adc3cc829d0556 0x2334307864516ea 0x178c14987dd1152)) (q (w 0x21fc26788ff0a56 0x60c43284f5045a 0x22ec4248783001e 0x21440584b113da) (w 0x203c6b588f703ee 0x21440584b11baa 0x12c46a587828963 0x257a258c0851016))) (q (q (w 0x5dc47b8c8b11be 0x7dc05c825d02c6 0xa4c042880b11fe 0x153c52941f78962) (w 0x1dc401844f591f6 0x21941948a89096a 0x34cc0b9815b0a56 0x1d9412e884911ee)) (q (w 0x162c05c840501c6 0x12c40fb89ed09ea 0x21440588ff0526 0xc6042880b155e) (w 0xd32042c0cd15bd 0x259a0fbc37706e6 0xdce0d38a630c26 0x1822077c6a501dd)))) (q (q (q (w 0x348c70b437789de 0x158430982708963 0x18446a08d9e89eb 0x1b2c4b1863f15ce) (w 0x1e4c3c484210f4e 0x137c2ff8d5b0f0e 0xf9401a80511176 0x38406f884902c6)) (q (w 0x22405c84f504ba 0xadc16886130f36 0x1f742a5882b04e2 0x183c2ef88651152) (w 0x23f450f89010bca 0x225a06fc8ff0062 0x23fc06f8297146e 0x2a243c440df90ca))) (q (q (w 0x39a27acc9b05a3 0x1ec1f2892715fa 0x11dc3c486951936 0x1a522a7cb751512) (w 0x2dd42a784770296 0x212468288f715ca 0x33405c825d1aae 0x23f406f88e90bd2)) (q (w 0x152c415829b0062 0x2c9a2a7c86511fe 0x185444b82c9053a 0x37c066854b0a9e) (w 0x2e43ea40df91fe 0x158614e825a8a9f 0x37c43f82791091 0x6ba06fc03111fa)))))) (q (q (q (q (q (w 0x142c38746a58422 0x37a387cc611106 0x225a06fc0b90faa 0x9f442447dd853a) (w 0x202c4ed84ff101f 0x13fe01888fd01be 0x29ec12c86150fb9 0x9f442484f30bce)) (q (w 0x23f447f80df1016 0x23ec06f87db0062 0x23fc14d803111fa 0x13fe27f88f710ca) (w 0x67c659861304dd 0x9f4424827b10fe 0x202c01888fd09fe 0x1f4c41544ff81be))) (q (q (w 0x292227fc4ff0fbb 0x220e01888fd01be 0x355c40748a99092 0x23f406f880b09fe) (w 0x2cb413744ff8062 0x9ec0d085e510fe 0x1e7c4c48b290bfe 0xa7444b86150c46)) (q (w 0x202c2ef829b04b2 0x23fc432853301be 0x355c01888fd09b2 0x355c3ee88831092) (w 0x22ec3d488831092 0x23f447d80df09fe 0x1a7c06744ff8062 0x9723d4c1a71226)))) (q (q (q (w 0x13fe27f87dd9bfe 0x17442eb874b0bfd 0x10c72883ac9107 0x355c454489786c6) (w 0x1f5442444ff89fe 0x202c01888fd04fa 0x1f7245dcdff01be 0x5bc12e47dd82fe)) (q (w 0x21fe13d887e919b 0x31bc28280dd1692 0x91c06f880b0392 0x233e01888fd09fe) (w 0x2334467819f10fd 0xc447e88a902de 0x21fe45d80df1016 0x37c25d87db0bfd))) (q (q (w 0x19143cf89890bca 0x23fc01888fd0bbe 0x6842768c6e8fb7 0x1f6c40788cd82de) (w 0x23f447b887f1202 0x13fc06f880b0062 0x22ec43288ff0536 0x5dc6f088a88fb7)) (q (w 0x1f6e27f88bb0fb6 0x13fc27c8d9d0fb9 0x219429a88f70a3e 0x23f43ed880f11fe) (w 0x37e06f880b0062 0x37e06f81fb1055 0x198c63080ef0875 0x5e60bc8bfc81df))))) (q (q (q (q (w 0x122a21dc4770ef9 0xbc227fc1e90552 0x37a3edc23f0552 0xaa412d47dd941a) (w 0x2d7c3c1480f81be 0x37c154880f016a 0x212447e827d1016 0x280a018c0310fba)) (q (w 0x2fc56840df87de 0xe6420d845c8f07 0x161c28c84908fbb 0xe3425045878956) (w 0xf6c464480b8712 0x20ae1f68984901f 0x1242424c3e91191 0x34d43c648658046))) (q (q (w 0x23241c5838907d2 0x22a65ff880a90ff 0xe1c01f84cb15b1 0x202a45dc38b0712) (w 0x2372467c477097a 0x11dc67748e98cea 0x236446888f78a56 0xe1c25b850309fa)) (q (w 0xc247dc38d0712 0x197c47248fd990e 0x1c943d68e1b11ff 0x31c48988789203) (w 0x379448083e10182 0xe2c1c48a1b1192 0x187c2fc88e909e2 0xe1c3078bf891d3)))) (q (q (q (w 0xc2489c38b071a 0x16942484407880e 0x2d6419b88d90602 0xcde01f8389070e) (w 0x1c1c3d381c311fd 0x23222d2c38b071a 0x28d443c48ff87da 0x13647238bb8924f)) (q (w 0xca4417495b87e6 0x17fc6be83349367 0x104c709889093a3 0x386c04984550c36) (w 0x1e1c3c887a70e82 0x13644ad85ff0a3e 0x27be1f9838b070e 0x203e3c38721101d))) (q (q (w 0xa8433782470fd5 0xd7c2a98806941b 0xfee1fd80308aa7 0xc2338c6710061) (w 0x524018465d8cba 0xff61fe80308293 0xc2332c6650061 0x19b401846758cea)) (q (w 0x109621280308cdb 0xc21ffc3ff0061 0x117c01846778cee 0x109e213803088bf) (w 0xc2330c6610061 0x108c01843b38766 0xede1db80308847 0xc2221c4430061))))))) (q (q (q (q (q (q (w 0xee4018446188c2 0xeee1dd80308773 0xc2232c4650061 0x11ac01843bf877e) (w 0x1026204803088d7 0xc2231c4630061 0x50c018414f829e 0x5060a080308287)) (q (w 0xc20a8c1510061 0x11d4018414d829a 0x11b6236803088eb 0xc2237c46f0061) (w 0x11cc018447188e2 0x111622484448063 0x10b21e0c4490781 0x11240a9442d8892))) (q (q (w 0x1126224867882a7 0x2a239c5ed1265 0x17c40fc400b8cc6 0x19e60908c7883f3) (w 0x3932403c5ed1719 0x13140c749338bde 0x26162f98984831f 0x3fa4a0c3f51281)) (q (w 0xb3c07740ff8bda 0x23ee47d84f081df 0x220a51ac5e31519 0x10141e448838b96) (w 0x27ae2f189ea8793 0x390a089c61b0225 0x197c08e4a498c36 0x252630a8948823b)))) (q (q (q (w 0x46a15fc5f3057d 0x17b4017411b8266 0x4ce2f68d48805f 0xcda306c5ed0c19) (w 0x15f42e2433787ea 0x544531c0870a16 0x299e23684750246 0x13344218aa3176d)) (q (w 0x1ae45dc8a6b89b6 0x1cc038806f0f1e 0x29ce1aa8353069e 0x19bc46c82ad149a) (w 0x17f45b28e20949b 0xe2c1c683890b96 0xd3c039807100de 0x154a2fec35506a6))) (q (q (w 0x38822a9c2ad171e 0x13342ff8a8187d2 0x1c4037855311a2 0xd541a9834f00e6) (w 0x179433788d90ce2 0x154e57885fd149a 0x1cc038806f14d5 0xab41aa8353069e)) (q (w 0x1d042098bba8bfb 0x19c42ff8791149a 0x154a526caf10bca 0x29342e589b90826) (w 0x19c41c5838d070e 0x23642fe8af10bca 0x1bc3388a810cde 0xd4c1a7807300e2))))) (q (q (q (q (w 0x1094318455386aa 0x154c1568849149b 0x2bb40b1825894d7 0x1dc43b989f91312) (w 0x236446885fd1772 0x18bc28f853d0a82 0x17f65358553055a 0xd7a535c2ad1499)) (q (w 0xab42a98d2d0bfa 0x17f62a38bb68aa7 0x154c46e84ef1549 0x2a162f48e208aa7) (w 0x96c12c80210e51 0x2a461568c99151b 0x2eda54bc66b0ed9 0xd3c1a980711522))) (q (q (w 0x2a761aa806f00e6 0x25e6156897914e5 0x25e4539ce171c41 0x1c403789ef0ce2) (w 0xd541a9834f00e6 0x29ca4bcc5e10bca 0xd3c039807100de 0x2eea4f7c35506a6)) (q (w 0x18bc209866d07e6 0x224428f82a71c26 0x24c2eb861b090e 0x1e443d389f90e82) (w 0x17842f287870f12 0x17940b189ef09a6 0x22d454e897911b2 0x4c417c40938aa6)))) (q (q (q (w 0x2dac60d8223054f 0xff44af8805007e 0x210c1f284b711b2 0x226c3038aa514a6) (w 0x24c46e82ad0cd6 0x22d41c58389070e 0x2362049c9f30aa6 0x24c57848918a7a)) (q (w 0x23642f0895a92f3 0xd7c2a0853d11a2 0x18bc318851f084a 0x154c45a89791a5a) (w 0x2f3c234889092b7 0x1094215880506be 0x1bc1c58389155e 0xd4c1a7807300e2))) (q (q (w 0x18bc421841306aa 0x34bc52286551136 0x24c4728553116a 0x2374542895a8127) (w 0x1cc038806f0126 0xab41aa8353069e 0x11a61f68e208127 0x171a2a9c7211309)) (q (w 0xe2461f48918772 0x22a24adc5f30716 0xff430348a98b9a 0x29aa4f7c8dd12f3) (w 0x12ec2fe4a458ce2 0xd3c039807100de 0x2364049835506a6 0x24c59485ff0bfb)))))) (q (q (q (q (q (w 0x24c26085fc94e7 0x1e1c4548a728bfb 0xe2c1c485fd12b6 0x29141f480930be6) (w 0x275442145fd9192 0x234425e84bf116a 0x17f446e80930a8e 0x22d451c88429153)) (q (w 0x22a446c84c3098a 0x22a62fe88dd0126 0x1c341c5838907b5 0x234423b880b0eba) (w 0x232404985f31152 0x27541f2860a93ab 0x199e2fe88dd0cce 0x140445a83e713a9))) (q (q (w 0x237452288c90cce 0x22d2333c5470bfa 0x33244728ceb126e 0x237452288c90126) (w 0x275633388d90bfa 0x115433584131391 0x17f446e838b070e 0x20141f5895b0e72)) (q (w 0x24c4648a4513aa 0x17f461c88dc93ab 0x2a444ea86670a12 0xab44714a738126) (w 0x2c2c4028b4110f2 0x22d467588e50caa 0x23741c5838d0a0e 0x275433388d90bfa)))) (q (q (q (w 0x22a454888d108ee 0x29cc4648093148a 0xc6c5af87288127 0x2edc1548185092e) (w 0x147c299852b10be 0x183c2f285fd97f2 0x1bc1c5838d070e 0xd4c1a7807300e2)) (q (w 0x195604988e106aa 0xe341c4838711ed 0x2372333c09311c2 0x137426c88431136) (w 0x26ea454c7d7116a 0x131446e884307fa 0x22d2454c8a90982 0x133c25c88dd115a))) (q (q (w 0x22a645488d1099a 0x104c2138e53179d 0x53c120846f10be 0x2b8c1f283f1100a) (w 0x1dc43b989631312 0x17a4489859b11ca 0x1c4037838d070e 0xd541a9834f00e6)) (q (w 0x236429588a91192 0x23444f7809311c2 0x54404c80308483 0x8040c686510a8a) (w 0x217c0c282a903fe 0x2ea428f85330446 0x23841c683870b36 0x29f204cc8d90126))))) (q (q (q (q (w 0x20141f1814f0172 0x1dbc390895b07e2 0x22a41c583890132 0x25e446e88c90bd2) (w 0x351a04cc8d90482 0x2643eb88b507da 0x177c454838b0712 0x25e446e88c90bd2)) (q (w 0x24c47088d90482 0x26432a88e48133 0x23644bc88dd1152 0x21e44e788428133) (w 0xf8419d80c7007e 0x1e44390895b0e16 0x201445a83290f0e 0xf941ff83fb0bfe))) (q (q (w 0x23742ef85e90132 0x2324454824112f2 0xe2c1c4838711b2 0x210a04cc09311c2) (w 0x31c26f8879133a 0x1c344c483e10bfe 0x239470d87b10f5a 0x177c1c58389105e)) (q (w 0x9062f4809311c2 0x5fc01a824703a5 0x1c1c421833b09f2 0x904263895b1176) (w 0x9062f48389070e 0x1d7419d870d01ad 0xe1c4ad88cf0e0e 0x134c2f4838b0712)))) (q (q (q (w 0x19562f48e1681af 0xfc43c84af1085 0x386c19d80c711ca 0x1c843d3870b07c2) (w 0x35c32a87870f22 0x17a412088d109a6 0x232440288b50652 0xff41ff83fb11ba)) (q (w 0xe2c1c4838707ca 0x34d2120c0990126 0x385c1f6838b0712 0x26451388dd0cab) (w 0x108c23648cf8482 0x233c71048e3876e 0xd3c039807100de 0x22d4468835506a6))) (q (q (w 0x1bc51388dd150a 0xd4c1a7807300e2 0x233e04c824106aa 0x23943078d9b1c35) (w 0x16f432885e90a3e 0x27a42bb86011192 0x11b4018841306be 0x22b427583b911ba)) (q (w 0x26412088e3119e 0x24c47088d10bc6 0x14146b28842919f 0x180458885c510be) (w 0xc41af85790ca2 0x90447188e10772 0x23943ab89f90132 0x202c3ac87ad1c36))))))))) (q (q (q (q (q (q (q (q (w 0x179c46884bb08ee 0x385a3abc093119e 0x179c40589550f0e 0x22d471084bb08ee) (w 0x1cc038806f0eae 0x233c1aa8353069e 0x181c46e475791a2 0x23723abc2410eae)) (q (w 0x1f5c45a480b934e 0x23de26484df119f 0xc4c27b8a6506bd 0x1d5c04c824111c6) (w 0x23fe47f88b4933b 0x23dc68a817f1085 0x1eb44c485ff096e 0x2f4c47285e51c36))) (q (q (w 0x23fc04988e10bbe 0x1d5c04c880b133a 0x6840e747578482 0x238c3ab835e839f) (w 0xcd204cc0990482 0x131c253830118a2 0x6841fc84950bce 0x315440287290316)) (q (w 0xe1c12e80bf0172 0x5fc196838d0712 0x1bc542424189f2 0xd4c1a7807300e2) (w 0x5dc394475786aa 0x974471c1870e53 0x210c13e88050172 0xff440542418482)))) (q (q (q (w 0x35a445a824111ba 0xcd455e859a8483 0x1e443c7870b0d72 0xe341c483870bfe) (w 0x11a404988e10bbe 0xd3c039807100de 0x238c3ab835506a6 0x2014616882488d3)) (q (w 0xf8c1f8829b0182 0x175c390895b17d6 0x14cc2cd8cef0ede 0xe2c1c68389070e) (w 0xf8e04988e10bbe 0xf8c42f81851089 0xfec18987d71192 0x27bc3ab8469116a))) (q (q (w 0x61612088d91152 0x53c073890315f9 0xfc445a88050172 0x23242ff8e1707ca) (w 0x23943b984431312 0x14ac489859b0cce 0x23442f1838d070e 0x1d5c04988e1030a)) (q (w 0x142c4f442418132 0x53c0708475025a 0x21e21f1c3b90172 0xdcc43c4469943e) (w 0x201413e827b1086 0x236404c84eb07c6 0x31c23443e38482 0xe241f883e10182))))) (q (q (q (q (w 0x1442a244698716 0x53c073880b85ee 0x142c23488050172 0x1eb470d88e50886) (w 0x12843ae87590e1a 0xe341c483e308ee 0x1d5c049818511a2 0xf8e12088d90132)) (q (w 0x22d2234c14f01c1 0x61446883e30caa 0x21e21f1c8c90eae 0x386c06388e5095e) (w 0x1e1c39087a707c2 0x35c13e88431c2e 0xfec1948805116a 0x23241f183e507fe))) (q (q (w 0x2344049838b0712 0x90446c8757030a 0x9062bb835e81af 0xd7c1f1c42308e9) (w 0x26402980870246 0xc3c1a6409987f6 0xfec2be80998132 0x8ec04c44af8772)) (q (w 0xee41fd84af0b8a 0x2642bb89bc8133 0x236442188b50772 0x22a426a84d30976) (w 0x61446880d7096e 0x19d446e409993de 0x14ac266859a81af 0x24c470838d070e)))) (q (q (q (w 0x130426c88ce830b 0x13345db809901ae 0xd3c039807100de 0x26406b835506a6) (w 0x236430785e50bfa 0x35c332867711ca 0xe2c1c683870132 0xd3c039807100de)) (q (w 0x24c470835506a6 0x137c52188428133 0x1c2c4128335017a 0x70c4dc87b1083e) (w 0xe341c483870c1e 0xc0404988e10716 0x26418988b507e6 0x131c4d988d881af))) (q (q (w 0x274418988b509b2 0x22d41f980d711ca 0xe241c383010626 0x24c47080990bbe) (w 0xe2440785fe81af 0x24c47085df0716 0x12be42480988477 0x12dc26f8c071085)) (q (w 0x195639487be8bfb 0x19542648ce31085 0x276a32ac5fd116a 0x22d425b8655030e) (w 0x35c257823b0bfa 0x107c658882481af 0x26404988e10826 0x12bc5408bba895f)))))) (q (q (q (q (q (w 0xd3c039807100de 0x17f604c835506a6 0xfdc63481fb1049 0x1ec43a085fd100a) (w 0x2641c5838d0386 0x21e22fec09311c2 0x249a1e1c0c70786 0xfdc64d884304f6)) (q (w 0x1c841e183e08cab 0xe2446486550f0e 0x239406b88d10716 0xf0e04c83f70bfa) (w 0x177c2668e470309 0x8ea0c2c09311c2 0x61446c83c30976 0x35c468809907ee))) (q (q (w 0x326c2a788428787 0x2645dd873d1312 0x201425780d711a2 0x1c40378a810786) (w 0xd541a9834f00e6 0x134c11d43c38132 0x2641e188b507e6 0x26211dc0d711a2)) (q (w 0xf0e04988e110fe 0x3418785771429 0x12ec42188b5062a 0xf0c25b84d509a6) (w 0x8ee11d80d711a2 0x8ec46c8a810309 0xd3c039807100de 0x234404c835506a6)))) (q (q (q (w 0x1c40378a8501ae 0xd541a9834f00e6 0x38842f9837681af 0xd3c039807100de) (w 0x2374200835506a6 0x199c46c418581ae 0x10043048c5d096e 0xddc0c280d711ba)) (q (w 0x61606b88dd0802 0x21a451c8d951c1d 0x1bc0698185176e 0xd4c1a7807300e2) (w 0x35c46e840106aa 0x199c2e88bea830b 0x317425b88d90a56 0x1d9446885e3134a))) (q (q (w 0x201455789ed0526 0x23841c68387030a 0x61606b88dd0126 0x17bc194884d11c9) (w 0x1bc71080d711ba 0xd4c1a7807300e2 0xe1c1c7423b86aa 0x172404988e1071a)) (q (w 0x8ec46c430f8ba2 0x8ee0c288b5061e 0x8ec187c5f31c41 0xd3c039807100de) (w 0xc3a11dc35506a6 0xd3c039807100de 0x1822187c35506a6 0xc3c18ac4e313a6))))) (q (q (q (q (w 0x1c4037823b176e 0xd541a9834f00e6 0x2a3211dc0d711ba 0x2abc2fb887912d6) (w 0x8ec149830f1c42 0xd3c039807100de 0x25f211dc35506a6 0x269425b8adb167a)) (q (w 0xe241c384050172 0x8ec06b88dd0716 0x61445a88c907ce 0x1dcc2ea430f8132) (w 0x138c38488d911a2 0xfc45d833b09d2 0xe1c25b88fb1086 0x24c470838d0712))) (q (q (w 0xf9c11d80d711ba 0x2640c288b51192 0x1ce21c6c30f100a 0x210c5d388e912b6) (w 0xe1c19d803f01aa 0x24041f088e10b4a 0xc3c402838d0c0a 0xf9c06b88dd0126)) (q (w 0x2640c288b51192 0x3561c583890476 0x23a470184bd11a1 0x35c46e809311c2) (w 0xcdc2554387900a 0x210c45d84d7176e 0x18142d280d5070e 0xf9c1878805071a)))) (q (q (q (w 0x1bc11d88c90652 0xd4c1a7807300e2 0x26404988e106aa 0x61445a80d711ba) (w 0xc4221850a80df 0x69c17181ca80e3 0x139c0bf8aa312ce 0x24e221865080e7)) (q (w 0x184c3b080530391 0x5bc0cf8a950d3e 0xeec0a880308133 0x15ac113859e81ab) (w 0x6160bf89d681af 0x914659897103a5 0xc3e44986528477 0x2c8a19bc4351735))) (q (q (w 0x544309434f8102 0xd560ad81b086a7 0x1a221c3c06f129d 0x1bc389438980de) (w 0xe3603786968717 0x1a6203ac06f00e9 0x1bc34e438f80de 0x12be03786848787)) (q (w 0x1bf2274c06f0e29 0x1bc33e456b80de 0x169603789ac8b3f 0x2dc215dc06f0575) (w 0x1bc35045c980de 0x9e03780268bab 0x1b7a032c06f00c9 0x1bc11945fd80de))))))) (q (q (q (q (q (q (w 0x19560378bd08467 0x3812333c06f1289 0x1bc1a4467d80de 0x1a160378e3e8693) (w 0x80a1cec06f0739 0x158c255406f80de 0x1a262118b828407 0xe2a012c6910049)) (q (w 0x1a5e02186918dee 0x25e234cc2ad04bd 0x1a76299829b16a2 0x1a7634e8cf1118d) (w 0x18540c58a831145 0x107c4f586fb1116 0x178c23b816b04ee 0x242c47a83fd0a6a))) (q (q (w 0x2154543860714a6 0x24646218abb118e 0x40234ec29b0d3a 0x1daa34fc0eb015a) (w 0x50c53146a18e06 0xee436fc67702a2 0x52c03587968def 0x2cc4188824b11da)) (q (w 0x246446386950a96 0x132426d84df1116 0x326c2ff82791216 0x205c2ef8ac91596) (w 0xfb447a431184fa 0x1bf66ca8d628df7 0x222a381c61512b9 0x1bec463471384f2)))) (q (q (q (w 0x39c02886948df7 0x9f440b814f0172 0x1bec1f287130622 0x21c471988a28623) (w 0x2abc154829d0526 0xc4423b890b09aa 0xc46485827d102e 0x242c1888ac91935)) (q (w 0x21603c80848623 0x97237dc4470061 0x1d9440b47138fde 0x2242188c31104fa) (w 0x86404347158a0a 0xefc23581ee8433 0x11ae1df803083df 0x21a394cb390c79))) (q (q (w 0xbe23abc14302a2 0x48410c475981ba 0x7fe10081ff012e 0x1d82100c3290955) (w 0x86617882f30286 0x199e07580ed0ccd 0x1e5e3098151000d 0x1daa402c76105ed)) (q (w 0x110622080430df2 0xbc4179807d0ec1 0x1be6341898480fb 0x10423aac2ab0ea9) (w 0xd2433384190c76 0x4c0898b5d00ca 0x2fdc2ed808b1746 0x1bd40b3836b0912))))) (q (q (q (q (w 0x2f845ba8d1f05b6 0x14bc0b5822d09a2 0x1e9c37282970c1e 0x196203860a8027) (w 0x101e527899116f1 0x182e1f684350265 0x24f23b5c29b0961 0x92417a480f852e)) (q (w 0x3be14e80ee8493 0x24e28582e30125 0x194c66586790a15 0x104c23842f5853a) (w 0xa5c2ef8be08cf3 0xe5c23648258c2a 0x14b42e44843885e 0x172621c84331432))) (q (q (w 0x253424488970b41 0x153431648498d72 0x69c46a454d884a 0x37dc561462d89da) (w 0x213615589f719c2 0x181242fc67717d1 0x300c64e487991ce 0x205c34e8e2710e2)) (q (w 0xff40db88790a9e 0x246463b890b0c0e 0x1a76426883712a2 0x27241e88ce10d31) (w 0x1a76303869d123e 0x21e640b827b1239 0x1a7634e888b0a9e 0x21fe48f82ad0a39)))) (q (q (q (w 0x231a43cc8791115 0x331c51c853316a2 0xaa4438887911be 0x213428e88370526) (w 0x153c40b869d10fe 0x11cc2638e3a8a3b 0x2acc3a144738bbe 0x14742a7825d017e)) (q (w 0x7be33b81ee8a3b 0x3228ecce10a39 0x3234ec0bf1566 0x134c6ad484d9a1a) (w 0x1e6c073487987e6 0x14bc3a58c9a90ff 0x13142f0847702d6 0x19dc4e2474b8bce))) (q (q (w 0x22463398a529117 0x17fa347c59f0d1d 0x7ec40e489387e6 0x22a65cf875a9147) (w 0x17942f38995106d 0x50c3b082f0916b 0x1e33880070f2e 0x38a3cbcb5f1151)) (q (w 0x53c17b48a987fe 0x23c22a48bb8cee 0x214c4878908811f 0x76c0eb85a49193) (w 0x1d1c0be8698919f 0x309c4fb880d0172 0x195c12b48d1855a 0x23443fc884b0172)))))) (q (q (q (q (q (w 0x68471448d1855a 0x214c48488c909ce 0x1c341ed831f11a2 0x177c2f08a330f62) (w 0x232621a83e90b96 0x214c57b8a7f1141 0x20f460e869891a3 0x371c3fc467f8cfe)) (q (w 0x235605c80bf0eee 0x34ec468867f8cfe 0x23543ea48d199ba 0x23544cc87f891ab) (w 0x29fc0588c8e91b3 0x212c5bd8a228163 0x2e405886571b42 0x32058c7f910a6))) (q (q (w 0x1f4c3fb48dd82de 0x282c53f87ff15aa 0x2364058854f102a 0x232446887ab12c6) (w 0x1f4e2f5827904f6 0xfa426c8d4f1b0d 0x15420180e69193 0x296c4da874691b3)) (q (w 0x1541ab87b7048e 0x22f2470c4bb096e 0x238625d88e112ea 0x1fec3ff851f101d) (w 0xc4c0bd8a7f0932 0x2034401881102fe 0x12ec25b88e1102a 0x212a058cd950162)))) (q (q (q (w 0x23540bdc84f0a8e 0x26242ff84bb0162 0x1eac3d68c4712c6 0xfa42f58a331b76) (w 0x1f4c13d8279086a 0x1f441ab87fe8163 0x22623e8c17f14fe 0x1edc484880d141a)) (q (w 0x214a3e8c4bb0fa2 0x12ec26087d102f6 0x1e1c3d388d08fa3 0x183c30d87d10bfe) (w 0x9e41f485eb0162 0x2c63e98d9504f6 0x214c40a83571189 0x1a621abc5df1a9a))) (q (q (w 0x26fa3e8c0b902fe 0x1f463e888bd00aa 0x1f4440685471021 0x128c2b4835702f6) (w 0x1adc1ee80c104ce 0x1ec43d78c470e1a 0x17342f085fb1466 0x1f4c6ca80b10b96)) (q (w 0xfa42f5827904f6 0x27dc3c240b1886a 0x99e388825e82f7 0xd5e05882bd0cfd) (w 0x2fb22a3cd2d1afd 0x10d41ed85d7093e 0xd5a24fc7a70e42 0x213a1abc27b04f2))))) (q (q (q (q (w 0x11622fdc4e709c2 0x32445b6408f811e 0x1c843a083db011e 0x19fe21a87870f22) (w 0x20623d8c29d17f5 0x20623e8c83d054a 0x1ec455647d384f2 0x238605882bd11a3)) (q (w 0x9e43e98daf14fd 0xaf43d888e1103e 0x9ec67647d38162 0x23864fb825b0172) (w 0x195c6d0876b1095 0x17ac13c883d14fe 0x1dae3e980b1057a 0x1dac471c27910a5))) (q (q (w 0x272a3b5c35711c2 0x227444c88cd14e2 0x232443c883d096e 0x107c23982791c76) (w 0xa4c14e88a10c1e 0xfa431a85eb0bf2 0x1f4c1ab80b1057a 0x5e43e4476b8ed6)) (q (w 0xe343e087bd0f6a 0xa6c1b283af0e32 0x17fc58d86210b2e 0x1a3430787870f32) (w 0x10d41f4808f08aa 0x1a842b94179883e 0x144c2c6849d064a 0xf840e186210bfe)))) (q (q (q (w 0x1c843d389631312 0x5e439c873b0e7a 0x10d41f4860f083e 0x214c14e88e082f3) (w 0xaf42f581791142 0x1dac1ab82c3058a 0x9ec058826504f2 0x70e14e8aae82f3)) (q (w 0xc94132c7010715 0xa943fb42c38a2a 0x1ec455742c58ffe 0x5e60bc87d286cb) (w 0x353414e8aa311c5 0xaf40bc85df1516 0xb0a058c3570162 0x5e631b877d093e))) (q (q (w 0x2fb437f86170ad5 0x5e63d38179064a 0x16f2161c4e11475 0x19c431843578772) (w 0x32646dc438d884a 0x1e5c40d43af84b6 0x127e05a8698893b 0x1fda078c15d01e1)) (q (w 0xee423a415d84f6 0xeec018451587f6 0xc84139458d829a 0x5340a0808684e7) (w 0x165e26388608283 0x277231bc32111dd 0x309c482468d82e2 0x1a862ef85e1122e)))))))) (q (q (q (q (q (q (w 0x1eec38886470391 0x18ac1cd4647834e 0x2ec43c385ff0b9a 0xfb419084c70bce) (w 0x17fc59c8b7e8c57 0x17fc2eb89868dff 0xd2670c83488e33 0x257a3b5c9ab106d)) (q (w 0x322c47947978cea 0x8446e47bb99d6 0x148c4b980e712da 0x25b40db8dad080a) (w 0x1f4e4e6896c8f93 0x39a430c16f12d9 0x2bda464c14f07fe 0x191c30585df1332))) (q (q (w 0x184a323c7c912da 0x53c45d867708d6 0x354432388a888d7 0x71a323c7d312da) (w 0x1d0a454c78912c6 0x343c32388611296 0x38a0e0c96d0382 0x26d20e0c1c10806)) (q (w 0x9d64b6815b04ea 0x9d44b6817d0019 0xde20e0c5230382 0x2d5447942758c92) (w 0x148e1df80a486f3 0xa0614085d9050d 0xa1e2ed85d70509 0x191e07680e90b49)))) (q (q (q (w 0x21860c181730019 0x214246ec3290969 0x1d8457548e18f92 0x259c472c2d30c26) (w 0x972473c1a709e6 0x381c42648e99c0e 0x4d43568ad2909b 0x21444708ab28d5b)) (q (w 0xbda470cdad11d2 0x71a136c26d1bb2 0x32e470548ed98f6 0x23de6ec827091eb) (w 0x19dc47dc75705ed 0x240647b8b4891ff 0x23ea481c12d143d 0x93c1a448fb8cca))) (q (q (w 0x243e030805f0693 0x4a234c3ff08d1 0x1e943cf86d30e9a 0xa5c2f18e0b0f32) (w 0x249e675896a9227 0x135426487d710cd 0x25366ea886c928b 0x19cc32f8d6d10e1)) (q (w 0x256e4d2886c929f 0x141c2818d6d0f2d 0x140e4a6886d12b6 0x140c4a6cc5b10e1) (w 0x19cc436450390da 0x25c671c886e92b7 0x2fb45d282310ba9 0x17b423b8db318d6))))) (q (q (q (q (w 0x1e9c4aa852b0ad2 0x1abc3d086b90f32 0x361c43149738c1e 0x1d044b989ed10ba) (w 0x1d9443386af0f46 0x216420f89a5096e 0x2abc149829d177e 0x20e43e0860f0cea)) (q (w 0x21ac4b8886d0a06 0x1fec436894d12b6 0x140c4af886c8a07 0xb5465645038ff6) (w 0x25ce0978444929b 0x26142b580c50619 0xfbc1908de307be 0x2d245f88604818b))) (q (q (w 0x206c5d98be4861b 0x25f61fe886c92eb 0x21b44c3c6750c0d 0x123c4f9497d92fa) (w 0xf4412d4991855a 0x187c4b886070c62 0x277a4b8c2ad10da 0x33c442e499d817e)) (q (w 0x2efc55649a790da 0x281c09a89ab9036 0x26aa4d6c97d0a06 0x21bc4be89ad083e) (w 0x1c2439e89ad92e2 0x25f41d283f5067a 0xcf626e8503007e 0x166c1148b7b0739)))) (q (q (q (w 0x219c2f1852b15e6 0x1c2435c8a030eda 0x1cf439f886312c6 0x216c05589ad0e76) (w 0xe941fa897110de 0x1374281803f12fa 0xa9c06c49b990da 0x8c41ce80270526)) (q (w 0x2bcc2cd82230452 0x178c2958167060e 0x1ae4501876d10ce 0x1a2c4fc89630e12) (w 0x1cec39e873f10c6 0x21bc42d89ad0e8a 0x25f41d283f512e2 0x21b426e8503007e))) (q (q (w 0x3872114c9b9067a 0x34c2c5832d1ada 0x21b411488391136 0x25d2114c50312fa) (w 0x140c069825911b6 0x8a44d34231977e 0x183c2c88c1e8453 0xb546b08870854f)) (q (w 0x25f428183eb056e 0x2ec43cc8624867b 0x178c19e82710182 0x4d414c88670c2a) (w 0x8c45438859083e 0xc8413b885705ea 0x218c1f5897110de 0x294c465897d0a06)))))) (q (q (q (q (q (w 0x8c6114886b10da 0x21b41188c4310b9 0x20e2118c22910d6 0x21ac436823112a2) (w 0x6e466142298452 0x15a44338cdb1916 0xddc25b84fb1072 0x21bc2008a1b1472)) (q (w 0x8a44ad886b12e2 0x253c4be41b990da 0x3032118c22910da 0x124441c830109ba) (w 0x1c2411888f909c6 0x2d44433873d0a3e 0xfd41d28e27140e 0x107c09a81b910ba))) (q (q (w 0x21bc4be85031036 0x21c44ad886b12e2 0x7ec43682290cbe 0x56c14c83908373) (w 0x96c556899d1036 0xa4c4b8886f04b2 0x10041bb41b98372 0xcf62628b1c8463)) (q (w 0xfac06384351af5 0x140c20f813510c6 0x17c44b8897d10de 0x26ac0dc885710e2) (w 0x6e643682290cbe 0xee41fd86fd0fad 0x27dc4ce825a8453 0x97405c869c86ef)))) (q (q (q (w 0x8340cb43918e22 0x1f1a106c4a1094a 0x2d140d3439d8cc2 0x1d5c23845038316) (w 0x235a2c8c6630016 0x109c28a466192aa 0x1c5234ec6770292 0x53c28a46fd8cee)) (q (w 0x1cf647b82f68e2b 0x1cfe0d384f311c9 0x21ac4318ba31649 0x104c1b68471077e) (w 0x19143128ad50a26 0xb94173886f0bbe 0x216c3e08293055a 0x18fc3c489630112))) (q (q (w 0x1e1c3d38641085e 0xadc0dc85e50c36 0x1fec13e883886db 0x144e0dc8aaf06ee) (w 0xfb4464805110b9 0x6e42ef85ff0f1a 0x137c4a2885c8e8b 0x1fec05c88630e8a)) (q (w 0xdb40dc85e504fa 0xb5443882c910b2 0x21bc0fd881b0c26 0x6123a2c513055a) (w 0x184c39f8cb30976 0x273c433473f896e 0x217419484d3098e 0x218c1f885ff0e7e))))) (q (q (q (w 0x6e416a88710bca 0x219a39fc1c10ff6 0x17fc26984c700e6 0x7043fd81b907f2) (w 0x1d1439f88388f83 0xab41b6886f0bbe 0x184c43888590a26 0x206c0dc82d50592)) (q (w 0x6144ee436d83f6 0xfc42ff84bb10ce 0x1fec3e0885d10c6 0xdb44b385e70382) (w 0xddc156886f0bbe 0x33c50041858372 0xdb40e088ff0102 0x258c0fd881b15aa))) (q (w 0xa7442c81850f12 0xddc156886f0bbe 0x2a544ef45138372 0x1abc4338a43017e) (w 0xdb4289886b0e7f 0xa7442c86150526 0x258c1bb82ad10de 0x289c1850f12)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14499438098204019703812),(3,1139514072100053088),(5,140203907596463),(6,1327236),(9,37728980954609214362199486499327418611781169651718),(10,2353017036080757964170407656497157),(14,55012360503615404773580933),(17,13221798050),(18,22972247214594934089785348),(19,215421515808933400127878594564),(21,13208400238713586335751),(22,140754468339872),(23,8377088290750377728064530516992073),(24,9445732883617782431840),(25,140754468700347),(28,129661463554701342867070988),(30,812120101421584147896101838865),(32,9740205143287027277828),(33,1459208065542299652),(35,761199607497760901),(36,972870438983245957),(43,756688309946753156),(44,900803498022609028),(45,900812294115631236),(46,900812294652502148),(50,1153058409375408224),(51,1153024869438513289),(55,285879954698489965113258796356429416505147352338898950),(56,633902378027418668766843895904),(57,125906363687014),(58,1823983139865886726),(59,60452268320356318015447137),(62,1153025970829484201),(63,140204444033176),(65,106389641527147773028442129),(66,65289373781070560779034777),(67,11678236816),(70,99135754527523827993837585),(71,12986944728738600517649),(72,8032705742153564118512365650313222),(73,77380661380312223817539680),(76,110513200898211),(80,9445588753034463469719),(81,1044950023857815697),(84,15975105562108967944211),(88,572023679639806007),(91,1080952981279645808),(98,3813598950869927838478355311766448369784340505),(100,688312495490894232518423412759),(101,10256777044239291965458),(103,10604445847),(104,12215107735),(106,9445732883617312546912),(107,111225344837137533896089645),(109,1777828),(110,109961968525449),(111,812122821726034709945124069384),(113,14496899225),(114,7969813182946242404488),(119,17114734779),(120,846779545357148316),(121,12483518615),(126,1153061709050519675),(127,38388006967746290587639849),(131,76473302842716767254962348),(133,16711630906),(134,140204444623049),(136,7748752016770491319457928920629279),(137,945881095376874730880709836831),(138,103367511432038939214995487),(139,14093884494341919203351),(141,19608080549462806970989249523213377558),(142,9482747978851349479526),(143,1080933737074270303),(146,139100771770520),(147,4259615215970149929739173861203024712002945030),(153,314473344264638479902100349001),(155,20771662187728113116767417760855064605),(159,132503030735001),(160,95668317397088),(161,10805829728),(164,10805813344),(166,88520954880096),(167,10805780576),(168,10805715040),(169,5940563246247708852321),(171,10847144907794861588519),(172,124825206662251983023669283),(174,702645112874131484),(175,94019519832167),(178,15237474508084322050083),(179,107598678076773038303813667),(188,2531777676972782356027590781975811298388797604135690559538),(189,12617851029),(194,1693454076749357100),(198,131957435752551),(199,108203214796074094030086185),(201,257522661737771761182796259363),(202,108203030288100962167349295),(203,10846928735012546469922),(204,10847144907794660253730),(205,10847144912193109418018),(208,92919941062758),(209,8560190070743765426328),(210,96218610196582),(211,100616656707686),(213,100616522457190),(214,100617059360870),(215,819750800968704165),(216,783718705347706983),(217,819750800968704103),(218,819750800901554279),(220,11543707692),(223,103365435662469),(224,12282306713),(225,1532057),(227,14020088509751938736173),(231,8560050448709150900326),(238,2150123606636259107719760406921220),(239,103366643785891),(241,1052287420956796606389116428333),(242,812122821726079750340384202820),(243,136899466231870),(246,111225344864159680141041701),(247,8892308039558390743136),(251,8560284664479895593096),(252,1720444882952609847),(253,157),(255,71333670860272776936456353),(256,130857454600294),(257,127556637286502),(262,59488916131983744046680402108340305954),(266,131403519107230),(267,7010609527556194762855),(268,1153025970829336672),(269,16040960204),(274,742796666782232786991896141860),(276,132506520723552),(277,742796666782169733297973993489),(280,16711753830),(281,14811038588914364519153670),(283,11879686302),(284,1153060608600219836),(285,8560050448707942416408),(288,132507191836774),(292,77380624486803734090883175),(305,17114800329),(306,1472735358306844738),(307,12617851028),(308,1121528259952902167),(310,9445588750285617283224),(313,846806301352297991174099755081),(314,77380661380312774311665736),(320,11584834534455803985946),(323,11585001168741595570202),(327,111225787599528249327460393),(328,1067482317055287450),(338,1532061),(339,172884213936310199867178301471730220859479),(344,756693258285949060),(345,16979959977),(346,2072733),(349,14610105065593773359110),(351,314467903286725916983684456495),(353,132506520420454),(354,83566776254488),(357,14020088509751603503195),(358,8560320675133026279587),(360,113945870653127117714595881),(365,13134617770966043172905),(366,140200014897321),(367,140200014766233),(375,842273747444670617),(378,140753663123639),(386,1153054008375992480),(389,1459221259950268420),(390,9445881520549642297504),(391,1153054008375959705),(392,13873095527012557070377),(394,16711983206),(395,881448370989410184924271812644),(398,1026932878649893001),(401,179226167279687),(402,179227241021511),(403,3763523139640452431888),(404,1638599),(405,140753663123613),(411,115457101795693092269727831),(414,886403455877045606086963814441),(417,70126147119322284827148440),(419,1711436585126035516),(420,3501389870579092293152167917558535875079487492),(421,103366643867818),(423,1080961228892078239),(425,105015642693728),(426,783718705347731559),(427,77380144857966264442232928),(428,9187509982984530083992),(429,1135039063399366701),(430,14020088508100255383581),(431,1917132),(434,10268131356),(436,13134550210374026240036),(437,7221280614359363798183568682098724),(438,105015642783788),(439,128452353245149422426816524),(441,1085478023397187686),(442,9445818464106941358256),(443,103365637120044),(444,114857250531363011189645341),(445,125907840041101),(450,10604470301),(451,3166831053069703132748883200831401373210902534),(452,1783450743219552262),(453,1783483732595408962),(454,16980082784),(455,1765436344710070278),(456,1499305),(457,120960775782469),(458,12819325072),(461,108203325431499792375685158),(462,77077913267935373115048032),(464,140754468438189),(467,106389051217824415410790417),(470,12396644407632368042000),(471,1031427679231090716),(472,12396716473473078755344),(473,114912724066400),(475,132505178579040),(476,132505178546272),(477,114912455172192),(479,132505178087520),(480,941364485729419361),(481,1805968741356404742),(484,136903761780899),(489,1148550412104351927),(497,9445705857621770371168),(509,14564270176),(510,16711884896),(511,14563876960),(515,314470926117855854011290730555),(516,119310501748832),(517,314473646385435442613838135344),(520,15237560095721850101786),(529,14832738400),(530,16980353120),(531,14832345184),(534,1135028615823720545),(541,124826092412252982036176946),(542,1080963973643575321),(543,12913153249393756520478),(544,2555858464789129525730249875505156),(545,140202699120736),(546,14966571105),(547,17047478430),(548,9482770506747171700833),(551,7727912532637671866965966688362585),(555,945856314463810666059197759590),(559,122610379333728),(560,122610378874976),(561,122610110439520),(562,122609573568608),(563,1080963977402581104),(564,84122707066976),(565,72845971959028271455346784),(566,9445732885817342951520),(567,9445732885817342558304),(568,9445732885816805687392),(569,345768093395146105670699564469290959077405),(570,9445723876418527690848),(576,14647192232167689969698),(580,13134568226422339960868),(581,12616826920),(582,14130669884555758592073),(583,9445872504553489268901),(589,103366307266588),(590,103364562354204),(591,139099228020869),(596,131407277252710),(597,130857454583910),(598,130853226463334),(599,1841997538375368710),(600,2576175541247943418765349703090221),(601,9187550514281664790630),(602,130855172620390),(624,132506789388390),(625,136904835899494),(626,128108474212454),(627,128108473950310),(628,1837526928123854914),(629,132506789159014),(630,132506788896870),(631,136904835670118),(632,136904835407974),(633,128106594902118),(634,2535600817613114921330769142325289),(639,1417256),(641,886420382720331309042683936869),(644,8855486619451510816871),(645,16174686366),(646,9150666052577034305639),(649,824255500376154156),(650,9445818454209255964768),(651,1022575348745992497062811754541),(654,17047036030),(657,72844274606351017906864224),(664,9445818463007228428457),(673,1058473471150235812),(674,17114325136),(675,77380587593335379156336680),(677,1286297),(678,140754468872288),(679,1384601),(680,1117025214644813868),(681,15237474527328661594185),(682,1044961021390069924),(683,139104126632036),(684,38387305919409498479984711),(688,1532052),(693,1769972933713297474),(697,13503521126143666995246),(698,13134626772667739963428),(699,132507192090726),(701,140203907735654),(702,132507191599206),(704,140203773485158),(705,140203772993638),(706,7379517351144039718966),(707,76775645027645354099114086),(708,1144045712696524903),(710,77379443782593024921575520),(711,63477776521382655778766344296101273688),(712,9408924967162623950944),(714,314471832996706020120185929764),(715,594280436095893623252519297127),(716,13134644792563942072356),(719,1751958535203815490),(722,262470491963644309505084358662),(723,140203907596478),(727,824251101658415207),(730,140754468831419),(732,11611218068),(740,33615953909756118042083266279011795824522855317510),(746,3991994022093162792976291258303359534369996806),(750,12655015938598263078962),(765,1049464614775734312),(766,262473817026188621641226010630),(768,12819243169),(769,140754200338633),(773,38387859407304502142492745),(774,2576165636215918400335857599373350),(776,14020088509751536091181),(777,12819292304),(780,1139539363417735222),(787,37783433377474536360345636),(789,4464575984432985718806),(790,1085496715094859878),(795,1080925490132885575),(801,1720444884026638398),(802,14020097521899197530172),(803,2150123604822501389363800002658310),(809,1153054008375959712),(810,30529029805961730265759748),(811,15369281576),(814,141304358969440),(816,124828601462210120983126117),(818,17249067104),(819,2150123604822501335320604474130436),(820,9445818464106941120593),(822,141304224686176),(824,17249050720),(826,17249017952),(827,17248952416),(828,9445732879216514170973),(829,22972247214591635689095172),(830,15053106174029839482925),(831,513166913204812426953214344814984943747102),(832,14647012050793696116740),(833,2150175607069896720337866078683142),(834,1393934065102628239501694128520255545387679750),(835,14056963984600561680472),(836,1053963821054165046),(837,3547417),(838,125907571646627),(839,1193512181409873986),(840,1463728159052103746),(841,3252489),(842,100615582777446),(843,32039854976034099578814468),(844,16979886228),(845,15827531609519291531283),(846,132504641314912),(847,703177749821822151431014260755),(848,1080956827422597232),(849,15385134048311526514714),(850,819752450236145829),(851,15532708014096953131058),(852,3350807),(854,172884213936270579739705326940688266461192),(855,14020088513050473963580),(856,3547421),(857,3481929),(859,3481959),(860,3481969),(861,3186983),(863,3252519),(865,3350823),(867,3449129),(868,124828343131203855220138054),(869,3547433),(870,139104932995245),(871,141303956250720),(872,2535603292888877971567018068181004),(873,3547437),(874,13208332683068834390054),(876,3383607),(878,3449143),(879,8892375593001568485472),(880,3547447),(881,3252537),(882,3383611),(883,3416379),(885,3547451),(887,17114833116),(888,3187015),(890,107598678072269438676475945),(891,8892375589153277788256),(892,3813571725788089092477206226161504502144958470),(893,77380624374217591093444704),(894,8892393603552794452064),(895,21103948896836493291947468701408149563),(896,3252551),(897,309516143387856812470385877033),(898,109961364316249),(900,3449161),(901,3514697),(902,3514711),(903,1153061708514271334),(904,1384613),(905,1876116),(906,9445818454209255907424),(907,10872717379),(908,2495035998406254342881839294382118),(911,263409273004556988532299159350387844598478189591920646),(912,3383639),(914,3449175),(916,13909417055807807012958),(918,139648178249752),(919,109962035494984),(920,846786653983331405525145952278),(922,92369849450536),(923,15052975561944064507934),(926,1153025970493849752),(927,63142183910746242204566508953695387692),(928,3514721),(929,139648849444990),(931,125355198283876),(933,36574175471429483755839529),(934,3449189),(935,3121509),(938,140754602557597),(939,11678261344),(940,9445633789030669918345),(941,89070911914012),(944,11879653534),(945,10872717398),(946,1876121),(948,118757994471560),(949,76775644883490027472691228),(950,140754200338534),(954,100066430844982),(955,89070643478552),(958,15237560108917600305202),(959,15385134061507276718130),(960,138549337817212),(961,12550774917),(962,1327253),(965,3088753),(966,13872514559910437724247),(970,6715335505642343530632),(971,16711360608),(973,11678261401),(974,900803496478777433),(979,3383679),(980,100616656584806),(984,12684050460),(987,1080989263015518311),(989,5111481691046154321733883632517156),(991,125907571605606),(993,309521886412797393247043813426),(996,100616656593016),(997,900812292571865191),(998,7379517368187006689334),(1000,92362869375004),(1001,109962505429064),(1002,1384596),(1003,15369576550),(1005,140750240456873),(1006,106390084249003342296588320),(1007,2535603288355000472789116525183008),(1009,16980074658),(1010,1071984266945257574),(1011,8892402610752518905958),(1013,1153024871250657433),(1015,1876133),(1017,1121526064956604518),(1018,1080947481573720119),(1026,1153025969554194590),(1027,108203546837467422681276486),(1029,77380661200134151915905161),(1031,14020088509751603191853),(1042,309521583996820990261346017321),(1043,1080929888783286296),(1045,103367622220598019336364105),(1047,1148550411500175462),(1057,9445723876411010965585),(1058,125907236135076),(1060,578498801301793609075912408209317337104388),(1062,136350784569464),(1071,132502762291296),(1072,1417381),(1074,1062977070777540770),(1076,136904567357542),(1084,20771662187728113116753906963248128060),(1085,15705350341),(1087,972873187292512392),(1089,37178933551661625973080100),(1093,8892402629997260775520),(1096,16712081510),(1097,113643491687329514818117705),(1099,3542139693309100163076),(1101,140754199847014),(1103,12483231802),(1105,12214255644),(1108,13909408045309681426477),(1110,140754200109158),(1114,6752269525084749619228),(1115,16980459741),(1117,1085471975613341792),(1119,1085497267937640550),(1124,84122572750944),(1126,132502493880422),(1127,1825605051164074658084741137432582),(1128,10536566812),(1129,85769893765148),(1130,139099562639384),(1131,108205871442508969830916197),(1132,905316444572688532),(1133,100616388239512),(1134,130855306838118),(1135,141303955308640),(1136,136351723749416),(1137,1134999473396588599),(1139,110513200898150),(1140,136350449025144),(1142,314474553190503135473606025261),(1146,38388006967746293205008422),(1149,1148522370396700768),(1150,2039904),(1151,1085471975613513824),(1152,9408924949567954616472),(1153,140202699317407),(1158,1085496716101468262),(1159,427415755685924352191426747748844711288838),(1160,136903694557286),(1161,2576175538829464432596203228962822),(1168,12617810053),(1169,1044943977483362406),(1170,83571004678233),(1171,453135323713980694441245728841),(1172,900786452437868630),(1173,106389051204313617468227613),(1174,106389641527145573267013661),(1175,12618009843414642122777),(1176,131953946075248),(1177,103367843486943064869093398),(1178,12617810077),(1179,1139547610493296793),(1180,3121529),(1181,16712081561),(1182,14020088509751603200059),(1183,104465886863513),(1184,99135754568056224639819793),(1185,17181941996),(1186,7416365803294647746601),(1187,309521886228262383120697229360),(1188,309520072654889869058316320794),(1189,17114259622),(1190,140204444467383),(1192,140754200436905),(1193,9445818463007228108945),(1194,3383655),(1195,118757994471574),(1196,591770401612141241859758727209),(1198,309521885859327508242703425577),(1199,17181909145),(1200,9445854494551079190568),(1201,3416445),(1202,1080973869852729385),(1203,104465886945382),(1204,16643973223),(1205,100616253931622),(1206,1343641),(1207,990910678767403141),(1209,14966841441),(1211,138546787590263),(1212,17181909088),(1213,1139547061073256568),(1215,38386973832960382815485977),(1216,106390158035981836828803097),(1217,1139543212647850086),(1218,12618036868861905264713),(1219,16711876704),(1220,3449209),(1221,1139515171880231081),(1222,2474741204868184493689532695633970),(1223,136902620389448),(1224,140754468806885),(1225,1117002665797935145),(1226,140200014848102),(1227,2072724),(1228,2072729),(1229,314473646385435442063478226985),(1230,94568872845356),(1231,309517654397539374763851620377),(1232,3121521),(1233,2535603292888472296343975930331168),(1234,16712007833),(1236,127558718529700),(1239,500914421643819640010762882085025894088710),(1240,17181909141),(1241,1148550411500191846),(1242,1044931881915932808),(1243,2576168112700238546999185020272672),(1246,9445818464106941382825),(1248,129757741654118),(1249,756693258352721960),(1251,120960776175769),(1252,17181941980),(1253,102265454100538),(1257,15571132633),(1260,1417380),(1262,125907571646628),(1263,94568872706092),(1264,136904567234713),(1265,97318121373740),(1266,95119098560648),(1267,136350314561656),(1268,9445818460807668302000),(1269,2535603288355037357259617449910313),(1270,136902687793254),(1272,314474552637028746872188534829),(1273,2072740),(1274,1135009364772757533),(1275,12617851043),(1276,3416421),(1277,9150666049826107293801),(1278,1116958684258836505),(1279,50779570405772536815624232),(1282,9445872512800162021496),(1283,106389641527147772021833753),(1284,11208532100),(1285,92919806754840),(1287,140754603065527),(1288,140204713033911),(1289,16980582616),(1291,13134626775416653520932),(1292,2576128492272046993798200480104454),(1293,16712007881),(1294,106389051208817216625811481),(1295,17114259606),(1296,14020088509750529458235),(1297,14020097521898190503981),(1298,1153061708514443366),(1300,1026930674324283433),(1301,1085496718383431782),(1302,92367097880616),(1303,103365704179860),(1304,9445872512800631783544),(1305,14093884496543493054526),(1306,1032479775680835256241600561188),(1307,12550856854),(1308,16711753897),(1309,132506722279588),(1310,1080995318114664551),(1311,314474553190480612527532630071),(1312,1031445275444060308),(1313,15369314452),(1314,2072672),(1315,125907571892326),(1316,945881095376874730880709836847),(1317,140204713017532),(1318,140754468438112),(1319,111225861386506744800010320),(1320,756671264362012712),(1322,94905362591999278646181930),(1323,140204444623017),(1324,111225344855152483302244369),(1326,77380440014874240707928167),(1327,1080989268317249641),(1328,702628068296196121),(1331,633898146455026643036596387936),(1332,9335079422628931633304),(1333,17181941856),(1334,139654620708983),(1335,16980353241),(1336,127558718136453),(1338,17114833132),(1339,1343621),(1340,139104932995308),(1341,309521886523486867637536489532),(1343,1532068),(1345,12550856870),(1347,16712081637),(1348,126035128849273409461657641),(1351,1044961021121560709),(1353,128655344099495),(1354,104465886945443),(1355,139104932896870),(1356,2535603292889062664220725840674864),(1357,881448370989392170525762363428),(1359,139104932995241),(1361,15369470121),(1362,16980582632),(1363,2454463750953957205017653802631204),(1367,1540249),(1368,982944339723124794798035222532),(1370,2535588436701712380475322606780464),(1371,2535603292889062655211325952065584),(1372,17114800344),(1373,16712081577),(1375,314474552747727231760134938660),(1376,309517654655852345188011106340),(1377,11007139988),(1378,104465886994601),(1382,1144014369366286361),(1383,77380144830940816776732848),(1385,114852638899398225428971549),(1386,14020088509750864994333),(1387,2292174757820739162940200003551238),(1390,1459221259950268425),(1391,65289373713512167852130448),(1392,8560194570494699421849),(1393,13872496541113680330839),(1395,14093884498194169839678),(1401,111225344855152483302449200),(1402,1080989263283986477),(1404,7627067460855285444573468950200356),(1405,7140254967139149959708272107266117),(1406,905319193217540233),(1407,62870636635070971071570060),(1410,7969714099905478402181),(1411,824251651480608791),(1418,1384581),(1420,12214804599),(1421,14020097521899197399100),(1423,2535603294400330632711503864332348),(1428,13872496542763753201752),(1431,2535603294400404433201347169058904),(1432,15369183365),(1437,1117025214645706872),(1439,1080989263015518249),(1443,13208440776058035019814),(1444,1148550408412987552),(1446,1144046262788399278),(1447,111225344855152482161369129),(1448,309519165960682791220285775897),(1450,14020088508101597437981),(1451,12987512183940916641824),(1452,99136086609449551411879961),(1455,12617883811),(1456,277332120402588623616199491590),(1457,124825391300854247319855129),(1459,139654083829872),(1462,3763460089245669244944),(1463,14093884496544566927422),(1465,7220847340483807024486292795359268),(1466,309521885896220999688657412137),(1469,1212477),(1471,14093884482798926413883),(1472,136352059293736),(1474,12282282136),(1475,12282167335),(1477,881448370804924729788666847273),(1481,314470926117855854010082746416),(1484,107598678099292685909925924),(1485,14093884496544566927454),(1486,136350784594040),(1488,128656552034344),(1489,14093884494345543311407),(1490,14093884494344469569567),(1494,103369909616858211115786303),(1495,108207679151342560238952546),(1498,6715371517390891737128),(1502,15369281580),(1503,12683935772),(1504,115457101795695841719967806),(1507,402943173672859391269022351191967659212808),(1508,1876141),(1514,108203214814089044510162982),(1515,900812295525097609),(1516,2576175539736601708340871392886832),(1517,1697925786243924028),(1518,17114800360),(1519,900808995915759644),(1520,2535603292889062637183731960750121),(1522,1286292),(1523,107599010100150317097525289),(1524,140753663008928),(1525,2535603292889062664220725840838716),(1526,14093884496544365551703),(1529,14966767767),(1530,14056927951404959334448),(1531,2576175539736601717350269737992240),(1532,2576168112700828914875934930878544),(1538,136354811125880),(1540,2535593389368563859685794977898551),(1541,1135009372893569078),(1544,15237474524030059487254),(1547,102265454239802),(1548,140204713124056),(1551,2576168111189487141387865214869552),(1552,111225344864159682825420845),(1553,255046177048825342514161827862),(1554,1153024870042566801),(1555,16980418729),(1556,127558718398627),(1557,107599010140682713744089156),(1558,118757793144982),(1559,111225344864155832655675433),(1560,684603773108674584),(1561,140754200109225),(1562,21104030026474001351869939550796611632),(1564,16980582601),(1566,886400735498763035597200875593),(1570,14093884494345342271579),(1573,812120101569158104334538973254),(1574,881448370804924729788667109449),(1575,113643491687321268010688537),(1577,37783396461468940426248280),(1578,70125076996477583451422869),(1580,106389641527148872540430368),(1581,17114800281),(1582,16712081609),(1583,1116996069734285336),(1584,17114734767),(1585,140204444623080),(1587,900812295524974729),(1588,106390084249006641569308697),(1589,111225861386506744732852297),(1590,309521885859327511541238308905),(1591,1085495064887869604),(1592,99136972084698533870510148),(1593,140754200436965),(1594,14020088509751603519580),(1595,140754200338601),(1598,9445872508948784267318),(1601,60453338393663073563123860),(1602,106390158035981287140491293),(1604,138548398202997),(1606,940903345491570526069415706684),(1610,106390158035981287140098077),(1611,777463219196379063835288641562),(1612,15369470115),(1613,13872496543862459400233),(1614,9371783744745506840637),(1615,9335137999664684073129),(1616,38387453524891685003911241),(1618,1153060609002807484),(1619,2535603292888472296341775027798045),(1620,70125076996477583451422852),(1625,1044945625811288209),(1627,11437553315291882373142),(1629,13134824943146777763941),(1630,977366891315003420),(1632,132506520461478),(1633,38388006967746293205270566),(1634,16980517084),(1635,141303955308656),(1639,14093884491596093153335),(1640,141303955193942),(1642,141303955292272),(1643,131952738082928),(1644,103365435621509),(1646,14093884482798926389303),(1647,103365435695237),(1649,15369576617),(1650,8855468583059882942576),(1651,1607853793696514108),(1652,12617851013),(1653,4685981958111478079561),(1654,89070643617816),(1656,17181909193),(1657,16711983305),(1659,111225344864159682825412653),(1660,74958086829595815662329929),(1662,136345952133193),(1663,107598678076772488548261924),(1664,7969813187894178947217),(1668,139104932823228),(1669,945881095376780154737839562781),(1672,136355146989688),(1673,15237474524030059462678),(1674,1085496718383685796),(1676,819747499278778393),(1677,14093884496544902397999),(1679,309521885785355860172880551948),(1682,100066900877366),(1685,125906296545334),(1686,140754468577468),(1687,1148557009912176828),(1688,107599010140684363212816420),(1689,1080989268317118505),(1692,1026913081601368137),(1693,14093884498192760496190),(1694,1116976278525108265),(1695,1116992773347541033),(1697,16712007879),(1705,132506520723620),(1706,115154648961847801219424344),(1708,14094172729670302965847),(1709,2535603294400404433199147340464188),(1711,132506990715081),(1714,13134644787066249257001),(1715,132506722279625),(1716,16175112393),(1720,57430913249740346692411543),(1723,8449581673792694198408),(1731,106390158108042179981795401),(1733,38387674926352966432956457),(1734,103365435621462),(1735,72542928694232192385818678),(1736,1253437),(1738,1630311),(1740,886400735498763035597200678959),(1744,11073323048),(1745,11342749740),(1746,402938189067800919618494819228475361198084),(1747,107598678076772488548032553),(1748,743183009427292188),(1749,314474553374925539114781876260),(1752,2576175539736601690325920241811501),(1753,38388006967746293205008432),(1755,131956764614768),(1757,314473646680619381538012463166),(1758,136351053029496),(1759,8560113505701406736547),(1760,13134604257418583777347),(1761,12215050385),(1762,1134996176808091772),(1763,16979927203),(1764,12618144960201368461385),(1765,136354810986616),(1766,60451899362949148435030040),(1767,45943867127314020116799512),(1769,125354258497576),(1771,138548398227496),(1772,10805772439),(1773,972865490711093381),(1774,855784546259722390),(1775,1116958685198360647),(1779,103367511405016790553796627),(1780,6752210976091308605468),(1781,115459795042852448668024894),(1782,131952268189808),(1783,131952738017392),(1785,138549337956476),(1788,900812292034994279),(1789,108203214796076295335501894),(1792,1085496168627871949),(1793,16711983273),(1795,136350314700920),(1796,819740896840089625),(1797,14020097521898996146236),(1799,9187509983536232071320),(1803,13872496543862459392073),(1804,94905362591999278646140963),(1807,1148550404184391720),(1810,1116958684795838489),(1811,309519165702428374188352053273),(1813,104465886912675),(1814,1085493416090214536),(1815,14056905430107817541668),(1816,12282306708),(1818,756671263824740377),(1819,756688308402855976),(1821,20771662187728113116767417761861697565),(1822,107599010086637867270250537),(1826,107599010176718108034105380),(1829,1031427678962622488),(1831,77380144857964063338397841),(1833,14020088508101261893661),(1835,14056981990751726837801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2446910 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x258c289873f13c5 0x216430a81850f12 0xa4c156829d10de 0x1fea0c2c36d06ee) (w 0x97405c837784fa 0x61441c81b90a27 0x9640ad899c8e7f 0x9f40dc474584b6)) (q (w 0x277a3e0c1851072 0x38ec3e3c8c90032 0x218c0ad885b8bd2 0x1fec05c825d128a) (w 0x20e40fd881b0f82 0x6e42ef8293030a 0x21bc14e88590c2a 0x218a3e0c745055a))) (q (q (w 0xa4c0fd881b10b6 0x216430a81b90bbe 0x954156886f053a 0x137c3a2815b06ee) (w 0x61441c87c110ba 0x61441c85130372 0x1f1c3fd41858372 0x95443183f107d2)) (q (w 0x1d140c2873f02b6 0x6161b6826f0372 0x15ec285812d0ca1 0x22ec16f850a86db) (w 0xdde0a1850a85bf 0x1632050c0a105e1 0xb541698613088e 0x144e0a7840905e6)))) (q (q (q (w 0x19dc179837705e1 0xb7e16a82de86ef 0x215c13c87d51071 0x163605c81b9030a) (w 0x1cfe32589730c99 0x6e42c6827b0ff5 0xe220c2c18510ae 0x2e446c41b98d7e)) (q (w 0x109437b85148b1b 0x14443f44258cde 0x107c50e46f78172 0x10240a780e68e8b) (w 0x1f1e38882588f83 0x2b823fdc44d0b35 0xea42d0481b834a 0x20e647088868753))) (q (q (w 0x10ac318c66f0c61 0xfd41f9881290af 0x216e6ec8ddc90b3 0x217640b80b11011) (w 0x218e0588279108d 0x2372433c22f14b1 0xba3f3c1ab0fce 0x3864333402f87da)) (q (w 0x21ae14a861b192e 0x3662436c20b032d 0x103c22d420f841e 0x10ce2198c4490df) (w 0x20aa437c86f08b9 0x1a44185482b8bce 0xb244c5430b85f6 0x371c6d489f28d23))))) (q (q (q (q (w 0x24843ad4871836e 0x298453d487f9b52 0x22d60e088b50fee 0x9ec465c54f0fed) (w 0x20b414988b5103a 0x236643888350c2a 0x6120aecaaf02b9 0x207427f88b5052e)) (q (w 0x236430a81b702ba 0x5764168871106a 0x14bc31782af0309 0x27dc43f48b58a3e) (w 0x34ec414487f836e 0xaf446b881c91b3 0x1e9c4aa88d9056e 0x21fc14986af0f32))) (q (q (w 0x250437c48d98c2a 0xc8418180d71bf6 0x234c4148485074a 0xf9441187f708ee) (w 0x98c62d889b096e 0x20dc32f8bdd1572 0x1c243a686b911b2 0x1e7c3d0872112aa)) (q (w 0xa4c5df86af0f32 0x20cc41087b910fe 0x1854416852b0bc6 0x23f40ae8871106a) (w 0x65a06bc15d1066 0x105c132415d8372 0xf6c33f8325083a 0x18e42b3856d0ad2)))) (q (q (q (w 0x9963c387210c76 0xab40a7867105e5 0x4162288104864b 0x105e30a824f0efd) (w 0x1c7a228c7010711 0x1d82047c08f1a36 0x90c0c246398886 0x9e18380268487)) (q (w 0x1112183c52b15e5 0x1dc2222c94d1206 0x2d445df828f1512 0x19fe1d2852b0526) (w 0x2952255c5190955 0xb2a37cc24f057a 0x1e1c3d384150b1e 0x1e443a0878912c6))) (q (q (w 0x17640bc83da8597 0x1c845f684330c86 0xc20bcc4350f4e 0x10dc08a41418282) (w 0x10dc087845a822b 0x163e26c8892821f 0x17662f28d551445 0x190e2f385cb0e31)) (q (w 0x18e647d86390c9d 0x1c633283b900e1 0x268438cc5330b39 0x96a38fc4db1ca6) (w 0x26841a3477f8f0a 0x6d2438c533051e 0x28c03d809f136a 0x28e2e283750782)))))) (q (q (q (q (q (w 0x36c2153c52b054d 0x5d40c243c1845a 0x234e4bd89c082eb 0x18a246cc90f03e9) (w 0x23962f1860f0a6a 0x329a47bc5771a21 0x183c09a843507d6 0xaf414b89f091f3)) (q (w 0x25163d8825a9207 0x32646db80b704ad 0x253e1f2846e816f 0xcd2387c6630e1d) (w 0x1df219ac33b15ba 0x76c2b987670902 0x3864141863f1492 0x131c26c86e50f4e))) (q (q (w 0x177c58d8d5b0f32 0x93c14b85e50c2a 0x63a19dc3f3057a 0x175423e8a190ab2) (w 0xeac1cf84350872 0x63e2628569074a 0x50221cc7290bfd 0x8142cd41418772)) (q (w 0x29fc3ff42058b42 0x120614d8a8888fb 0x15322a9c5530e71 0x38041af454d8cda) (w 0x15ce2f488088ab3 0x13960c384e5151d 0x147c2998bbd092d 0x1ca638285fe8cdb)))) (q (q (q (w 0x1b7e1dc84eb0dbd 0x24021d4c22f0751 0x9ba3b3c2d5048e 0x17fc3c389550a06) (w 0x1d9c40884cd124a 0xb542f08573148a 0x203432c8a0f0ac6 0x12bc62584e88a07)) (q (w 0x8bc0378c85064e 0x166c2d087f70ace 0x200429782b518d6 0x13a652283a50f6a) (w 0x1d9e044861311ad 0xe940db85a10466 0x3164642813a8467 0xf0c50c85a50d6a))) (q (q (w 0x14843b3813b874a 0x2e8c27482330a5a 0x1c2c4aa87b51002 0x1e3c35c87910e82) (w 0x17fc3c387a7174a 0x203426985e107e6 0x205c52286910ffe 0x1cf2119c5730a06)) (q (w 0xbc2274c2470c26 0x1b8c13f4521855a 0xadc31f85710712 0x186c0db87b50a42) (w 0x272213fca45174a 0x22413f8983116e 0x2044123866f09d2 0x17fc3c387a70466))))) (q (q (q (q (w 0x15cc13083f309a6 0x205c522880d0bc2 0x8ce34887ff0a06 0x926337824906e5) (w 0x36ec3c382b70cc1 0x13342f085730bfe 0x2914406827f924a 0x1a443ff88170c36)) (q (w 0x8cc40182491022 0x13cc0e842498a06 0x9140298249034e 0x1cf20e8c2331006) (w 0x9fc40882470cde 0x186c0e8861312ce 0x29144068503102e 0x74661386910ffe))) (q (q (w 0x8ce1568e4b132d 0xab44cb8b5f19d9 0x9fe2978b4e8493 0x1e3c35c8249030a) (w 0x15cc52283a50b1e 0x17840e887f909be 0x13a64018233101a 0x140e4cb83cd1391)) (q (w 0x13a440885218cde 0x28cc088826489d3 0x1e4421c87a70e82 0x10d457188830f0e) (w 0x20442978809124a 0x292c31788170cde 0x17841968a451002 0x14b6209816b09aa)))) (q (q (q (w 0x1e9c5198d0b04c9 0x2b8c21c87870dca 0x186c4048925086a 0x28441a588170ffe) (w 0x14f428c851b1022 0x200445b82ad0a5a 0x13a41968573148a 0x13542f082b50fee)) (q (w 0x9240c281d10ff2 0x190408a82648697 0x15b42e48809124a 0x1c8419687b51002) (w 0x1e3c35c87870f4e 0x994508881684cb 0x16742eb83ab0ac6 0x1ae45cc8b8b04fe))) (q (q (w 0x15cc3c4878f13f2 0x178415a87f709d2 0x8b4522816b09aa 0x9240c281d10ff2) (w 0x9244928c9a8493 0x7443fc8573148a 0x18c440841d18a3e 0x746156834b03a2)) (q (w 0xd2c0e882ad0c65 0x744119880c83a3 0x8ce0b189f283a3 0x30820cdc19b1b49) (w 0x141c6e64249845a 0x291433586051136 0x7444098a9f1022 0x99403f881684cb))))))) (q (q (q (q (q (q (w 0x16ba132c1d11026 0x14221a5c25911b6 0x99424183ab8802 0x74440986070c0a) (w 0xf243c2871289d3 0x204c30381d11026 0xf26274880d03a2 0x29a2274c5dd07b5)) (q (w 0xf243668265150e 0x9ba1e4c1d11026 0xb5450884a98952 0xabe15783a08a0f) (w 0x342c115836b0275 0x1e9c36989f90e82 0x1dec3b887790dca 0x8b414a827f0ede))) (q (q (w 0x159c2b682af030a 0x10d43ff861b17f2 0x1fdc40481250e5a 0x1ed440088b5056a) (w 0x203425b83e50ff2 0xe941328a970466 0x141c40b84ef1006 0x22444088a130c0a)) (q (w 0x744409866b0792 0x282c34c4125948a 0x272209dcdc719da 0x1fe2119c2ad194a) (w 0x21743fe42658276 0xabe5228635024a 0xe8633588171026 0x1cfc40b43c98cb2)))) (q (q (q (w 0x18bc28c8a45055e 0xf241568d2d06be 0x1a9410e82f0855f 0x95c19484b5035e) (w 0x100409d83d10a12 0xabc4098a130c0a 0x18bc1af853d0a32 0x49415683c91a5a)) (q (w 0x1bbc1d089c88277 0x19ac42e8812835f 0xd7c2a0823914ea 0x4943fe82ad148a) (w 0x6bc21481af0276 0x4ee27b8342824b 0x95a0d7c79b05ed 0x21140c2421d8172))) (q (q (w 0x53c42f8184855f 0xb641a788fa8743 0xbfc25243c98102 0x49440a42fd85fa) (w 0x141e30b8bc085ff 0x17942b484c10871 0x15060cb84a68a5b 0x159e38086bf0646)) (q (w 0x22e20fec1fd0309 0x7840b045c987d2 0x253448c41e1833a 0x37b466b86988bbb) (w 0x18c648b86179b8e 0x1b743d68d3b11f9 0x23f2319c2bd11de 0xd6448285e311f2))))) (q (q (q (q (w 0x18cc65b8a390316 0x209c0f386310532 0x23bc13485f9057a 0xe220f3cdef1062) (w 0x1fa08dc2bb0236 0x79c663891912be 0x2a439583de83cf 0x2a612980eb015a)) (q (w 0xf84499842f0bb9 0x9bc6ac891886b3 0x1eb430b89171296 0x47c61187250316) (w 0x25e4190890506b2 0xfbc134889b18ee 0x20444778a391182 0x70403f8b671232))) (q (q (w 0xa643ef4269910a 0x20c44828135083e 0x19d408f81fb1c06 0x246430d826919aa) (w 0x204446083ef00fe 0x79c44281c11472 0x24c444f407f91de 0x96203fc5f900fe)) (q (w 0x1edc473411f99ae 0xacc48b41e794be 0x20c414a8299030a 0xb7431c42699bde) (w 0x2272159c66505aa 0x153c3fa42dd84d2 0x37b21acc07f122a 0x2661ac88850132)))) (q (q (q (w 0x5542ed86370419 0x1b0c039878712aa 0x356c45784190cfa 0x2bd46f788310c36) (w 0x19140db84ff030a 0x12dc2ff878912c6 0xfe42f2819f18aa 0x227413481c11022)) (q (w 0x185c48b89190d42 0x47c12a807f122a 0x26446082b31bda 0x3622eec359110a) (w 0x3ac07c803b0196 0xa242d281970c1a 0x17740898a4914aa 0x58435486c303aa))) (q (q (w 0x184457a867d00e6 0x1e9c34589630c8a 0x1e2420c84210dca 0x17fc6ad87870f26) (w 0x5540cf8c55096e 0x37b412a8917030a 0x186c30b84ff023e 0xacc13489190bca)) (q (w 0x2ac04c88c107f2 0x20c40db88af0fd2 0x2454350889d1bde 0x22140e0881100fe) (w 0x1ca01dc7d506b2 0x24540f3817f0b2e 0x265448c409980fe 0x2642ff85e50bce)))))) (q (q (q (q (q (w 0x26241fb827b110a 0x245c2ef8ad50f3e 0xec03f89150c2e 0x26644e8def1062) (w 0x32e3cd82e91035 0x285c460858d09e6 0x5fc4828af510f2 0x221412e85eb02c6)) (q (w 0x26440881c10172 0x107c56a879f0e9a 0x245c0c285df0c2a 0x245408f86170552) (w 0x22746f7883100fe 0x2a8a01dc2dd0076 0x24c401d407f853a 0x26628787e48077))) (q (q (w 0x2a0c51b829d0141 0x36dc56140f98592 0x61208fc2ab19ca 0x60c0c241978552) (w 0x5ce0b981848307 0x6120f3c2a30309 0x7a412642698a7e 0x1a60f48068849b)) (q (w 0x6120c4c1e90311 0x7a42ad423f847e 0xaa60f4855e8547 0x1aa16ec1e90ab9) (w 0x27940c2406b83d2 0x8de11b818486b3 0x61229fcbc90309 0x27640c2455b97d2)))) (q (q (q (w 0x157e2dc81848abb 0x6122aac5550309 0x150c0c245979b7a 0x16e636681848a87) (w 0x32322eeca2f0309 0x7a4083461783d2 0x18c65af8184820f 0x612319c7db0309)) (q (w 0x7a453444ff89fe 0x77e0ef81848c6f 0xd3a31cc7830309 0x7fc0c2434f83d2) (w 0x616430818483ff 0x320f4c1e90791 0x205a0efc63903be 0x60c00643c9959a))) (q (q (w 0x105a0c1c5dd04be 0x205212fc5e308ee 0x2224429841784ee 0x77e0f381de8bbb) (w 0x79e006878512dd 0x1fda31cc0b919d9 0x105c44446619c12 0x1a8628c873e8d23)) (q (w 0x2312352c1850ab9 0x13e468a46b58cd6 0x1b3601d884e8d87 0xc3650f8dd90619) (w 0x6be32d8c61035d 0xc32371c2771101 0x295c42586e30cb6 0x2f72371cc5b101a))))) (q (q (q (q (w 0x107c4ae46ef8b56 0x1a94348866101fa 0x1cb63528691052e 0x107c68987990c51) (w 0x3f42f18535052e 0x214c40c8321018e 0x1cb470f883b0ff2 0xf944488a57061a)) (q (w 0x1a94077889f1572 0x29d44bc85f90cb6 0x196c3aa8a870dc6 0x3be63185ab18b6) (w 0x142c2e1873f077d 0x3bc32682d90a8a 0x1cfc4bc40ef8cb6 0x196c63180ef0b46))) (q (q (w 0x3f632d873e81df 0x3f607e865b12f1 0x196c16a81af0619 0x196c13a81ae861b) (w 0x200a0d7c0fd01de 0x21dc0d7827584ee 0x6be08680ef061a 0x196c0d7810d12c1)) (q (w 0x3be07e86ef01de 0x231420f81fb1045 0x436211835e81fb 0x30f20d7c3b707c5) (w 0x4fc3f5430d8996 0x111c235413f85e6 0xf8e0a780850a16 0x11ae03c812b15bd)))) (q (q (q (w 0x4fc3f5824b0729 0x168e14b86a4827f 0x25e209fc29d027d 0x18dc1e445ab8d9e) (w 0x3bc2dc88551276 0x3bc48f8a87153e 0x8407881888b73 0x6dc14e8a7f04b6)) (q (w 0x24ec11986908cb7 0xf401346918ce6 0x308c3ae870b0672 0x2e140aa818b0daa) (w 0xfc1fa81b70b5e 0xafc013c32109ae 0x22cc47984350642 0x196c44f86910c6e))) (q (q (w 0x120c2dc893b0bf2 0x224435283f5036e 0x7ec41a42bf81ea 0x215c31b86608b5f) (w 0x1a9415f85af055a 0xafe0db84831276 0x231413b863710ed 0x24ec35286050a02)) (q (w 0xafc0db84830ce6 0xafc1198814857f 0x214a15fc6731276 0xafe33982bf12a2) (w 0x19cc3038a6f1989 0x155c53c42bf857e 0x2422280c2bf0b16 0xafc339850118e6)))))))) (q (q (q (q (q (q (q (w 0x14062ab862e857f 0x19cc30382bf07f9 0x155e63988bc857f 0x16be4c788f91171) (w 0x16be2d7829b0d49 0x210466f89f70e5d 0x288c3cf874d1aca 0x168c35282ab1122)) (q (w 0x16bc411832b113e 0x200c07788c70b56 0xafc2fc86731276 0x16be14d88f88657) (w 0x3174339832b0aad 0x107c30a89ea8657 0xbd441b889f193a 0x21541e486a503f6))) (q (q (w 0x17e44488abb08ee 0x24ec19582bf0ce6 0x25e40778a871216 0x54418240ef8ce6) (w 0x154c6344305872a 0x7ec416439587ea 0xafc2d58435072a 0x23ac1958a8701de)) (q (w 0x211a1cac891150e 0x3bc2d5898112a2 0x27c441443c98ce6 0xbe417b82ab056e) (w 0x91c0fd88188aa7 0xf2409881350aa6 0x58c53f889f0b46 0x1d343a08cff1aca)))) (q (q (q (w 0x17e4310879f0f46 0x178c07785ab0c1e 0x14d433988910656 0xf2615f83950d4a) (w 0x208441480270cc1 0x9c4a88818804f 0x20a421a8ca10ae2 0x224425e80ef1276)) (q (w 0x107c339832b072a 0x7ec15f85ab0792 0x168c14d82c4804f 0x11dc352860f16ea) (w 0x22442658a87101a 0x3bc15f8abb0ff2 0x9e195893b004e 0x227a077c4af0cf9))) (q (q (w 0x15dc43d42bf857a 0xedc567432b8922 0x2fc0b98742872b 0x5ce0cb825b0aba) (w 0x184a1dbc1770e85 0x61c1db43c9814a 0x5d60ba82ae876f 0x5ac29a829b1469)) (q (w 0x12461188822855f 0xbb47158b050311 0x96c12e869505ce 0x181c2fc87c90d4a) (w 0x154e267884085cf 0x14ac357874f062d 0x6043ad43178bc6 0x12ac3f9417182e2))))) (q (q (q (q (w 0x476434876d023a 0x350c08e8a390ed5 0x13f45ee8171004e 0x47433a8c76823b) (w 0x5c63d8887e823b 0x9c418818181ae 0xf1c2c3411d823a 0x111470443c79a86)) (q (w 0x11163fb811d1032 0x12ae2fc8cbd0c0d 0x1b1c3b9830712f1 0x20c426886a5045a) (w 0x13f608e8819004e 0x252c0858913106d 0x62c13b88a301f2 0x1fdc01f84fd037a))) (q (q (w 0x181427788230956 0x134411688210f72 0x1a940b580271062 0x37a2085c11d1032) (w 0x19fc12c825b0042 0x134413b88a30cea 0x47440c80271062 0x124624880d30216)) (q (w 0x197c41b891306c9 0x9c41888210f72 0x42c352811d1032 0x20da085c4910fee) (w 0x9c418865d1b16 0x1424302811d1032 0x120c116832d060e 0x1d343b985e309a2)))) (q (q (q (w 0x1a940b5810b0b32 0x9c418811d1032 0x12ae2f18d8a8923 0x197c2488cf11045) (w 0x206408584ab106e 0x9c41886a5023a 0x266c21a88288217 0x47440c822d0c1e)) (q (w 0x9c41886a50a66 0x124432f88368923 0x13f64bc84918cea 0xe9401f80df1051) (w 0x208c57987730e12 0x20b4248860509f6 0x14cc27e84c50216 0x47440c86a5045a))) (q (q (w 0x1fda27ec0271062 0x124430384fd197a 0x9c1e344918bf2 0xc521e3c86909c6) (w 0x42e085882d0922 0xc56085866b1069 0x206413b86371145 0x1db40858835023a)) (q (w 0xc544af87f70d4a 0x17e465e8444823b 0x25e408588351832 0xc544bc4445862a) (w 0x20d461c876a862b 0x111418a811d0216 0x5dc3ad410b804e 0x1c5208ecb3104ba)))))) (q (q (q (q (q (w 0xebc3fb43158cee 0xebe085883304fa 0x31d2222c7ef13e5 0x258c4fc8be70a6a) (w 0x13f615b88fe8923 0x183c2b1857d0c7e 0x35c451b45578bca 0x60a2aec29d0592)) (q (w 0x17945d141838172 0x161e43288be8afb 0x12140b681690cf5 0x9f43fb45ab890e) (w 0x5c412d88190172 0x1784511880f0526 0x16e629a810b1066 0xf8c31fc07b0ded))) (q (q (w 0x1fdc1f288310d2a 0x9f464d8da70026 0x18d441087b9036e 0x42c41985e10bca) (w 0x1e9436987990a6a 0x16e43cf89890e9a 0x4e3d88a6b106a 0x20621f1cbbf0939)) (q (w 0x4721d7c3af10fe 0x127613e87f70172 0x17fa32dc10b1066 0xfe426388311152) (w 0x27740cf88231982 0x1cc52180bf0eb6 0x5fc3fb827b103a 0x1ec432d88190a9e)))) (q (q (q (w 0x20d42ef83e3075e 0x196e085883314d6 0x72c1fc85051045 0x1d6c466819f0bb2) (w 0x177c1f180bf04aa 0x2074123887f0526 0x1976085883304f6 0x155c44583750551)) (q (w 0x285c27685578c5a 0x207432e825d02c6 0x1fdc418827b048e 0x14d42a7817101ae) (w 0x1e7c3a687990f4e 0x179432d882d0b72 0x20d41f1810b1066 0x4c12d45b994d6))) (q (q (w 0x9e43fb881d0172 0x20b42dc881904fa 0x20cc2f283e30cb6 0x157440f40138216) (w 0x9e448987f7103a 0x20cc41087b904fa 0x20622aec3e30216 0x606241855d0302)) (q (w 0x2ca41fc8ce31045 0x1fdc13d881d00e6 0x19143cf89890a9e 0x60441683af0526) (w 0xf8c33b88310a66 0x4c33888350bbe 0x20621d7c10b1066 0x60441683af093a))))) (q (q (q (q (w 0x19c433b88351062 0x4e08588330026 0xbdc108809d0499 0xb7c16a894b1192) (w 0x1fdc40e80b9029e 0x20cc0db827d04f2 0x20dc33283e30216 0xacc40e41818026)) (q (w 0x20642a787f704f6 0x20cc00988370302 0x1a1c40740138216 0x179c2ef85350976) (w 0x2fc166875a8303 0xb361238a4309f2 0x26240b184d315f1 0x1e7c63788230e9a))) (q (q (w 0x203c0d384ed06e6 0xb3441685350302 0x20d42ef817107c6 0x4c1fb887f055a) (w 0x42c419827b103a 0x1cc4c48b28834f 0x20c40e380d70f3e 0x9ec1fb881d034e)) (q (w 0x20d42ef817107c6 0x42c419887f055a 0x134c44940d78026 0x35e06b88ca82e3) (w 0x20b20d3c4d509e9 0x17a41f481a7023a 0x96c41a82931052 0x9f43fb80b9132e)))) (q (q (q (w 0xf8c00980d71032 0xcda009c10b1066 0xc141bb40d78c1e 0xb542d3410b8cee) (w 0xb360108188823b 0x2882182c2991279 0x15ec36643378532 0x231a1d7c4bb099a)) (q (w 0x13446b2830713da 0x21540138919045a 0x2bca183c6a50a3a 0x278446383e389ba) (w 0x1d3435c83071216 0x14cc5aa879f0f42 0x21540138919045a 0x247a183c6a50a3a))) (q (q (w 0x4a183c3071332 0x1e5c183849d8a96 0x2f45f28012860f 0x359411844f58026) (w 0x389c3cf88c70e9a 0x19ac48f829b16aa 0x215435280271232 0x3594277454b8a3a)) (q (w 0x389c3cf88c70e9a 0x9c48c829b16aa 0xab41e88d0889df 0x181c277891f0abb) (w 0x147442a854b0c0a 0x169e27a891d0d4a 0x2d422aec55d0c0d 0x247c2dcc5330536))))))) (q (q (q (q (q (q (w 0x181427d88c70aba 0x157601389190d4a 0xa6c5a88cf3118d 0x19ac48f862d8a66) (w 0x1a942d3890b0aba 0x13d448e80271232 0x246431686a48abb 0x123c12b45a7804e)) (q (w 0x247c156866b154a 0x18dc566448f8b4e 0x152c30284ef123e 0x13d42ae848f1216) (w 0x2474352851d10aa 0x237c4bc448f81a6 0x123e247891d09df 0x24742478307102d))) (q (q (w 0x5260a48012860f 0x2abc247c27d102d 0xc1c28e8855055a 0xc4414d82d08a97) (w 0x7ec009854b123e 0x215448584d502e6 0x4a0b9c3070a3a 0xedc0b942d1817a)) (q (w 0x215424780b904ba 0x7920b9c3070a3a 0x21c20f2c30107ce 0x14cc1f14307874a) (w 0x109c0094311845a 0x73610f81cc876f 0xf5c1f1c0b30025 0xc04213c413083e)))) (q (q (q (w 0x27e44b18c2b0c42 0x14ac3078c6b0ee2 0x242247c5e308ee 0x26bc19184530e02) (w 0x18f45b784330b36 0x1d0415381110942 0xa44aa87a70d72 0x1e643d087a3089e)) (q (w 0xbec21386211986 0x15a42f6860f0602 0x12e42f184770a56 0x1fec3104029891e) (w 0x1e9c3cf87730c7a 0xa424287490e9a 0x14ac23b85e30972 0xa62b485ed0c1e))) (q (q (w 0x1a92048cd91068d 0x1c2463842a78a66 0x51445c877301ce 0xc041898a4f0166) (w 0x109c226844b0026 0x63c2cd4433883e 0x1e643d089550d72 0x229c15384330122)) (q (w 0x13142b485ed0fb2 0xc4c45c418f90d2 0xa9c0488c6b084e 0x1eac3d789630d72) (w 0x23ac434818f1736 0x63e3078cd1108e 0x361c1e382311179 0x1e8c3d3874101ae))))) (q (q (q (q (w 0x24604881730f32 0x34408482ef01e5 0x16c03c809d012a 0x39c00d89a50682) (w 0x6e0598145185a 0x109c00d841f0025 0xa9c048401b8826 0x47a048c54f0036)) (q (w 0x6445ea4095804e 0x3dc07682c715a6 0x16941e186a30dda 0x116422a81110732) (w 0x1adc39c87ad007a 0x1c8439289630d66 0x10d430787230e4e 0x15c419083e70bde))) (q (q (w 0x26142658ca10ade 0x22bc366843507ce 0x230201ec0270fd2 0x21a4013803d13c2) (w 0x209c48280950026 0x17e4069818f0122 0x9c2a7801b02e6 0x3445eb896c807b)) (q (w 0xbb407380e105ce 0x2461188aaf0172 0x120c2a781730052 0x14240484029807a) (w 0x9c241854f134a 0x168c4ae86a4812b 0x25411881c3113e 0x6c01e80290d9a)))) (q (q (q (w 0x5cc30785f90a9e 0x10143cb895f004e 0xa609580d08037 0x2abc05c82ad1bad) (w 0x33ac479403d8036 0x181c3dd8090812b 0x245c1498405118a 0x120c0138aaf055a)) (q (w 0x8c460f88f28123 0x6dc0b5852f0122 0x8b40e1889f0c36 0x2abc15689170d4a) (w 0x2312048c0270bf2 0x1d944844095812a 0x2abc3cb82ad0122 0x6e0b9801b007a))) (q (q (w 0x38201ec9ff1081 0xee41ce409180ce 0x35e32b825c8167 0x3682070c3e90dfd) (w 0x1b32079c1631536 0x1f2c26c884b105e 0x2ae207bc84109a6 0x24a084c01b081a)) (q (w 0xefc2a282f70b5a 0x3a407740938cca 0xa1431481d701da 0x1854374879f0506) (w 0x47e28588ba81df 0x4a07bc32901ed 0xc4c0ba418f8556 0xb1e3eb884a82eb)))))) (q (q (q (q (q (w 0x2fb2173c3ed108d 0x1f2c07b81730406 0x1e646ad87a7096e 0x211c19483370bd2) (w 0x177c1ff8403083e 0x274a07bc3e50c2a 0x2624423878d096e 0x20f420f83370f3e)) (q (w 0x214c2ef818f053a 0xf4c36642ed855a 0xbb442584cd075e 0x211c47c878d02e6) (w 0x185409a89a3085e 0x262413d883b07ca 0x1fe420f83370f3e 0x63c14e883d01ee))) (q (q (w 0xab442985df0526 0x179c3e58d5a85db 0x1e1406b42ef8bbe 0x162c2fd89d2873b) (w 0x385c49c880e875f 0x177c1d7884b0a6a 0x211c2f483fb1082 0x214c14e883d05da)) (q (w 0x16421d7c197055a 0x33c12e844307a2 0x252c3ab83550126 0x118c5a443c3943e) (w 0x2e1e1823d0016 0x170c00085630a81 0x1b404682e90616 0xcd41cb83b108e2)))) (q (q (q (w 0x147c35e871b0de6 0x1844182856b0b3e 0x1e444aa89630e16 0x104c21087870f12) (w 0xbbc2ff842f081e 0x2c0b985d90266 0x19dc1d787cb0642 0x18542ef883f0b16)) (q (w 0xa7441e80f707ca 0x63c0cb82ad10a6 0x17a41fd88410526 0x613082ed108e) (w 0x177c0e384d90d0d 0x1b613d883a8017 0x17a400586cd0002 0xbb41fd88471082))) (q (q (w 0xa4c1f280f70ff2 0xa7441e8197031e 0x202a000c2ad10a6 0x2e44e180e700e2) (w 0x1c4059408d8ff2 0x212c1f881810dbe 0x198c114808d108e 0x20ec217811c80e3)) (q (w 0x2361f4827b18d2 0x1d9442581810e1d 0x1d041f4808d0ff2 0x40388ad50f46) (w 0xa7441e85df032e 0x211c0c782ad10a6 0x62c060862a80e3 0x9ec41d894b143e))))) (q (q (q (q (w 0x26ca046c841108e 0x31a447d40b380e2 0x6b41e9836d085e 0x1d0416a894b143e) (w 0x203c13d87a31076 0x15ec059884b0a6a 0x65c0c783f9011a 0x20f415688530bbe)) (q (w 0x1c44208663053a 0x134c3c68846811b 0xb7c068846881ef 0x262407b8a250886) (w 0x212c29a880f0f3e 0xa7441e81970166 0x198c15688530bbe 0x1fe405c80711082))) (q (q (w 0x104c17740b3811a 0x211c04983ed08ea 0x210433182931386 0x2cc2f387cb026e) (w 0x1c4420808d0ff2 0x18542ef818f0526 0xa7441e82ad10a6 0x115c1ce40718002)) (q (w 0x212c19d87a71076 0x38ec43c8799096e 0xfcc20f8ad508e6 0x65c0c785f90526) (w 0xab442986150bbe 0x5cc2f2829d107a 0x195c51d408d80e2 0x2104269884b096e)))) (q (q (q (w 0x212c32b88be8127 0x258c1828a230a3e 0xa4c04985ff0f12 0x214c2ef8197031e) (w 0x179414e883d055a 0x2102049c07102e6 0x210c19a40b385ce 0x1bcc42383210266)) (q (w 0x258c38586110b3e 0x106421087890f22 0x176417785ff0826 0x19dc05980930f96) (w 0xa4c41f8841011a 0x18542ef8197031e 0xa7441e82ad10a6 0x1c40b985e50002))) (q (q (w 0x97405c8e36811b 0x12ec23b8abf02c6 0xa4c114884b0302 0x214c14e883d032e) (w 0x2340388173055a 0x1c4c12a8d528127 0x212c528818081ef 0x214c0cb809301ee)) (q (w 0x23414e883d055a 0x7dc21683b88127 0x8c00c83d7069a 0x115c3c2825d0312) (w 0x212c51187990f4e 0x65c0c780f50526 0x20f415688530c2a 0x5cc2f28001053a))))))))) (q (q (q (q (q (q (q (q (w 0x24c04684eb00e2 0x1d94523813a81ef 0xee436f8030823b 0x10bc42380b10cee) (w 0x1e6415e87a715ce 0x212c07b8a231076 0x65c1498093023a 0xa7441e82ad10a6)) (q (w 0x1c40b985e50002 0x9ec3fc4071811a 0x2ad2049c765011b 0x1d421083a3045e) (w 0x3b435e86c10ad6 0x252470c85070332 0x15f415e8113196e 0x1b6429987bd107e))) (q (q (w 0x71c3cc87a70dca 0x3de12785eb0bbe 0x344423878d03d1 0x262406080f702e6) (w 0x13342ef81c70f3e 0x1b34425829d107a 0xa4c156885300e2 0x65c41d8093031e)) (q (w 0x3dc528846881ef 0x1fe405c85eb14f6 0xa4c049884b04f6 0x20ec14e883d0c2a) (w 0xab442980710d9a 0x93c049884b0876 0x1e6430a883b0bd6 0x177c14e883d038e)))) (q (q (q (w 0x214c03886cd032e 0x32ec4254093855a 0x1fe405c876504ba 0x3de2ef8b2907e2) (w 0xb1a08ec63f0d29 0x4743fc83f115c6 0xe2207bc84701ee 0x2f641608567045e)) (q (w 0x14cc476857d0ad2 0x71c3cc87a712aa 0x4ce26085e70bbe 0x1d3400080f70125) (w 0x20f40e3879f1312 0x1b340cb85df053a 0x6156885300e2 0x17fa049cb510ff1))) (q (q (w 0x210426c80b3145a 0x71c3cf89890002 0x20f42ef80710d9a 0xab40cb829d10a6) (w 0x28fc21a88fc8003 0x24c4bc40718a66 0x1b340b98c5b0cbe 0x2d4447e4093804e)) (q (w 0x24c31a801b0ff2 0x14cc15580130526 0x9c36682ad10a6 0x24e00088510d4a) (w 0x82c11782c10371 0x5a403888ed10da 0x189c2f188f51b66 0x1ef46ca8e0f1096))))) (q (q (q (q (w 0x9c36682310c2a 0x98c0b988470167 0x227c04988410212 0xa4c156829d10a6) (w 0x600088510d4a 0x14cc429866b0c5d 0x24e01386cd0a3e 0xf1c301803d1499)) (q (w 0x5cc33580270d9a 0x26dc31b8bb481ef 0x10d409a83eb0826 0x2abc3fc8a4d1392) (w 0xad4009861b0002 0x19ac42385ef0d4a 0x3de0b9800101ee 0x181c4a383a507f9))) (q (q (w 0x210401386cd1096 0x37e41908c34826f 0x17bc4208137078e 0x2abc04988470166) (w 0x1a9414b861b0002 0x9c36680f710a6 0x248439a40b382e6 0x4ee0008c990cae)) (q (w 0x1ae44208d3915e5 0x382c6d987a10462 0x2cc33a813b1096 0x5cc07b8853052e) (w 0x1a9404980270d9a 0x185409b40938002 0x197c13186a5052e 0xa8a059c0930276)))) (q (q (q (w 0x214c53a8d2f0d42 0x197c09d83fd0166 0x1a9401380011572 0x5541c340938126) (w 0x4c39a8135083e 0x20fc05580bd017e 0x1e94358825b0f7a 0x5cc42982971c16)) (q (w 0x1fe432f866b0cea 0x1b341178227155e 0x24c09d884b0002 0x96a049c0270d4a) (w 0x227c04989b10002 0x3c439a40938bf2 0x96c1528259017e 0x4a049c0930002))) (q (q (w 0x9c36640b3926a 0x21aa078c851017b 0x75c32340f783b6 0x121a09bc283192e) (w 0x212a09dc4790a4e 0x1a020f4c4bb0992 0x176c1298251002a 0x82e14e82f283ef)) (q (w 0x9ec42382b310f9 0x8a61f883f704fa 0x27dc14c8133032d 0x9ec41d87c510e6) (w 0x5541f883f904fa 0xeb41a8843e8267 0x2dbc38e87330232 0x25543d385671736)))))) (q (q (q (q (q (w 0x188c11782270f32 0x14cc14d8bd917d6 0x9842b4860f09fe 0x9f40fdc1fb0026) (w 0xfc41fc83f70bbe 0x5560aa84c10bce 0x228c6928a7f0265 0x55413e827b1076)) (q (w 0xfc413d887c8267 0xc8c08c845082ab 0x1e9c2508b9b16de 0x1e64001847f12aa) (w 0x188c0fd822f044e 0x65c29983c117b2 0x183c2b4877f0526 0xe26085e70bbe))) (q (q (w 0xc0fdc22902e5 0x5541f883f907ee 0xc09981fa8007 0x4ce05f87628007) (w 0x1c120fdc3b306bd 0x28ac2ac422981a6 0x259451484c90652 0x376c34a4253896e)) (q (w 0x8fc54981fc84c7 0xa7408542b386b2 0xad63eb82008217 0xb1e44080b111d5) (w 0x220408ec4030239 0x137c45e84c904f2 0xb7e13e84d5101a 0x9f46b387651021)))) (q (q (q (w 0x94c25b84db05be 0x132c6fc88c085bf 0x135c48342e9836e 0xbb669980271186) (w 0x7d40f88063119d 0xc1614b889e85df 0xbb419ac0271675 0xcac100433b85be)) (q (w 0x12dc01389930676 0x2452195c2df05da 0xf1c19dc8c309ba 0xb7c176832b05d2) (w 0xcac25b8a1a8657 0x1b4c15e88d886a3 0x1e643d2889f0dca 0xa6c2de86290522))) (q (q (w 0x90c2bb853502d6 0x178c4f48d110446 0x108c094812f0c1e 0xc4009891b0826) (w 0x1a7421285150df6 0xfec33b86df0772 0x4a63f688b102e6 0xd4433782ad1461)) (q (w 0x234c483429185be 0xb7c148891509a2 0x241a148c3510656 0xd6648a84d10fae) (w 0xdb61a882df0656 0x13d21cecb3b1381 0xebe2f1829711f2 0x4c1d782a5113d))))) (q (q (q (q (w 0x241c2f185510b5e 0x204c1ce88f11236 0xa440b9832b06da 0x2342152c35105be) (w 0x178c2d78013075e 0xcac1b6839d120e 0x23c40b982911236 0x16921d7c35105be)) (q (w 0x4e420a841b0a22 0x116c22a810f1a22 0x158c2e08397076a 0x1eb43208d1b17da) (w 0x22c439087250e72 0xfac21a860f0fda 0x1ce463484f4821f 0xed42e0856302f2))) (q (q (w 0xc7c5158d1106c2 0x178c458832d07b6 0xfac21a839d120e 0x23c41d78243021e) (w 0xcac0b984b714da 0x204c1b682911236 0x43e152835105be 0x43c09cc1970305)) (q (w 0x60e2b0889e82f3 0x2e448388871206 0x43c4788765023a 0x246c0bc81730656) (w 0x43e1a882df0522 0xc4c48a84d1120d 0x14437d834d0cee 0x12dc34a80790776)))) (q (q (q (w 0xd440a7832b07f6 0x241a0bcc10f05be 0xb7c48a84d10eca 0x4a4483429186a2) (w 0x5e444382911ace 0x43c16f8351096e 0x9dc44341298656 0xb7c0948d3e82f3)) (q (w 0x1ec5a6429186a2 0x644f380570fca 0xc4c3df89c1069a 0x6dc48a84d1120e) (w 0xfec1a882df096e 0xa44094832b021e 0xb4c096827080af 0x19dc36f86fb0062))) (q (q (w 0x43c1fd829100ae 0x291c1a140578656 0xee448a84d1120e 0x43c1fd812900ae) (w 0xd4419584b7036e 0x2cec6af405785be 0x13144838915021f 0xcac1a88057097e)) (q (w 0xd4c1bb405785be 0x279a094c6770ca6 0x301453f429182c2 0xa466028290854b) (w 0x15a16fc5270a2d 0x97218fc3590e1e 0x534073432b8b2e 0xcaa028c40900a2))))))) (q (q (q (q (q (q (w 0xc7c176414d8172 0x6ec0f8431f897e 0x764128816702b2 0x7f20acc16b08f6) (w 0x1cfa0ddc197047e 0x7660b9857b0cc6 0x23aa0fec3e911d5 0x70416342518bd2)) (q (w 0xcae0b78746858f 0xd460df80b904ae 0x1efa00dcc5b0035 0x245419d84c5180a) (w 0x43c4c989b28677 0x3da02bc0570676 0x239437c80130842 0x1ba414981970556))) (q (q (w 0x3de12782bd0f3e 0x28613780a104e1 0x43e4588027115d 0xaae40980271021) (w 0xcee3f680270fd1 0xd4e46180271181 0xbb21acc3ff138d 0xec4fd42ed9452)) (q (w 0x55e103815686c3 0x28c20d1c1c10345 0x18040ff4207804e 0x1f614e807c83ff) (w 0x6ea1b6c2470df9 0x14940f141bb9b46 0xe7601d846683c7 0xcf2012c0110049)))) (q (q (q (w 0x10240a0433d8bda 0x92626882488283 0x1a5a13fc4d104fd 0x48423542fb85f6) (w 0x5c62f08170875f 0xb7a186c5f30619 0x177c58f42df8c3a 0x760e0801c8763)) (q (w 0x20921d9c5e90961 0x177c2ec43b589b6 0x2a606180a88787 0x3821e3c22d0e3d) (w 0x13141e040e18bd2 0xf4e2ef8e3a8783 0x356a1fcc5ed1869 0x9c52e43fd8bbe))) (q (q (w 0x10362f08878880b 0x41a20ac5e50871 0xa5448741078542 0x106e01585d48543) (w 0xd22212c3ed0c19 0x17cc0624349852a 0x46e2fb811a818b 0x1c2077c29701dd)) (q (w 0xa5409b4071852e 0xbbe14a82ee826f 0x5ca213c65f02e5 0x198c0b9442d8cb2) (w 0x10e632481728867 0x5ca21dc57b02e5 0x15fc0b9443f8af2 0xb5616a81728897))))) (q (q (q (q (w 0x5ca167c2cf02e5 0xb5c0b9444d8b06 0xb6616c817285af 0x5ca227c58102e5) (w 0x110c0b944518cca 0x114e32881728887 0x5ca22cc64d02e5 0x192c0b9445b8c9e)) (q (w 0x111e31a844682e7 0xb82231c6350b11 0x18d422442e18c6a 0xa7e14f80128893) (w 0x4a215c42b0025 0x51c0094145828a 0x2ee05d8012828f 0x1a2009c13d0025))) (q (q (w 0x3d4035406981ea 0x3d607a815280d7 0x5ca09ec44b08b1 0x3120a9c45912e6) (w 0xc8439089551bf6 0x119e15e88ec818b 0x114a234c44f11b9 0x3044383446b8ac6)) (q (w 0x11fe168894488e7 0xeda243c1c716aa 0xf5a247c413055e 0xce2250c3e3076e) (w 0x28aa19cc32107de 0x13ac1ab44b18652 0x12fe2758e4e86af 0x81a26bc2ad18bd)))) (q (q (q (w 0x2d82103c66f055a 0xfcc20a8d1b074e 0x1e443a087870f4e 0xdba1d3c5e51126) (w 0x14dc20e80630606 0x1076491800c86df 0x1162182c3051235 0x10ec219850b05b2)) (q (w 0x136e0c780b289b3 0x227c478897f0555 0xf8c641825689bb 0x232284c12f0282) (w 0x34643fe451784f2 0x4094451d8a2e 0xd32292c27d1076 0x11621a6c3b909d6))) (q (q (w 0x200c1d9852785aa 0x202412e8019069a 0xf141e6800d0796 0x1ffc30a895d0fce) (w 0x1fe4406829b05ea 0x19dc29288150ffa 0xedc209854d0a2e 0x16cc27e81368a83)) (q (w 0x28ac56084890606 0x6b419482ed1186 0x645c2822b069a 0x1b94369874d04ba) (w 0xf141e6800d0796 0x1f9c3cc87a50f3e 0x227c30a895d0c52 0x5ac13b88870216)))))) (q (q (q (q (q (w 0x214415585e30536 0x246c45887ed120e 0x15342c583b70a82 0x1444013851f0826) (w 0xd3613485190a76 0xd7a1e5c18f0251 0x116a1a6c37d069a 0x145c292453b85aa)) (q (w 0x15061ff80308a4b 0x183c483895d0d29 0x16dc2a08443066a 0x22ec08f82430496) (w 0x1534013891b0826 0x19dc1878293029e 0xb5416984468487 0x184c1df85410486))) (q (q (w 0x19dc01388870486 0xebc0684243829e 0x255c2db83b905ee 0x53c33b83ff0062) (w 0x142428543af84c2 0x63c1bb82f9047a 0x2fcc4ab4509829e 0x90c13083af08be)) (q (w 0x9c428834d029e 0x12443c48c9a8487 0xff21d7c4d50bbe 0x47a1fec5e50c1e) (w 0x111c0184491927e 0xb4c1df83ff0a83 0x12442a2c2d50c26 0x1502248c677029e)))) (q (q (q (w 0xb5430982d3077e 0x255a169c677029e 0x53c018812d825a 0x21dc26f83fc8a83) (w 0xf9422f840908a6 0x47c2d485b70a82 0xa6c33b84131176 0x117e2a688890742)) (q (w 0x2b7c26f83e507f9 0x4bc095814110ee 0x19dc040807905b2 0x1e62a68889029e) (w 0x255a0a0c3ff0699 0x1e40a7814101a2 0x22241d0829b08be 0x9e424888a30a9a))) (q (q (w 0x1e6209834d0486 0x142c2db83ff0a81 0x53c33b800105f2 0x38c03cc34d00f2) (w 0x36ac406414187fe 0x112c2294243902a 0xb5417b88ff08c2 0x131c1fe434d8cee)) (q (w 0x117e5ed85fe87fb 0x162248c60f165d 0x152e2e281d3077e 0x1e2248c5df0921) (w 0x19dc4de4551962a 0x21a2acc5050772 0x21a2aec2d905ae 0x1d5c0528031025e))))) (q (q (q (q (w 0x7842d881c511fe 0x340b7854b02c2 0x9a41be83b700d6 0x19dc2ac85510a36) (w 0x1e603c8141048e 0x4be0a4818f05f1 0xdf41af83c500f1 0x222203cc37d0436)) (q (w 0x23fa0a0c85304f2 0x150422341c58792 0x19dc0a784090062 0x9e4440421b8772) (w 0xdf615e813684d3 0xaf41a48309026d 0x246c29288148613 0xf162a68349804e))) (q (q (w 0x53c04282d3023d 0x214c13c888907fe 0x15341e280271236 0x142c223834c810b) (w 0xee42048031025a 0x53c13c8889010a 0x9c48d8853078a 0x10e2042c6770a9a)) (q (w 0x1e401885c3088e 0xb4e0b78dbe825b 0x5ee149817b16f5 0x96a1a6c3911111) (w 0x28cc47543c585a2 0x27dc6f943c98f4e 0x114417b4541853a 0x10cc22c455185aa)))) (q (q (q (w 0x113412645618876 0x9362b0845905ee 0x1e0437a8b311211 0x1ae4715806f074e) (w 0xb043d389f90e82 0x1e243c8878f056e 0x1fc444980e10f0e 0xfcc2f2861b1166)) (q (w 0x10d40e0885309be 0x23140c788f31912 0x2e408e825b04ba 0x246a070c01b1236) (w 0xe9e2f082c18036 0x137e125843305ed 0xf7402084310d1d 0x122413f8363074a))) (q (q (w 0x27e435c81bd0dea 0x1e243c787210d96 0x14bc57187870f26 0x6c48d897709aa) (w 0x39c0b583e5074e 0x2d459880451212 0x23cc0608781001e 0x9bc138818b0356)) (q (w 0x8b404480d31166 0x52c16a84df122e 0x1060e088530d2a 0x124c16e844f0401) (w 0x241c26788c2808b 0xe1a05aca5f06c2 0x80615c82bb1562 0x21ca15dc39906dd)))))))) (q (q (q (q (q (q (w 0x1e0216ec889052e 0x95a1b1cb15152a 0x15742b0436f87c6 0x1d04088808e870f) (w 0x23e3c387a70f22 0xbdc3b0844308b5 0x53c33b80308223 0x17fc209894e8733)) (q (w 0x5f60be832a874f 0x284a195c3911095 0x19ac4e4899707a2 0xf7605f86988723) (w 0x27dc0be89210e8d 0x2d4451c88bc8863 0x23f40138af5120a 0xa4c0c7801b101a))) (q (q (w 0x1a941c889090862 0x15a421386068863 0x100411884c50b3a 0x1e8435c8311117a) (w 0x212c1168af516aa 0x9c48286a50862 0x23f427a83911212 0x10c60a88c248723)) (q (w 0x124e1c8827b120d 0x2202050c2d50141 0xe44483827d0656 0x11ae217846a8657) (w 0xe1a195c4930655 0x124e21d85c5077e 0x159e52f88e71095 0x15a4594878b0e31)))) (q (q (q (w 0x159a2b8c5df0982 0xe4448387b7167e 0x11c403c85c28acf 0x114c221811e8aef) (w 0x10e423845798866 0xe041bf85c30af7 0x212c57f801d00d6 0x220412583bf04f2)) (q (w 0x241c16a855d05b2 0x53c1d084330722 0x9e449f888086ff 0x47c12383a19096) (w 0x15f61c889071176 0x15741bf824b025d 0x142a1bfc4330afa 0x51417982f905b2))) (q (q (w 0xbba0a2c433031e 0x1b5c0e9823502c6 0x4dc03a84b70a72 0x75c07680e90f1a) (w 0xa14475804f03b6 0x93c2ad884b0506 0x2240a5824b04f2 0xadc16a855d1102)) (q (w 0x18542c588ab0fc2 0x1b4c3cc86e50532 0x2b543cf89890f4a 0x4fc44c85df028a) (w 0xcac406837f0866 0x2d5a027c391120e 0x112c475845307d2 0x107c17b81310f36))))) (q (q (q (q (w 0x51456a87a30e82 0x10cc09f88990bbe 0x241c195880d06fe 0x142a03ac04f0722) (w 0x13c03a82470742 0xcac4068391120e 0x22040f48694809f 0xe4448380b10f1a)) (q (w 0x2624475832b101a 0x241c2ef8ad30f3e 0xffc56f40758722 0x4c420489568263) (w 0x8f43cd824b048e 0x9a2098c32b101a 0x63c03a8131019a 0xe4448382f30526))) (q (q (w 0x212c125850b009e 0x203411e879b048e 0x2abc40641318656 0x4c4175814b8656) (w 0x74e201863e8263 0xe44483878d1452 0x1d4475832b101a 0x2b4c3cf89891096)) (q (w 0xb1c1c889070bbe 0x22ec0a58293031e 0x20341c889070262 0x1e6203ac04f0656) (w 0x183c2ef8ad50792 0xadc1c88907009e 0x2262027c4f500ea 0xcac406804f0386)))) (q (q (q (w 0xffc0148956809f 0x13c0a7807504c2 0x11d2014c32b101a 0x1514440412d825a) (w 0x53c33b80750052 0xa6195880d009e 0x53c20480910f81 0x1d604e8c66809f)) (q (w 0x1d1c3098e2b04b9 0x39c45e80510096 0x17fc47583e507da 0x20340a782510ace) (w 0x71c3cf89890656 0x241c2ef829d1132 0x65c01489050722 0x9e46e9404b84b6))) (q (q (w 0xe44483804b1102 0x12e195880d0172 0x212c1a880cb0b19 0x17fc59484b7167e) (w 0x24142ef858f117a 0x2034128804b0052 0x7f41c889070656 0x1460258391120e)) (q (w 0xa4c0cb829d0c2d 0x65c5aa818e8123 0x1443c489630296 0xa601489050096) (w 0x12e0c48021132d 0x212c4cc827d1019 0x2424156825902fa 0xa61c889070052)))))) (q (q (q (q (q (w 0xce01981070b69 0x1162028c5630a4d 0xb6411b40cb859e 0x1162083c2f905e6) (w 0x114424941318aba 0x4420a5c24709da 0x1e4533417d85aa 0x70e1dc84eb06ae)) (q (w 0x7a616a8ac50ead 0x5f20fec4430a75 0x12fc1c3417d83d2 0x154c36642358866) (w 0x205211bc02905da 0xf8c12d423d948a 0x94618f80288497 0x204a134c001155d))) (q (q (w 0x1d43ca42c789de 0x4bc02782f31906 0x63c0a483e304ae 0xdc419f831c809f) (w 0xf8c25084751192 0xbae1db814907fe 0x13c2778d3f10a1 0xbbe228818f0142)) (q (w 0x2142105c2cf0415 0x65c050431f84ee 0x122418083588657 0x14d40b589f9091e) (w 0xbdc16c80d0867f 0x3460a784510446 0x255a126c55d0499 0xd460a783ff1b86)))) (q (q (q (w 0x6f41a881910499 0xd419f86c501a2 0x255c05c825101ce 0x21440b5845104c2) (w 0x204c1ff814f0052 0x39c57e8074806b 0x2e410880cd04ba 0xb5417b826f12ae)) (q (w 0x53c1ff8035110e 0x13bc48d84511026 0xa7414540358d4a 0xa34221838481a3) (w 0x646228829d08b6 0xd3c221843b08a5 0x6b43ab82f7019e 0xb54138826f08a2))) (q (q (w 0x93423b8c6c849b 0x221c07c889f0c2a 0xa6c01a80d3063e 0x13bc428891b0d4a) (w 0xd6228802905de 0x1574126c3bf0259 0xa2e0a7845105b2 0x65c228814f020d)) (q (w 0xa3613c87f8820f 0x1162177c035020e 0x142c145431f889e 0x9e401a428b85b2) (w 0x29ec1f280e486a3 0x1574285809d0d9a 0xbcc17c861505b2 0x82c000829b107a))))) (w 0xd443fc814f009e 0x17ac13084510052 0x72c2ef006a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12684951592),(1,4612231016111619645465),(2,14499438098204019703812),(3,1139514072100053088),(5,309521584181328967794074017837),(6,1327236),(9,10805829660),(10,2353017036080757964170407656497157),(13,2039961),(14,6235711149777324449925),(17,13221798050),(18,2804229396312858165257),(19,2040049),(20,1867876),(21,13208400238713586335751),(22,140754468339872),(23,1022593785491989468757877252169),(24,9445732883617782431840),(25,1153060605647085613),(26,9298185926232087920736),(28,129661463554701342867070988),(29,16107511920),(30,60452489658759507140681768),(32,623977093801350236118639714349),(33,1459208065542299652),(34,41875550220003123156133446979966255149),(35,761199607497760901),(36,972870438983245957),(37,9335079414382124613677),(39,9445552713240717033500),(40,140749770309743),(43,1117018609723187241),(44,900803498022609028),(45,900812294115631236),(46,900812294652502148),(50,1153058409375408224),(51,1153024869438513289),(52,648595870769848349),(53,918811848412078109),(54,819747499278663705),(55,285879954698489965113258796356429416505147352338898950),(56,5050634465862456438689542881861677),(57,125906363687014),(58,900817243528798345),(59,60452268320356318015447137),(60,132507057758304),(62,140750240571561),(63,15369461929),(65,106389641527147773028442129),(66,1085489017506463840),(67,11678236816),(70,756688308402577448),(71,282116494073912607924158114082611096969015573237743622),(72,14020552420646538084444),(73,16711483432),(74,76169705905376451808256097),(76,5030631864863970130859459412779110),(80,140750106321022),(81,42540184515161371762390037945014607969),(84,292180448849430019954954149907),(88,572023679639806007),(89,12617809948),(90,1117024664285675625),(91,1080989817268019312),(93,10000310300),(94,16711024680),(98,37726416121183493647139591631675482705072136667161),(100,688312495490894232518423412759),(101,140753461796990),(103,10604445847),(104,12752216234),(106,9445732883617312546912),(107,15369142312),(109,1777828),(110,109961968525449),(111,812122821726034709945124069384),(112,5111620352420698027772043959164973),(113,14496899225),(114,623990694770223223457494523928),(119,4683326652150563412945874348159305780490797062),(120,92367030714408),(121,881463180441403448221525360680),(122,5940563244048148340765),(123,69788303468597726130049116585318203396),(124,17181401271),(126,1135017063770464328),(127,38388006967746290587639849),(130,5760444516520078581784709383225356),(131,84121096028204),(132,16711753881),(133,16174768224),(134,15705284704),(135,8053981251),(136,9445588742587961819232),(137,945881095376874730880709836831),(138,103367511445549738097106975),(139,14093884494341919203351),(141,4415679593490701402746927489742404079704997894),(142,110513200767078),(143,1085471974405382240),(146,16979787800),(147,4259615215970149929739173861203024712002945030),(148,132503769112672),(150,5192893610923432146831932904423520),(151,140749300301852),(152,140753461444734),(153,10872856662),(155,3501383071578177821898116451357111458084290566),(156,1253420),(157,107598678072269438676475940),(158,1153054008510111870),(159,140753663123609),(160,1135007172930797689),(161,10805829728),(162,132501419835420),(163,10805714972),(164,10805313564),(165,1085460427385389152),(166,136349710483500),(167,10805780576),(168,10805715040),(169,140753461297249),(170,100063679029273),(171,1324114368425951271),(172,562205626884212886227178048445708845260835),(174,133711428365661822900557185030),(175,94019519832167),(178,15237474508084322050083),(179,107598678076773038303813667),(184,13872496543862459473993),(185,140753462083710),(186,125907571597356),(188,1116992771199410201),(189,1384509),(190,1153022121263218784),(192,37783396438949292283486253),(193,9933094970),(194,1351724),(196,8412471993069535789101),(198,131957435752551),(199,1548316),(200,855786741994094621),(201,257522661737771761182796259363),(202,108203030288100962167349295),(203,1548332),(204,10847144907794660253730),(205,1814694741419613348008145838254556868258111653805836861444),(208,92919941062758),(209,1044945076995088553),(210,96218610196582),(211,309521584181274924597673041961),(213,100616522457190),(214,100617059360870),(215,9445818452010501144672),(216,783718705347706983),(217,819750800968704103),(218,819750800901554279),(220,1328587180855132166),(221,93469830905900),(223,103365435662469),(224,12282306713),(225,77380144857955267244769376),(226,4888575752851245575363181589626976),(227,14020088509751938736173),(230,72241877803954047448023176),(231,8560050448709150900326),(232,1139511321240215576),(233,13490135185),(236,132499607699553),(238,2150123606636259107719760406921220),(239,1531948),(240,1058442131042238627),(241,128453054316014660380745773),(242,99139185734528023141212233),(243,120960776216738),(244,824251651346907232),(246,111225344864159680141041701),(247,8892308039558390743136),(251,4426855830208592658374957438035529091747356678),(252,1720444882952609847),(253,128656887849056),(254,1153022120592130144),(255,8707723493684836311084),(256,212522434451436936734087828373704863760043704976457732),(257,127556637286502),(258,13577312604388730732591),(259,16980516984),(261,140750039023742),(262,59488916131983744046680402108340305954),(263,108203214755541699262930991),(266,131403519107230),(267,7010609527556194762855),(268,1153025970829336672),(269,1085478021383577696),(270,12617810073),(274,742796666782232786991896141860),(276,109959283679257),(277,742796666782169733297973993489),(280,16711753830),(281,17181942001),(282,8892402610752048840806),(283,1080989268317634665),(284,1153060608600219836),(285,8560050448707942416408),(286,83571205996568),(287,11879653420),(288,132507191836774),(289,41875306632986642379430920005454430232),(292,13577312605488040747049),(293,12617719836),(294,5192893610922804889970636141764704),(296,1117018059967373353),(297,109959283810345),(303,126035128912324906508050487),(305,7969817686545534066790),(306,139098421788696),(307,12617851028),(308,11275542568),(310,9445588750285617283224),(313,846806301352297991174099755081),(314,900803493190098985),(319,13577312600538829135913),(320,11584834534455803985946),(323,11585001168741595570202),(325,8892303526061145047136),(326,756688308402577432),(327,111225787599528249327460393),(328,9150616478344234958968),(335,12685107228),(336,52174774864004437486456014873999548422),(337,8855504637150434525229),(338,136354811306104),(339,8389533805),(340,9298226494919463764013),(341,83570937692184),(343,1032479775533247787902085439517),(344,756693258285949060),(345,579412764762029850150329974828),(346,130857454837862),(349,128452095013248739093880861),(351,837739357732855863),(352,138548733771896),(353,132506520420454),(354,83566776254488),(355,684616420646715416),(357,7646782895129944053456180968382552),(358,8412471993069535928365),(359,12819325054),(360,1220636),(361,1044935730676441251),(362,12819292286),(363,12819226750),(364,12819095678),(365,13134617770966043172905),(366,9297996782739957137453),(367,124825649640847370432765997),(368,7047494005754975993983),(371,756671263825010728),(372,1080973868778971177),(373,1153046859200856092),(374,125357748199465),(378,140753663123639),(381,3911115109379162546180),(382,13208400238713586081830),(383,10201563160),(386,9298276008119836844077),(387,2535581006340987691637493727600681),(388,234974297260150668012528830949812091011995997386702854),(389,3911160153072286081028),(390,108202919603130170765549609),(391,1153054008375959705),(392,111225787599524400567001129),(394,1085488469965480032),(395,309521886228262393015429308452),(398,1026932878649893001),(399,1153050709974827110),(401,179226167279687),(402,139100972851296),(403,3763523139640452431888),(404,1638599),(405,140749770309676),(410,132507057823864),(411,14020088509750529450013),(412,812120101642940573180854738952),(413,8053981191),(414,108203546837467420802080809),(415,1032488238788761857152216571945),(417,70126147119322284827148440),(419,1711436585126035516),(420,9298244473028988600416),(421,846777346535129191),(422,138549807513654),(423,1080961228623568941),(425,109959216758856),(426,783718705347731559),(428,120959433646176),(429,1135039063399366701),(430,14020088508100255383581),(431,1917132),(432,1117024664284954729),(433,1135011571984310396),(434,10268131356),(436,13134550210374026240036),(437,7221280614359363798183568682098724),(438,1085497266058633312),(439,103365100118044),(441,1085478023397187686),(442,9445818464106941358256),(443,132503903371360),(444,114857250531363011189645341),(445,125907840041101),(446,28683385896014485334305478462007980086843393835014),(452,1783450743219552262),(453,1783483732595408962),(454,16980082784),(455,1765436344710070278),(457,120960775782469),(458,77380144830940816575168608),(460,8892330561406495826016),(461,108203325431499792375685158),(462,131953610391664),(467,62478908648443319794244443924100546653),(468,111225344855152481691607057),(469,75264487757630118777127015),(470,12396644407632368042000),(471,309521584181274926798575345705),(472,309521886523464344141237518396),(473,314474553374916524219818278957),(474,37783396483973741738827817),(475,14831845404),(476,132505178546272),(477,114912455172192),(479,132505178087520),(480,314474553190503135473471692841),(481,314474553374925539116661047341),(482,1540124),(483,309521583996848018455240450077),(485,132503432855580),(489,2535603294400404379152103252656157),(494,16979886213),(497,10268876828),(508,2576175538829722858174211936452656),(509,14564270176),(510,314474553374925534168858828860),(511,14563876960),(514,9445854487402106789991),(515,314470926117855854011290730555),(516,119310501748832),(517,314473646385435442613838135344),(518,2535603294400404365641304639086652),(520,15237560095721850101786),(522,314473646680619379888812179544),(523,1134990677303025705),(525,487303957775044286251988678992109318160400),(526,1044943977483108454),(529,14832738400),(530,314473344264638476052802822182),(531,17249017982),(533,16980353052),(534,17249050750),(536,1153024870042443872),(537,17248952446),(540,131406606360702),(541,132507191197798),(542,1080963973643575321),(543,132507192090750),(544,2555858464789129525730249875505156),(545,122606217838688),(546,2072805),(547,14966571135),(548,9482761497348355907681),(549,132507191599230),(550,131403384602726),(552,17248010336),(553,1153052361390276734),(555,945856314463810666059197759590),(556,140753461821566),(557,140752388079742),(559,2535600817613557674722533804015676),(560,122610378874976),(561,1076488965479981159),(562,122609573568608),(563,314474553190503135473404665901),(564,1058455874735947878),(565,1153025966668111967),(566,9445732885817342951520),(567,9445732885817342558304),(568,9445732885816805687392),(569,12138421519646854815766),(570,9445723876418527690848),(574,90170154500120),(575,475164),(576,126035128849273408454991901),(579,14020088509751939047469),(580,13134568226422339960868),(581,12616826920),(582,14130669884555758592073),(584,314474553374993096960436306008),(589,103366307266588),(590,1253404),(591,139099228020869),(592,972885281919991836),(596,1076488416798367846),(597,38388006967746293204885545),(598,130853226463334),(599,1841997538375368710),(600,1085496718383448166),(601,9187550514281664790630),(602,130855172620390),(619,1139547053219971096),(620,132503030448230),(621,1343516),(622,5030498141344095585445346103713830),(623,1085471974539534462),(624,132506789388390),(625,136904835899494),(626,125907571351654),(627,128108473950310),(628,2474746160557239895515883312300082),(630,132506788896870),(631,16711139424),(632,136904835407974),(633,128106594902118),(634,28),(638,1085464278897262655),(639,360488),(640,1153060605445144676),(641,2097405),(643,14093884494345543704638),(644,9445818425618731892764),(645,16174686366),(646,9150666052577034305639),(649,9445638292630767083616),(650,9445818454209255964768),(651,92369178271799),(654,100066833662073),(656,2072817),(657,72844274606351017906864224),(658,8892087331836406792217),(659,140753461764222),(662,314473646680619381538012512344),(664,9445818463007228428457),(671,1876012),(672,1135009921777180796),(673,1058473471150161964),(675,77380587593335379156336680),(677,348489191548201957477277798388732271820896),(678,16980516960),(679,1384601),(680,824255499570495584),(682,1044961021389996076),(683,2341844771407024755256916165288185030826147774525170516013),(684,1085498365570261088),(686,12818972798),(687,11342610476),(688,132503902863462),(693,1769972933713297474),(696,314474553374970576212446281773),(697,83571004858392),(698,13134626772667739963428),(699,633898146676396574720172228704),(700,8892402604703191384160),(701,633897541549340921010334974048),(706,7379517351144039718966),(707,8892393620598781395046),(710,110512261300377),(711,113643491687329515422097481),(714,314471832996706020120185929764),(716,13134644792563942072356),(721,8389107771),(722,262470491963644309505084358662),(725,484581366492113012503547160489685007089670),(727,314474553190431069082333978649),(732,37783101264007119117721625),(740,900786452437868616),(750,1135007172931027068),(765,1049464614775734312),(766,262473817026188621641226010630),(773,38387859407304502142492745),(777,12819292304),(779,940903345491358851937516093485),(780,1139539363417735222),(787,37783433377474536360345636),(789,4464575984432985718806),(792,12617801772),(793,140750240423980),(796,10872856600),(801,37178933560668825362038822),(802,14020097521899197530172),(810,30529029805961730265759748),(811,15369281576),(819,2150123604822501335320604474130436),(820,9445818464106941120593),(822,1031432075196899437),(824,17249050720),(826,17249017952),(827,17248952416),(828,9445732879216514170973),(830,15053106174029839482925),(832,14647012050793696116740),(833,2150175607069896720337866078683142),(834,1393934065102628239501694128520255545387679750),(836,1053963821054165046),(837,3547417),(838,125907571646627),(841,3252489),(845,15827531609519291531283),(847,703177749821822151431014260755),(850,44),(851,15532708014096953131058),(852,3350807),(854,172884213936270579739705326940688266461192),(855,14020088513050473963580),(856,3547421),(857,3481929),(858,1157562006854664264),(859,3481959),(860,3481969),(861,3186983),(863,3252519),(865,1085496718181867684),(868,124828343131203855220138054),(869,3547433),(870,16107044904),(872,2535603292888877971567018068181004),(873,3547437),(876,3383607),(878,3449143),(879,1085478021920243808),(880,3547447),(882,3383611),(883,3416379),(885,3547451),(888,3187015),(890,107598678072269438676475945),(892,11585127268431583174698),(897,309516143387856812470385877033),(898,109961364316249),(900,3449161),(901,3514697),(902,3514711),(904,1384613),(905,1876116),(907,10872717379),(908,111225787599531549472981037),(912,3383639),(916,113646406426018297976619112),(919,109962035494984),(920,846786653983331405525145952278),(922,92369849450536),(923,15052975561944064507934),(928,3514721),(930,106390084249003342497554457),(933,36574175471429483755839529),(934,3449189),(935,3121509),(939,11678261344),(940,9445633789030669918345),(944,11879653534),(945,10872717398),(946,1876121),(948,118757994471560),(954,100066430844982),(955,89070643478552),(958,15237560108917600305202),(960,138549337817212),(966,13872514559910437724247),(971,16711360608),(973,11678261401),(974,900803496478777433),(979,3383679),(980,100616656584806),(991,125907571605606),(993,309521886412797393247043813426),(995,1540265),(997,900812292571865191),(998,7379517368187006689334),(1000,92362869375004),(1001,109962505429064),(1002,1384596),(1003,15369576550),(1006,106390084249003342296588320),(1009,16980074658),(1015,1876133),(1026,1153025969554194590),(1027,108203546837467422681276486),(1031,14020088509751603191853),(1045,12618117938603402911817),(1052,136347495350312),(1060,578498801301793609075912408209317337104388),(1062,136350784569464),(1068,1116976276981882953),(1069,7010587002959645909144),(1073,756674564507574327),(1075,111225344855152483302219793),(1077,3501389877225516240667385718849260093448437764),(1079,12986944727089064575008),(1080,309519165813086324480763338793),(1085,15705350341),(1089,37178933551661625973080100),(1097,113643491687329514818117705),(1099,3542139693309100163076),(1101,140754199847014),(1103,12483231802),(1105,12214255644),(1110,140754200109158),(1117,1085471975613341792),(1124,84122572750944),(1126,132502493880422),(1130,139099562639384),(1131,108205871442508969830916197),(1136,136351723749416),(1137,1134999473396588599),(1139,110513200898150),(1140,136350449025144),(1147,9150670559475464601702),(1150,2039904),(1151,1085471975613513824),(1153,314474552637028746871987167277),(1158,1085496716101468262),(1160,136903694557286),(1161,2576175538829464432596203228962822),(1170,83571004678233),(1171,453135323713980694441245728841),(1172,900786452437868630),(1173,106389051204313617468227613),(1174,106389641527145573267013661),(1175,12618009843414642122777),(1179,1139547610493296793),(1183,104465886863513),(1184,99135754568056224639819793),(1185,17181941996),(1187,309521886228262383120697229360),(1188,309520072654889869058316320794),(1193,9445818463007228108945),(1194,3383655),(1195,118757994471574),(1196,591770401612141241859758727209),(1198,309521885859327508242703425577),(1201,3416445),(1202,1080973869852729385),(1203,104465886945382),(1204,16643973223),(1205,100616253931622),(1206,1343641),(1215,38386973832960382815485977),(1216,106390158035981836828803097),(1219,16711876704),(1220,3449209),(1222,2474741204868184493689532695633970),(1223,136902620389448),(1224,140754468806885),(1227,2072724),(1228,2072729),(1229,314473646385435442063478226985),(1231,309517654397539374763851620377),(1233,2535603292888472296343975930331168),(1236,127558718529700),(1239,500914421643819640010762882085025894088710),(1243,2576168112700238546999185020272672),(1252,17181941980),(1253,102265454100538),(1257,15571132633),(1267,136350314561656),(1269,2535603288355037357259617449910313),(1273,2072740),(1274,1135009364772757533),(1275,12617851043),(1276,3416421),(1278,1116958684258836505),(1282,9445872512800162021496),(1283,106389641527147772021833753),(1284,11208532100),(1285,92919806754840),(1291,13134626775416653520932),(1297,14020097521898190503981),(1305,14093884496543493054526),(1308,16711753897),(1310,1080995318114664551),(1311,314474553190480612527532630071),(1312,1031445275444060308),(1314,2072672),(1316,945881095376874730880709836847),(1318,140754468438112),(1320,756671264362012712),(1322,94905362591999278646181930),(1333,17181941856),(1336,127558718136453),(1339,1343621),(1341,309521886523486867637536489532),(1343,1532068),(1345,12550856870),(1356,2535603292889062664220725840674864),(1363,2454463750953957205017653802631204),(1367,1540249),(1370,2535588436701712380475322606780464),(1371,2535603292889062655211325952065584),(1376,309517654655852345188011106340),(1385,114852638899398225428971549),(1386,14020088509750864994333),(1387,2292174757820739162940200003551238),(1393,13872496541113680330839),(1395,14093884498194169839678),(1405,7140254967139149959708272107266117),(1407,62870636635070971071570060),(1411,824251651480608791),(1418,1384581),(1420,12214804599),(1428,13872496542763753201752),(1432,15369183365),(1443,13208440776058035019814),(1448,309519165960682791220285775897),(1450,14020088508101597437981),(1452,99136086609449551411879961),(1457,124825391300854247319855129),(1462,3763460089245669244944),(1463,14093884496544566927422),(1465,7220847340483807024486292795359268),(1466,309521885896220999688657412137),(1471,14093884482798926413883),(1472,136352059293736),(1474,12282282136),(1475,12282167335),(1477,881448370804924729788666847273),(1481,314470926117855854010082746416),(1484,107598678099292685909925924),(1485,14093884496544566927454),(1486,136350784594040),(1488,128656552034344),(1489,14093884494345543311407),(1490,14093884494344469569567),(1494,103369909616858211115786303),(1495,108207679151342560238952546),(1507,402943173672859391269022351191967659212808),(1519,900808995915759644),(1520,2535603292889062637183731960750121),(1525,2535603292889062664220725840838716),(1530,14056927951404959334448),(1531,2576175539736601717350269737992240),(1532,2576168112700828914875934930878544),(1538,136354811125880),(1540,2535593389368563859685794977898551),(1541,1135009372893569078),(1544,15237474524030059487254),(1547,102265454239802),(1551,2576168111189487141387865214869552),(1555,16980418729),(1556,127558718398627),(1559,111225344864155832655675433),(1560,684603773108674584),(1561,140754200109225),(1574,881448370804924729788667109449),(1575,113643491687321268010688537),(1577,37783396461468940426248280),(1580,106389641527148872540430368),(1588,106390084249006641569308697),(1589,111225861386506744732852297),(1591,1085495064887869604),(1595,140754200338601),(1598,9445872508948784267318),(1610,106390158035981287140098077),(1611,777463219196379063835288641562),(1612,15369470115),(1613,13872496543862459400233),(1615,9335137999664684073129),(1620,70125076996477583451422852),(1625,1044945625811288209),(1627,11437553315291882373142),(1632,132506520461478),(1634,16980517084),(1639,14093884491596093153335),(1640,141303955193942),(1644,103365435621509),(1646,14093884482798926389303),(1649,15369576617),(1651,1607853793696514108),(1652,12617851013),(1653,4685981958111478079561),(1659,111225344864159682825412653),(1660,74958086829595815662329929),(1662,136345952133193),(1664,7969813187894178947217),(1669,945881095376780154737839562781),(1679,309521885785355860172880551948),(1682,100066900877366),(1685,125906296545334),(1686,140754468577468),(1688,107599010140684363212816420),(1694,1116976278525108265),(1714,13134644787066249257001),(1716,16175112393),(1723,8449581673792694198408),(1733,38387674926352966432956457),(1734,103365435621462),(1735,72542928694232192385818678),(1738,1630311),(1745,11342749740),(1747,107598678076772488548032553),(1753,38388006967746293205008432),(1755,131956764614768),(1757,314473646680619381538012463166),(1760,13134604257418583777347),(1762,1134996176808091772),(1763,16979927203),(1764,12618144960201368461385),(1765,136354810986616),(1767,45943867127314020116799512),(1775,1116958685198360647),(1779,103367511405016790553796627),(1781,115459795042852448668024894),(1782,131952268189808),(1795,136350314700920),(1799,9187509983536232071320),(1804,94905362591999278646140963),(1810,1116958684795838489),(1811,309519165702428374188352053273),(1813,104465886912675),(1814,1085493416090214536),(1815,14056905430107817541668),(1816,12282306708),(1818,756671263824740377),(1822,107599010086637867270250537),(1826,107599010176718108034105380),(1833,14020088508101261893661),(1835,14056981990751726837801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2446910 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4da177c8e30069 0x394177435183b6 0xbbe225852681cb 0xcac3fe43578eae) (w 0x41e0728451020e 0x18403186671291 0x347c2ed847908f6 0xa2c442822d062e)) (q (w 0x1f1443a804f07fe 0xb5416e88731816 0x178422882b7059e 0x5ac01a853501ca) (w 0xbaa027c029020e 0x189c18f428b88a2 0x82c23a8c0b0d12 0xa6c0a7845107fe))) (q (q (w 0x16741cb85630a4e 0x8b42408771051e 0x5ac26a853508a2 0x110c2d683988417) (w 0xffc45d811f0af2 0x2e446442dd910a 0x8440668087013a 0xb7417b826f04e2)) (q (w 0xa4027828b0416 0x41c072803508a2 0x16b4238404f829e 0x33608f85790886) (w 0x20ec16a800105e5 0x394228814f009e 0x17c1998848809f 0x1b443d081bd00c2)))) (q (q (q (w 0x18540e383b50d8a 0x1ffc0c58481034e 0x3e4137818f0526 0x1784228822d0142) (w 0xb540b584d50a6a 0x19e44ae411f8ae6 0x110c229843b0b5a 0xd5c22882f70a16)) (q (w 0x3e414987ff0c2a 0xb5408f88110142 0xa402787f90ffa 0x41c072803508a2) (w 0x2741ff8768809f 0xd3c1378211010e 0xb540a782f70b16 0x214066409d88a2))) (q (q (w 0xb5417b809d122e 0x13c11e8889029e 0x13e22880e5020e 0x276027827d0069) (w 0x20ec066c0010141 0xd4228809d04f6 0x9f44294035809e 0x27613d8888809f)) (q (w 0x396402814f058d 0x114416a81e91009 0x47e1ff8d00820f 0x1574163820b82a2) (w 0x39401a8443020e 0x396221803508a2 0x10c2083c4ef11e1 0x157401a8451032e))))) (q (q (q (q (w 0x6d4004806a8517 0x2940e484f30846 0x14c659800988ea 0xf941f788c30776) (w 0x68442640a582a2 0x1c8c1f041b5895a 0x17dc0da825f0642 0x10bc01481b71072)) (q (w 0x6dc41c80c71186 0x62c36d826a858f 0x14c0da81c904be 0x4bc5ce80a5058e) (w 0x20e406385f7049e 0x227c145810709de 0xb3c2ae82d70872 0xa40db8451056e))) (q (q (w 0x39422180350ec2 0x41e2258558814b 0x69622681a50959 0x26320dac32109d1) (w 0x6dc41c88c307de 0xe0c0f0835e84bf 0x1341a08069001a 0x2132034c1c90396)) (q (w 0x41c1ad8069033a 0x93c0d28b9d04be 0x18cc14e889f0c2a 0x1194277883911e2) (w 0x5243ab815108c2 0x114405282f105ee 0x1d8401485e3036e 0x1a607280350886)))) (q (q (q (w 0x1d8403481e90aa1 0x204a034c0350886 0x6dc27788e1023e 0x2962ae8151006a) (w 0x3bc141842106a1 0x185436d86dd0dce 0x41e5ce81c881cb 0x75c0ab80e90371)) (q (w 0x41a08fc283050a 0x3132083c471013e 0x230c2348477097a 0x55c1fd80d482af) (w 0x1e6428886e5026e 0x3bc314835f0e9a 0x62c08384130846 0x65c29a80e504d6))) (q (q (w 0x17dc2188293025e 0x93c05288f1018e 0x1d8404481510c2a 0xb3c16c855d113e) (w 0x22c42f18451056e 0x1a427788390fda 0x29601a81b70052 0x1a406ac45108b5)) (q (w 0x6847034069814a 0xb643b0812e814b 0x200a072c451006a 0x8ea077c7050016) (w 0xfec1dd80530012 0x1ffc0778a0b065a 0x2c640a887610416 0x14e13d8c0a8013)))))) (q (q (q (q (q (w 0x24029815514f5 0x2621882931632 0x2bfc00e838100d5 0x93c0da401d8ec2) (w 0x1ffc40488030c2a 0x14e23b85e30ffa 0x14c13d8d2501b5 0x170c09683e5003a)) (q (w 0xec0a583bf0ab2 0x2c64072828b0012 0xa4228842f0872 0xb5c16a82cf00d2) (w 0x54401a82d90ec2 0x10fc086401d8aba 0x14e1df857708e2 0xd422880090051))) (q (q (w 0xb6416a82cf00d2 0x394145855d05ae 0x24029803a8013 0x15743b08151003a) (w 0x2601a845105b2 0x35200ec14905ed 0x74029c7610886 0x114403e401d88a2)) (q (w 0x26241d3809081ab 0x1dc43b985d112c6 0x114c2b187191532 0xbcc11187610886) (w 0x178c01a845105ee 0x14ac03484cd0012 0x1f0a048c29b0052 0x1ffc12780db8c2a)))) (q (q (q (w 0x69423b80030ffa 0x39658c852b0bc6 0x302c083c27b0ffd 0x2c640728a7b0c2a) (w 0x2443ab814f0536 0xa400e80d50c66 0x24034803508a2 0x91c09e88fe803b)) (q (w 0xd4228801d0076 0x14c2a8401d8012 0xd4004801d03d2 0x76277891a8013) (w 0x222413d820b0479 0xd4004855d003a 0x11440a7811080a7 0x205413d801c80d3))) (q (q (w 0x24444805300d2 0x114401a817d006a 0xa426683608013 0x1464151401d8bf2) (w 0x293201ac62f1a5a 0x24156800908a2 0x221c01388848013 0x1a613487f880a7)) (q (w 0x54a048c6b904fd 0x24c42840d5806a 0x39606387308127 0x43610680c30645) (w 0x99a088c2d10fa9 0x179c553412d85a2 0x117a09ec5e10976 0x52e29a829b083e))))) (q (q (q (q (w 0x1bc435d827b0219 0x9405686f301b2 0x24b443385ab0086 0x27e43a086b9090a) (w 0x5a40b689550d16 0x1e4c3c487910f1e 0x4d4594813d0f0e 0x133429785e107ee)) (q (w 0xa22012c5e708ee 0x52a021c1f301f6 0x6fc00640fb8bc2 0x2452086c2ad1b8e) (w 0x24fc043414b8036 0xbbc16a879b09be 0x1c0a0a8c433010f 0x246a0a9c295083e))) (q (q (w 0x4fc44f8153040e 0xa442889150866 0x153c24e81090012 0x42a3894282ab) (w 0x55e2a786cd0866 0x55c429853501b5 0x20f441d8295049e 0x4219813f061e)) (q (w 0x153c24e84770d9a 0x5542f380290bc2 0x22142168c7c82af 0x10b415680a104f2) (w 0x22240a9887282fb 0x21e09f8279010e 0x339c6b2419d8866 0x69629a829b083e)))) (q (q (q (w 0x55c0be819d122e 0x24014849d02aa 0xd40e9813082ab 0x162c21682ad0263) (w 0x203c1b2415782aa 0x16643a6879f16aa 0x5ac0ab891b0bc6 0x4242a7800910a2)) (q (w 0x42601481550a5e 0x5542c5842d0261 0x1f42098c54f0002 0x3cc3a6879f101e) (w 0x12e4297847706de 0x55408480290bc2 0x153c09888530002 0x3cc52880fa81e7))) (q (q (w 0x12e42a7813110a6 0x55408485e70052 0xde424e40f38012 0x1d341f4879f1332) (w 0x17840798da70e96 0xa40aa852f0212 0x14d409e40f38012 0x2401380d48213)) (q (w 0x24a098c2ad085a 0x58c1b741558a9e 0xfcc29a80fb027a 0x153c42088530002) (w 0xa40aa84bb0bce 0x55e4cc80f30012 0x227a0bec4270809 0x10cc0a2813f02a6))))))) (q (q (q (q (q (q (w 0x1d343b98311122a 0x676461891b1aca 0x231429a85c90279 0x21c0a241b582d6) (w 0x1d2c08489170866 0x5f40ce81b507e6 0x26640ab81b702d6 0x21e014800901e6)) (q (w 0xbcc17881230429 0xb3c14f80cb08b6 0xb3c14f821681e7 0x341e88cd88247) (w 0x24c6e38b810c0e 0x55e156842d1392 0x181a0bec42b1391 0x24540cec6050756))) (q (q (w 0x5e4216819c836b 0x4940ab81b7040e 0x10b415680a1010e 0x51e0a3855c82af) (w 0x5f20dcc42d0465 0x281c012417d885a 0x1e444aa87410056 0xfdc09a85ff0f0e)) (q (w 0x11dc366817d04ca 0x12ec2f089c90826 0x21c0ab81b90bce 0x5f621680290012) (w 0x313c0dcc2790ff9 0x5f46d389f90f12 0x2840ab85e10bce 0x10b44a182ad0a3e)))) (q (q (q (w 0x55e04380090052 0x63c178814705f1 0x178c23b8c08828f 0x20e42fa80290a6a) (w 0x91c0a3841f0536 0x246c00484330126 0x1f20bec157004e 0x5f40e4c89f059e)) (q (w 0x14a0bec4330126 0x63c05081cb84ee 0x11620e9c58b0866 0xb3c17a805312b2) (w 0x5f40e98153113e 0xaac48d85e30a6a 0xa42c580270866 0x54e0ab80870012))) (q (q (w 0x1d842ae801305e5 0x4e0c78147048a 0x63c00984271701 0x1a0c40441478126) (w 0x166c10284550aca 0x1d041d282bb10ce 0x1e843d188030d72 0x2d5420f8c3307ca)) (q (w 0x20043da88150c0e 0x5f625c852f1026 0x144a480e9071d 0x65434f88670402) (w 0x1ac435c816902da 0x1e943d0862712aa 0x107c30a824f0f32 0x246c41c85e316aa))))) (q (q (q (q (w 0x14bc23b88b10fda 0x46a0e9c1350972 0x25040ca80370d02 0x1c9c35986b701be) (w 0xc840548193125e 0x231447983a5018e 0x17d425c84770fe2 0xdc2f180da806f)) (q (w 0x17d4619852f08ee 0x389c4524037849e 0xb541b140db9166 0x16aa0c9c8890237) (w 0xe7c358874d0d3e 0x267c3d2879f0f9e 0x178c5aa841f1c4e 0xf9406d80370326))) (q (q (w 0x227c0e986071866 0x14bc23b8293053a 0x24c0be81350972 0x389c43b4195828e) (w 0xf9406d80370326 0xa540e986071866 0x284049814702fa 0xde04981c9032a)) (q (w 0x74c44f829d1701 0x109c409891b0536 0xde3668147006e 0x1d3444f879f101d) (w 0x14bc2f18d6501e6 0x246a06dc2ab102a 0x9dc06d40f3833a 0xdc0c780a11146)))) (q (q (q (w 0x24043815702a6 0x395c5aa40db8052 0x6dc0da80db01e6 0x21c0ab8153006e) (w 0x221a06dc0290012 0x3440af827704de 0x1e7c0e3889f059e 0x24542f18d650e9a)) (q (w 0x36c21388131236 0xa40a98037036e 0xde0ab80870012 0x214c1fb81810fa1) (w 0x3ea068c0130ff2 0x12ec40a80db924a 0x3ce21980d10bce 0x91c6378baf0145))) (q (q (w 0x54e13d80f28147 0x46a0afcb150f01 0x179c25d83f701f6 0x5f40a9888882fb) (w 0x3cc1fb80fb10a6 0x179c25d843301a2 0x4f40b180b281a3 0x63c297881507ee)) (q (w 0xb4450582568167 0x136a079c18f0ff2 0x3cc1fb810902c6 0x55c06886cd0166) (w 0x2401b8029010e 0x169408c828081e7 0x22842b281eb0cce 0x166c2d0820513ea)))))) (q (q (q (q (q (w 0x29fc62c886f10ce 0x1b943a086b90576 0x1e443c7816302d2 0x4f41d280150f0e) (w 0xfdc09a80251652 0x11dc3f888151166 0x9629784bb0bc2 0x34436680f301b6)) (q (w 0x12ec0ab80870012 0x34601b85e70052 0x10cc05082790935 0xfdc3a540db831e) (w 0xb12079c815122e 0xfdc3cf8811038e 0x3cc6b281090e9a 0x36e0b585e101b6))) (q (q (w 0x694079c27d1029 0x55c01b80d101b6 0xde0048029010e 0x21e16a84a90a4d) (w 0x10ec068c4d90469 0x42616a896681b7 0x10b4156852101a9 0x220abc00902a7)) (q (w 0x204a0bec03703b2 0x47c13541819c4a 0x11e416f411f849e 0xae42298ad70ac6) (w 0x24ac21b811f056e 0x185447885f7018e 0x31a414e842f113e 0x6045c0808308ba)))) (q (q (q (w 0x1e8c36c86e50e82 0x107c5aa81350f32 0x20e448d88130536 0x24c44d88b10fda) (w 0xb7c2c985aa8327 0x47c15c8ad708f2 0x17dc063892b086e 0x227c30a869f11e2)) (q (w 0x11744968c69053a 0x1d040c08b810106 0x1b6437286b10e9a 0x1e643d2879f0f46) (w 0x107c5aa813516a2 0x246c40985e30536 0x109c45887ed1072 0x14bc0a381550326))) (q (q (w 0x24014817d0d9a 0xaa2041c157006e 0x8d42df83750962 0x10cc21d84ed048e) (w 0x27440a4147806e 0x9ec40441558212 0x5f63c6887d0f1a 0x17ac13d858f1005)) (q (w 0x1e7c4c4817c8303 0x242a7815516aa 0x7427a80370212 0x55c0a386cd0106) (w 0xb320a3c2690213 0x96c12c81558356 0x145c41d82d504de 0x20c0848001028e))))) (q (q (q (q (w 0x4c448a4083806e 0x9c48b41098a42 0xadc2b041319236 0x36c46182bb026e) (w 0x1b4c3a6822b0dea 0x1e943cf87a10dca 0x2b0430a86290f32 0xa6c20f8251113e)) (q (w 0x9c2198145027e 0x20c0b580370012 0x52c01485350bc6 0xcec08781090262) (w 0x240a981308213 0x20c06882ec826f 0x1952068c0370876 0x40c08c80630822))) (q (q (w 0x75c1c480e9050a 0x1a1405780430d02 0x1a7c11581591716 0x1b9435886d30e9a) (w 0x2b043cc87a50f3e 0x13d420f81350c52 0x227c182861501a2 0x9c219843b0196)) (q (w 0x20c0b580370012 0x424155833b021e 0x4dc29a85e30c3e 0x28421e40438052) (w 0x174c6f34063831e 0x59c5c585fd065e 0x24ac3a684890dea 0xd1c391873b0f3e)))) (q (q (q (w 0x107c09a82af133e 0xd4c47780630536 0x181445683e5096e 0x10c48a84270c0e) (w 0xaac09b85e30a6a 0xdc004833b0212 0x10e014808302d6 0x10444482790105)) (q (w 0x3cc01b85210012 0x352031c0830a42 0x245c21680d1855a 0x18e021800900c6) (w 0x1e343a6892916e5 0x120430b87890f3e 0x5ac0a2829b083e 0x32c29a84d50bc2))) (q (q (w 0x18c06d84330876 0x2401b80830086 0x28424d40d58052 0x1e745b940e9831e) (w 0x107c30b879f0e9a 0x35413c80e90536 0x10cc21d80cb01b6 0x13542f0816b006e)) (q (w 0x18c01485350106 0x2212065c0090086 0x20c01b811d04f2 0x204206ac0430196) (w 0x20c06a80db84fa 0x27aa06ac0430196 0x220c14d841f18a6 0x135429a816b07e6)))))))) (q (q (q (q (q (q (q (w 0x42624e80da8207 0x32c06a88c10206 0x20c004804300c6 0x266416040438052) (w 0x109c216891a80c7 0x162c06880088197 0x21c44440d18086 0x246c40a860504ee)) (q (w 0xdc03180cb01a2 0x18422040638106 0x7d45cc84890412 0x1d34124808783e2) (w 0x1dc41d2839f0da6 0x120455a87a50f3e 0x13d414d841f16aa 0xdc00480630bc6))) (q (q (w 0xa4268852f02d6 0x18e0418043045a 0x55c444804101e5 0x18c041803704f2) (w 0x1d3404340418012 0x1e943cf839f0da6 0x2d540818ab5078e 0x14bc0b5829b083e)) (q (w 0x13d42f0822d09a2 0x20c02180630082 0x260048029006e 0x26c0dd851b0565) (w 0xb3c2ae81ff012e 0x8fc0cb863305f2 0x2435240379b46 0x6bc47b81c28013)))) (q (q (q (w 0x10e13e823c8083 0xa41c581f70ef9 0x3c2031c0090c36 0xc2401440838a9e) (w 0x4ec05c81830012 0x94411584891582 0xcec087808302d6 0x1e643728535004e)) (q (w 0x1e7c3a687a50da6 0x178c20f860f0c4a 0x4c414d80090052 0x2bea041c49d040e) (w 0x4741a988f1086a 0x2dd44ae84890ba6 0x20e4029816b04a2 0x1c843a687410106))) (q (q (w 0x18943cc879f0f46 0x14d4307829b083e 0x127410381310bc6 0x52c0048029004e) (w 0xb8403d80f48107 0xb417880330242 0x25e1038130810f 0x242f185af11e1)) (q (w 0xaac04b84f50052 0xe3a04bc0270106 0x1a140578005044a 0x178c0ac8d0b0d3e) (w 0x1e9c372841f026a 0x1e7c3a686b10f32 0x1b4c29a816b0456 0x2414d8a230f4a))))) (q (q (q (q (w 0x9dc366409b8052 0xd2c4b58dec81a3 0xab40688053132e 0xaac04b803b0262) (w 0x29c2fe40d18106 0x122408086ad192a 0xfc1fa813b02ce 0x1d041a982370156)) (q (w 0xa7412d86b10e9a 0x1e943cf87a30462 0x26c569895d113e 0x14d4307829b083e) (w 0x13d409a80d10bc6 0x2454366803b02d6 0xcec04182ab012e 0x20e0048029021e))) (q (q (w 0xa4c5ba87d50001 0x12ec23b80090c1e 0x88423140978052 0x327c2e382f10a32) (w 0x205204dc2470cde 0x6dc46a40a78a9e 0x9e400040a7814e 0x356431800881a3)) (q (w 0x27e420983930ae9 0x1e2429b8403011e 0x17fc09e88c50ade 0x10d41f4860b082a) (w 0x228405c861b11e6 0xa7415687f11166 0x12ec00485e50bc2 0x2abc014816b0106)))) (q (q (q (w 0x3ce2908814811f 0x38412d829d1141 0x23c29088890172 0x29c07980d500d2) (w 0x3d2047c0830012 0xb417883bd0242 0x91c156866f0136 0x19bc043402d8a0a)) (q (w 0x96a043c247055a 0x18a04dc29d0a82 0x1cbc38b813b0576 0xbd458a8c1702c6) (w 0xb4043825b04b2 0x34c156866f1b8e 0xac3c489f90f1e 0x325423b878712aa))) (q (q (w 0x12ec2ff87910e82 0x4d42f280290bc2 0x9ec1a683f70012 0x1484466815e805b) (w 0x23c27a8083005a 0x19bc29e8942805b 0x33142148ba080c7 0xb413e885300c6)) (q (w 0x412016c083011e 0x1ff415e81f90542 0x2ac31c850505a6 0x25b412e87ff1006) (w 0xac6e0816314fe 0x11dc25d83c3142e 0x1794307840d0a6a 0x1e9c4aa86e5083e)))))) (q (q (q (q (q (w 0x1d343d286b10f32 0xa6c0048ad30f3e 0x18e12380290bc2 0x18c46686390fa9) (w 0x22e41b9887c80c7 0xfdc2d7827b0786 0x1794307840d00c6 0x178414d8009083e)) (q (w 0x58c10e40638052 0x69450b87f90002 0x47443e40878a6a 0x1e3445c8809011f) (w 0x21c06a806909aa 0x107c2f2860f081a 0x2b4c3cf89890e9a 0xa42f0829b0012))) (q (q (w 0x313c423406980c6 0x262403180690b5e 0xb414d8ad30f3e 0x179401485e109ea) (w 0x245a016c0090106 0x1b3406d802d1332 0x2212031c083005a 0x40c13c88c1023a)) (q (w 0xa4366849d034a 0x1a6016808300c6 0xfdc043c0fb09e9 0x7403180691022) (w 0xa404185e5005a 0x2914098402d8012 0xc741ac4063805a 0x39c2a78085062a)))) (q (q (q (w 0x53c1ff80b9035e 0x1a60168677047a 0x14542368143088d 0xdb403c83fb0107) (w 0xb433b80090772 0x18c13d8068810b 0x1494016854d069a 0x18c016806901a6)) (q (w 0x18c522891680c7 0x4ac1264063805a 0x1d400c88bb00b6 0x255c073821b04ba) (w 0x53c2a783ff0172 0x19dc01380091026 0xecc404405b805a 0xa6c2a780851006))) (q (q (w 0x19dc0148247025e 0x18c004805b005a 0x70c4ae800080d3 0x18f415b856306ee) (w 0xc4209842f15ce 0x183c20483b9062a 0x1e643d3814f0bca 0x19dc284829b1446)) (q (w 0x2402d802d00d2 0x2822018c02900c6 0x9741af890d0032 0x23241948067012e) (w 0xffc05c8957035e 0xb433b814f0062 0x126a018c06300b6 0xa4c14d82790252))))) (q (q (q (q (w 0x16c30f802d0486 0x1fe40b580630012 0x19e01480690062 0xfec0e181af0481) (w 0x19c01686770dbe 0x1fe41e581b880cf 0xb402d80690062 0xa6c38281a680eb)) (q (w 0xc43fc806700ea 0xa402d85e500d2 0x4ba018c00900c6 0x145202dc677048e) (w 0x19e33b8149076e 0xa44ae84130105 0xee433b80090c1e 0xa6c042809307f6))) (q (q (w 0x19e031802d00ce 0xfec03386df0081 0x1060168677004e 0x34c02080850a49) (w 0x2e02020c02d0062 0xf2c0c7805304ee 0x19e013802d0062 0x227c12786a701ed)) (q (w 0x6dc41c8b810216 0xcec087860f005a 0x5400485ed004e 0xd4c23b8031097a) (w 0xa403185e30082 0x15bc2fe401580ce 0xc8419c830d0152 0x227c0b288f107de)))) (q (q (q (w 0x106417a89550e16 0x257402987490ea2 0x24c13b803f1aca 0x11dc2f684bd002a) (w 0xc4004860f0052 0xd4c19d802d0cee 0x19c14d80270082 0x2334426401580c6)) (q (w 0x38bc3144069804e 0x1d62f184210606 0x6f4435822309f9 0xabc3cc86c50dca) (w 0x5ac03a803f0c52 0x14d4004860f0536 0x3c33b82f5113e 0x2e140d6818b0312))) (q (q (w 0x34c4b58e0704ba 0xcec033827700a6 0x178c37a8031021e 0x18c71e85db05da) (w 0x9c00a80690126 0xa40208353005a 0x1a6c3d18a228107 0x106432a80ad0186)) (q (w 0x59c2ed86670106 0x1d42f18e3d0dea 0x24307829b02d6 0xbd444f80290a6a) (w 0x9740c4800f0cee 0x14c069896b1c0e 0x24c17688f104ee 0xb4013801500d2))))))) (q (q (q (q (q (q (w 0xcec020835300ce 0x3e0318031021e 0x6f411181ef0389 0xf5c00787530d96) (w 0x8c01f802902d6 0x62c0c4801f0032 0x9745c281ad0eae 0x14c069896b1c0e)) (q (w 0x1a404982ed04ee 0xc40208353004e 0x20a007c02d002a 0x3c20986290e9e) (w 0x14d42f180670536 0x24031860f0052 0x34c02d8524801f 0x56018800f005a))) (q (q (w 0x134c123855710ed 0x17fc292827b096e 0x1e643cf87a71312 0x5414d86450786) (w 0x10400785e50452 0x2401880d30cee 0x14d42f1861f005a 0x2452007c02900c6)) (q (w 0x56007802d11fa 0x3c00a81090d99 0x9f408e88108033 0x9e45ba888508ee) (w 0x183c01480190536 0x18c00e80090d9a 0x23ba00fc00f002a 0x230400c829b0766)))) (q (q (q (w 0x18c0078015003e 0x246a007c0090052 0x63c5c0401589ae 0x16640f686448033) (w 0x14bc3a4876f0f32 0x12e400485690bc6 0x2e0200fc029001e 0xb82011c91b055a)) (q (w 0xc9417c834f0426 0xb633882ad029e 0xc6007858b0069 0x362c2e58c1f11e1) (w 0x8c11680290a5e 0x3c48d82ad071a 0x266469e40418012 0x381a011c91b0046))) (q (q (w 0x221c4cb811d12d6 0x10648d80410046 0x1244f38b9d039d 0x13cc0a7840900aa) (w 0x227c48188f08093 0x240148b81053a 0x225a02ac8390082 0x18e242816d045e)) (q (w 0x12e43138db317d6 0x178c297856908ee 0xa4357879f0e9a 0x19e004860f001e) (w 0x7d435e816d0009 0x47c65b822f0332 0x386407588f1018e 0x93c64b8ba30542))))) (q (q (q (q (w 0xa74409889f057a 0x1540338b810092 0x14bc42888390be2 0x1b643f688b1065a) (w 0x1b4c3cc87a70dca 0x13d414d86af0f4a 0x24307800f0052 0x1840ee40058082)) (q (w 0x1bd4244836b0ada 0x59c1248d1f03e2 0x5ac11684d11226 0x1b4c3a686b9000a) (w 0x1abc3d2879f0f42 0x1042f1860f0536 0x14bc00488b10fda 0x13d41968029001e))) (q (q (w 0x1451c8092800b 0x17c01c88088083 0x102c4aa81190836 0x1dbc3bc8c1f1336) (w 0x17b46c582490b96 0x8b4297856908ee 0x24007802909a2 0x12611880048073)) (q (w 0x1040248039130d 0x100400d84f5065a 0xcc1924005800a 0x34f2016c671005a) (w 0x249c4784039955e 0x221c4cb89991c0e 0x1446180090046 0x246c522800f1236)))) (q (q (q (w 0x251c0f58d308047 0x3ac07681270bfa 0x386428381131492 0x1e9c3a689490506) (w 0x1e7c15e824f0dca 0xa74322889f0f32 0x17c45c080190526 0x1fb4458852f1072)) (q (w 0x14461858b016a 0x8c30780290bc6 0xe2020c00f0012 0x22c4489889f053a) (w 0xa401180410fda 0x381a01cc009001e 0x96c12c8a8302b6 0x227c14e8039110e))) (q (q (w 0x1fb401180411226 0x2400780291162 0x371c674872e8047 0x363201cc8c5055a) (w 0xab4020cdc70266 0x12601c8ceb012a 0x2fe40c585630965 0x227c21a861b12fe)) (q (w 0x19ac04d881511e6 0x17c419480491136 0x15601c83a50036 0x140498049001d) (w 0x1ea4444405f8012 0x15402f889b0cd6 0x14bc00d8039099e 0x240028029001e)))))) (q (q (q (q (q (w 0x8c47e80930046 0x1c42d7847e8073 0x15600d88031172 0x31ac2cd84f10405) (w 0xca402a84cf074a 0x1ae404980050a5e 0x2401184870f42 0xa401c85e3001e)) (q (w 0x235c15b8dea80ab 0x17e004802910ee 0x1ea43fe87451145 0xe94635891107ca) (w 0x1ae43a0805500be 0x1e843d189550f4e 0x14bc00d84870f32 0x178c0498023000a))) (q (q (w 0x3c00480390052 0x5a4117815c80ab 0x227c3138db308ce 0x46410c807d0526) (w 0x2dbc5cd82b7041e 0x25543d3802b168e 0x11dc25c85ed003e 0x183c02a86751136)) (q (w 0xa404980390bc6 0x7e0118009001e 0x8c00d827705fd 0x25ac025402b803e) (w 0x231443b859513e6 0x6dc002852f131e 0x7c116802902d6 0x2400d802b001e)))) (q (q (q (w 0xd2c6c740398046 0x62c01a84b48097 0x12c092803f037a 0x162c33582ad0652) (w 0x8b40b581b7000a 0x1b2c011801b09a2 0x241d2827f0ef6 0xd6014801f001e)) (q (w 0x101c5d28ba3064d 0x184c44f8b7f0112 0x62c1378a83056e 0x222401f8b59037a) (w 0x1c2416d8035102a 0x1dcc3d386cb13f2 0x9fc3b7877b0ee2 0xac00d8039074a))) (q (q (w 0x5ac01180090a5e 0xa400f84d1045a 0xae01188fd001e 0x1e8435c831104e9) (w 0x8c002801b090e 0xac01485e3003e 0x6ac0c44035801e 0xa740aa825a8073)) (q (w 0x244c44f8a7f1506 0x143e788a510ee 0xa401584ab036e 0x2401a801f001e) (w 0x2ec01c8a82800b 0x12ac0db825b04b2 0xa5c44f829b0526 0x178c00283a517c2))))) (q (q (q (q (w 0x3c014801f09a2 0x228c01580090c1e 0x141d28be10536 0x178c00f84d1006a) (w 0x24015860f0052 0x1601188fd001e 0x219c1ed811516d9 0x1e9c35c856d1466)) (q (w 0x1e1c3c784150e42 0x10d41f48ae31106 0xa423c81e2803f 0x12011c00f0012) (w 0x14bc00f402b84f2 0x5ac2c5801d0bca 0x178400780091b16 0x8f200fc029000a))) (q (q (w 0x18c2cd403584f6 0x15a423b813d0b3a 0x1ae43c489f90a5e 0x162c00e85ff0f1e) (w 0x179401485e1001e 0x33da01cc009000a 0x2c4020404b8ada 0x211c1568009000a)) (q (w 0x23cc00480050162 0x10600480050162 0x1560e081bf0ee9 0x371c69283dd0ee9) (w 0x249409e87a880bf 0x15402f89f302c6 0x14014852f1b8e 0x25aa02ac2ad001e)))) (q (q (q (w 0x26643fc83f7027a 0x265c0b180210e6a 0x14bc02a883b13e6 0x10400780050052) (w 0x70401280b280ab 0x214c462888911ce 0x3c014804100aa 0x7c43e4025800a)) (q (w 0x9f40e840418056 0x23cc00289990082 0x291400fc025003e 0xd40a7858c804b) (w 0x140128853118a 0x1c02f4025803e 0xd34012801f055a 0x29144294007804a))) (q (q (w 0x622003c01f000e 0x144c01880210132 0x19c4016825904b6 0x3c2c58009055a) (w 0x2222010c0050bf2 0x84462802b023a 0x1c6c581b7003e 0x142f0800f0012)) (q (w 0x7c00380430052 0x12c0144007800a 0x24002858b003a 0x1bc423401f801e) (w 0xfcc08687bd093a 0x1e443a087870f4e 0x27e46e0878f0d72 0x179400381710f12))))))))) (q (q (q (q (q (q (q (q (w 0x17842c5801d0012 0xa4007852f000a 0xc62a78852804b 0x2e4c41e4025804a) (w 0xcc111810d0042 0x19c419282f9056e 0x74014852f055a 0x3c00480050b16)) (q (w 0x960188025029e 0xc615680550719 0xd34019c27b1029 0x14012803110a6) (w 0xe94048878e804b 0x98c20e403182e2 0x9e444483ff0652 0xc411e8021029e))) (q (q (w 0x6dc13e8d8b0a1e 0x162c003832d004a 0x179401485e10bf2 0x1e0078009000a) (w 0x29ec149829b0259 0x962a782688043 0x17940148925010d 0x3c2c58005003a)) (q (w 0xd60128009000e 0xa6c14b80030589 0x1400780670072 0xe8c2b54003800e) (w 0x66411786bd156e 0x3b41ec8cb7023e 0x8c70c89491012 0x179451f82bd049e)))) (q (q (q (w 0x37043cc86e50db2 0x162c00e879f0e9a 0x1ae400f852f0bc2 0x3c00286af0f42) (w 0xa400480070c1e 0x18e412d40238f6a 0x1ffc0b7829d0073 0x1ff4011804188fa)) (q (w 0x94001880311ce 0x21f2011c0350222 0x8a41f8827b11ce 0xd400180050046) (w 0x1c088829b004a 0xa4c14d83c48007 0x3c014800314f6 0x1c30780050bca))) (q (q (w 0x38d400240038012 0x8e01280030ff2 0x29ec14d82970fa1 0x179401480030046) (w 0x1c307800f000a 0x38c38240038012 0xc196800507ca 0x142f280290042)) (q (w 0x24003860f001e 0x29ec14d87d08043 0xc01082e70016 0x3c00285e50052) (w 0xe00480070c1e 0x1c7434986bf0335 0x18423d856d075a 0x2fdc36283670116))))) (q (q (q (q (w 0x9e468f8be116ea 0x74297829b0902 0x5ac003860f0b16 0x240018d8b045a) (w 0xa400285e1001e 0xcc43a68d308043 0x23c45c40238f3e 0xc401585e11b16)) (q (w 0x3c00485e50006 0x249400283e90052 0x8c3574035800a 0xa3c24e829b0042) (w 0x162c00e833f0ee2 0xd413e816b0c1e 0x1400480070006 0xe2010c029001e))) (q (q (w 0x11f414e82c91c56 0x20043da89130ffe 0x9f413c80210ffa 0x1c00180290012) (w 0xa010c005001e 0x2f1a011c00504fa 0xbec2b580110d7a 0x8b401580310596)) (q (w 0x37043c986cb1b16 0x178437a852f02ce 0x1e244fc83691c8a 0xebc0b5858b003a) (w 0x1e3c35c801f000e 0xc00780211936 0x2400285e50052 0xb141ff84a08023)))) (q (q (q (w 0x391418080110046 0x1e2414d829713f2 0x5ac0108c9b034e 0x142f280070006) (w 0xe0048029001e 0x6e2002c6b51185 0x72c155400784fa 0x3e06980068013)) (q (w 0x1a92008c05f1075 0x7624180038006 0x1dd200fc27b1145 0x9ec41d8a71119a) (w 0x8600185fb0d9a 0x21440bf88cd11d1 0x8600186cd0042 0x26242ff827b0b09))) (q (q (w 0x14cc14d86450f3e 0x17943eb822909fe 0x112011c0030bbe 0x139c0bf84950632) (w 0x642014c0030fae 0xa4036402b859e 0x162c00f802309fe 0x294654401f8042)) (q (w 0x29c40bf87bf04ba 0x34c00f885109ce 0x1394006401f8006 0x14cc14d86448043) (w 0x3e007801e8047 0x2452010c0210005 0xc70381770586 0xc62998b508053)))))) (q (q (q (q (q (w 0x3e00f800f02f1 0x246a00fc3cf04b9 0x10ec15a4035813a 0xd201cc00309c2) (w 0x6843bb400f801e 0x139c538817f1952 0x204c3eb828d0006 0xa01ac0030ffa)) (q (w 0x3c01a80438eca 0xd63eb8002801f 0x964022c6570005 0x161a000c0010097) (w 0x258c22b86450a3e 0x183c3c387890f4e 0x1ca202ac00309c2 0x17943eb805504a6))) (q (q (w 0x13d414d80730002 0x372a02ac0030a7e 0xc2c580550052 0x15627d80028053) (w 0xa02fc3130005 0x1264001406189f2 0x19e24b800280c7 0xa034c31b0005)) (q (w 0x13dc001406d8a92 0x1c60bb800280df 0xa03ac1870005 0x309c001407d892a) (w 0x21663b80028107 0xa043cc990005 0x3304001408986f6 0x23e43d80028117)))) (q (q (q (w 0xa048cd2b0005 0x301400140979aee 0x26e70780028133 0xa04ec3430005) (w 0x254c00140a599c6 0x2a62a18002814f 0xa056ce2d0005 0x138c00140b18fde)) (q (w 0x2d652080028167 0xa061cdb70005 0x2cc4001407380e6 0x3864e9800281ab) (w 0xa071cd690005 0x7418540e78472 0x3b6346800281d7 0xa079c9910005))) (q (q (w 0x19b400140b7816e 0x3ee2aa800281ef 0xa080c3350005 0x1c4c001410382ea) (w 0x4264d48002820b 0xa086c3950005 0x35c001410f888a 0x1fe03f800281af)) (q (w 0xa088c6c30005 0x30a400141138a62 0x15e02b8002822b 0xa08ec2910005) (w 0x742804003854a 0x47e04c825c803b 0x49e4b581219c0e 0x2014c0290bbe))))) (q (q (q (q (w 0x4b6039812b84fa 0x8c3cf89890e51 0xd44b2812d1022 0x1cc00085df0bca) (w 0xa409386a509ea 0x2042014c00f0086 0x107c13e8803060e 0xd64b286a50536)) (q (w 0x30e6f680c304b9 0x9f42b980ef0ffd 0x1a9401a802b0186 0xe4039800109ea) (w 0x48416a826f0356 0xae16a826f0356 0x8401580d50019 0xa416a826f0356))) (q (q (w 0x1c43c04021801e 0x205405c80d504ba 0x246c039800104fa 0x1822007c00f0042) (w 0x3e00780b301c2 0x8611488591005 0x72014c0610075 0x1c008401d855a)) (q (w 0x2812015c12504f6 0x3a01cc2ad01ce 0x1d424f400f821e 0x1c6299845e8077) (w 0x1ce12b80750f01 0x1ca059c3071229 0xe2039c0871b8a 0x26412c40398ce2)))) (q (q (q (w 0x333c00740c3831e 0x12e0c7804a81c3 0x25c076804d0019 0x3654006c4010136) (w 0x25e2138604809b 0x1c2032c67500c9 0x18e2038c00f0982 0x1ffc14e825b010e)) (q (w 0x1e343c48963066e 0x4ac3fc88090992 0x3c27a841f0bbe 0x26dc3908bac8137) (w 0x183c4c084350e72 0x3b61f58135083e 0x20410880f505ed 0x10cc08a81b100f6))) (q (q (w 0x26ba037c00f00de 0x1d044958c69086e 0x8b43d087a30d72 0x1bc48a8b550a66) (w 0x1fb407682d504de 0xfac09a80571162 0x214413b88870d4a 0x26c478800f1026)) (q (w 0x3c052896909ea 0x2054052804e80af 0x10c02b806f9236 0x15c026800e80af) (w 0x2452026c0570036 0x1ee071805781b6 0x206729822d17e9 0x128a04dc0a50001))))))) (q (q (q (q (q (q (w 0x9dc4aa8887170e 0x17342ef876f1026 0x8b42b483c10b3a 0x40c03d80f70536) (w 0x25a402f84f503ce 0xfec052809d096e 0x3c026809b1b2a 0x1a94299808080f7)) (q (w 0x1ec20980570ad2 0x27425b80e309ea 0x365402683fb014a 0x6ca02bc00f0136) (w 0x584293845905ae 0x1ee007851b0a32 0x7ec1a282b108e9 0x2c405f806700f6))) (q (q (w 0xfec02f80b503ce 0x41202fc451014a 0x365402b805f079a 0x118a02bc00f009a) (w 0x77c3ff405f843e 0x20614d83c080f7 0x10c037804300ad 0x15c02a806480af)) (q (w 0x9f431c404d809a 0x2944cb8001010e 0x381a02bc04d055a 0x1341568997010e) (w 0x24dc006405780ae 0x15c0268d9500aa 0x33e448a400d801e 0x1563908dc8809b)))) (q (q (q (w 0x15e080808f00c5 0x1cda032c123001d 0x8bc08c840f095e 0x36ec2968491044e) (w 0x14cc30785e70ae2 0x734231406f801e 0x3c034811100b2 0x8e4b1802280d3)) (q (w 0x44c2e280790af5 0x91c228855d077e 0x1e8435c8c6a811f 0x15602a800e8137) (w 0x25600780950261 0x3412d89f717bd 0x9dc420409d831e 0x1cba052c00d013a))) (q (q (w 0xf8c043825700ea 0x340c780a51006 0x200c13d8352814b 0x258c5aa86a48163) (w 0x1fc44780e10f56 0x296052800d1082 0x210405287d30161 0x3443b8275001a)) (q (w 0x263c1e040a58086 0x62c26e40b186a6 0x3a05ac07f0116 0x2d402940db87fa) (w 0x1a9414d80db0126 0x29405e86cd10b2 0x26a05ac04b083e 0x2d43528e530a66))))) (q (q (q (q (w 0x3c052804b083e 0x2d6003809b804a 0x126c05a82770555 0x202205ac18f0136) (w 0x2d467588a304ee 0x2d600780a50136 0x38e04d80070011 0xe94352829b10e1)) (q (w 0x2d420f80e301db 0x3c052809b0996 0xf4a071c49d016b 0x123466e40ef87e6) (w 0x227c478800f086a 0x4e414d80ef0006 0x3c2f6860f0996 0xa6c07780530036))) (q (q (w 0x132c07180b50272 0x17b430780a50136 0x4e414d8307001e 0x132c05a80e3083e) (w 0x26e00780a50136 0x276006809d1081 0x1b3400c805b0a39 0x122a02dc09b017a)) (q (w 0x30443c340a5831e 0xb9c0378b29018e 0x177c26187bd0ff2 0x2943e3806f801e) (w 0x21204ec09d031e 0x6600c80930cea 0x64451809d00b5 0x660c7824b0136)))) (q (q (q (w 0x16e006827b1005 0x29c2df806900c5 0x4341af40638a3e 0x1c440148111048e) (w 0x1b34046809b0cee 0x258c031862280d3 0x17fc43987890532 0x1c4403f8029048e)) (q (w 0x1f3443b883b098e 0x17b400685df00d2 0x1b3433b80190c1e 0x3a031c00f0136) (w 0x5c06b405f80be 0x91c056805f0a96 0x1c4401481110116 0x1b3433b80630126))) (q (q (w 0x41a031c09b001a 0x177c03f84ff08ce 0x3ec5d04069801e 0x143403781850152) (w 0x162c00680691082 0x1dd2034c00f0bf2 0x65c2af8631017e 0x20ec03f88730016)) (q (w 0x3403487cd10ee 0x3c031809b0bda 0x76c1d4837c80d3 0x1be41ae86a50a66) (w 0x1ebc37589630d72 0x38426187b30f56 0x1fb4458824f0532 0x23f444f88c3110e)))))) (q (q (q (q (q (w 0x18c034809300fe 0x6404d860f001a 0x1c00cc025001e 0x2600c800900c7) (w 0x25b2034c2790031 0x1a600480690122 0x1a404c896d0011 0x2604d80090f2e)) (q (w 0x227a034c00d04e9 0x3c07f82bd14fe 0x6400480630d4a 0xcf413b8c3080c7) (w 0x8b42ce876f12aa 0x1a403181850a66 0x6400484c50ad2 0xc841fc4063801e))) (q (q (w 0xa6c299822d10fa 0x18c45188770d4a 0x6400484c5001a 0x2044514063801e) (w 0x642ef82790d4a 0x3fa037c00f0012 0x5340018887057e 0x24031879700de)) (q (w 0xe007809b0032 0x2636685210065 0x3446285211181 0xc00380088033) (w 0x221429088888013 0x4c4290839c80c7 0x2600180630012 0x1be0398521016d)))) (q (q (q (w 0xab409881b701a1 0x18c004802500de 0x1e9c07040098006 0xc015803280c7) (w 0x210403f888e8057 0x444444033801a 0xac3fe827d0006 0x4400680948023)) (q (w 0x4404980830006 0x23f401c891a8057 0xae00880030056 0x3446280050a05) (w 0x3843f1889e800b 0x21c617876f0f4e 0x105c15686a5045a 0x160078569000a))) (q (q (w 0xac00282770479 0x1600880090006 0xab44e480e70c31 0x221c444866b0057) (w 0x160018011000a 0x21c3ba4011804a 0x9e40a082ad0076 0x140018011036e)) (q (w 0x9633580948023 0x24c00a80850f2e 0x1dba00ac0d3001a 0xa74617889f00c6) (w 0x246c46280730f2e 0x541168569001a 0x1da01cc00f0d4a 0xab401d802d010e))))) (q (q (q (q (w 0x1a94004858b001a 0x140088015036e 0x222200ac00f0006 0x1400880150072) (w 0xf4a001c0030012 0xa40bd80a30bae 0x179c00687110026 0x147400780030866)) (q (w 0x131c449878712aa 0x17e4006802100b6 0x3c36685df0bce 0x343ac825a800b) (w 0x24172808e8013 0x262198247015a 0x2417b80dd04b9 0x1c440148247015a))) (q (q (w 0x3a004c433001a 0x1472008c84716c6 0xc36680050012 0x2ec4e5400584f2) (w 0x21c022825714fe 0x2d5403d4015831e 0x12a00ac0150e8a 0x258c3a0801515aa)) (q (w 0x16c3c48791074a 0x17e400680210302 0x71c01b40158bbe 0xb600688410066) (w 0x116c21780e5108d 0x3c228807f059e 0xd7406288948067 0x4c01b817b1ca6)))) (q (q (q (w 0x179c019883d111a 0xb43c387210982 0x1144594878912c6 0x1fe2009c00f0bbe) (w 0x5438280130082 0x443fc4013801a 0xb4009800b006e 0x2ca43c3878912c6)) (q (w 0x3400a84510e0a 0x9e400785df0bce 0x2212002c003000a 0x114401b800b0012) (w 0x21cc605829907a6 0xc451883b00fe 0x131c3e6861f0bce 0x3c006800510ee))) (q (q (w 0x9ec17f4005800e 0x7448b4007800a 0x46216802a8017 0xc00280071112) (w 0xa9c5a840058086 0x10cc40989151186 0xa64001800d084e 0x14049807f113e)) (q (w 0x4440028056800f 0xc436680290e22 0x21401b88131186 0x227c0258299000e) (w 0xc006809300fe 0xaac13b8007800a 0x1a40034013800a 0x107c00984c501da)))))))) (q (q (q (q (w 0x1e007800709ea 0x32c04280831235 0x2312009c0050006 0x177200ac00d0a06) (w 0x1c06580130a06 0x3c2003c0050006 0x1c2c5800904ee 0x2600288130006)) (q (w 0x87c3ea80bf0239 0x6343b082f70eae 0x1422d84590886 0x76007800308a2) (w 0x5cc51e801f00cd 0x47200fc00f0006 0xa0c0c581d5008e 0x1cac37086eb04d6))) (q (q (w 0x17d400f842f07c2 0x93c388800308a2 0x230c190807f113e 0xb5c007800d000a) (w 0x1c00e82b70aba 0x3446183ef0006 0x1440988f1018e 0x1fc44f817b0c2a)) (q (w 0x24a004c0050012 0x14409800904ee 0x26001800709de 0x240098a6b0bb9) (w 0x1e001800708a2 0x13ba004c0030021 0x1a9400488890b72 0x228c02988770ffa)))) (q (q (q (w 0xc0068007110e 0x2e408f4003800a 0xc00d8003000a 0xec04387628007) (w 0x22e2002c8f3055a 0x36c40180078b5e 0x177c27a829b083e 0x2600680210d4a)) (q (w 0x9f40c5808b10a5 0x20ac39386b70736 0x23cc21a860b0b9a 0x162c2908019102a) (w 0x9f44014011801e 0x2022009c00d1082 0xf4675801984fa 0x265c04380131bda))) (q (q (w 0x4422482ad0106 0x26007800d0012 0x91c3a284630cd1 0x1d040d187110222) (w 0x12dc3e588031182 0xf4c1d880db0f46 0x13d414d841f15a6 0x1a94006860f0bbe)) (q (w 0x4600785ed0006 0x5c2e2809f00b1 0x1840568e3100be 0x1c44088808b048e) (w 0x13c00bc003001a 0x760088521102a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1376296),(1,182),(2,10268672086),(3,4056796395283524515850286253973529),(4,9482743430165704941665),(5,140753595498608),(6,201),(7,102),(8,77376860837560555158642776),(9,92369178271816),(10,17180885064),(11,1153054007100637311),(12,83571004588073),(13,2039961),(14,77380144470596765654720600),(16,9150485864056416378969),(17,126035202730833546368622621),(18,77682671289578384616521825),(19,2040049),(23,1022593785491989468757877252169),(24,309519165554746328059786534937),(26,594271670756336478298403315741),(33,153),(36,60452526552253702544875617),(37,327708),(38,74962255825285519703285833),(40,140749770309743),(42,1860056471602651209),(46,900812294652502148),(50,842273746907545628),(51,15839297700),(53,918811848412078109),(54,16175177933),(56,2535600817613557697233934602436653),(58,1351813),(60,132507057758304),(62,15570862244),(63,1532073),(66,17181909161),(67,1540259),(68,13758660749),(73,11275272232),(74,9298059802902398959713),(75,16712007806),(76,16644350072),(80,140750106321022),(86,132502963691656),(88,41376278165200790216247819225927098409),(89,337599987361042840733392411745464791441449),(97,16643981340),(100,688312495490894232518423412759),(101,141295700902008),(102,1153022121196109864),(103,10604445847),(106,1253509),(109,38388007003769042037710908),(110,109961968525449),(111,812122821726034709945124069384),(116,140745944514588),(117,477431043625361412),(121,17181941993),(124,17181401271),(126,1135017063770464328),(130,148),(132,15571034276),(133,16174768224),(139,14093884494341919203351),(141,1135007722753736828),(142,1116986177217396856),(143,16644210808),(148,132503769112672),(168,132503433322622),(199,1548316),(224,12282306713),(242,99139185734528023141212233),(247,8892308039558390743136),(254,1153022120592130144),(276,109959283679257),(286,83571205996568),(308,11275542568),(310,9445588750285617283224),(313,846806301352297991174099755081),(323,11585001168741595570202),(341,83570937692184),(362,12819292286),(372,1080973868778971177),(378,140753663123639),(382,13208400238713586081830),(387,2535581006340987691637493727600681),(412,812120101642940573180854738952),(419,1711436585126035516),(420,9298244473028988600416),(425,109959216758856),(426,783718705347731559),(461,108203325431499792375685158),(489,2535603294400404379152103252656157),(508,2576175538829722858174211936452656),(530,314473344264638476052802822182),(531,17249017982),(534,17249050750),(537,17248952446),(552,17248010336),(556,140753461821566),(565,1153025966668111967),(567,9445732885817342558304),(568,9445732885816805687392),(569,12138421519646854815766),(590,1253404),(634,28),(656,2072817),(657,72844274606351017906864224),(658,8892087331836406792217),(696,314474553374970576212446281773),(721,8389107771),(740,900786452437868616),(777,12819292304),(789,4464575984432985718806),(801,37178933560668825362038822),(802,14020097521899197530172),(827,17248952416),(830,15053106174029839482925),(850,44),(852,3350807),(868,124828343131203855220138054),(870,16107044904),(882,3383611),(885,3547451),(898,109961364316249),(902,3514711),(904,1384613),(912,3383639),(919,109962035494984),(939,11678261344),(960,138549337817212),(979,3383679),(995,1540265),(997,900812292571865191),(1006,106390084249003342296588320),(1027,108203546837467422681276486),(1052,136347495350312),(1069,7010587002959645909144),(1097,113643491687329514818117705),(1103,12483231802),(1150,2039904),(1151,1085471975613513824),(1173,106389051204313617468227613),(1194,3383655),(1201,3416445),(1204,16643973223),(1216,106390158035981836828803097),(1223,136902620389448),(1233,2535603292888472296343975930331168),(1267,136350314561656),(1274,1135009364772757533),(1278,1116958684258836505),(1310,1080995318114664551),(1314,2072672),(1322,94905362591999278646181930),(1339,1343621),(1356,2535603292889062664220725840674864),(1411,824251651480608791),(1428,13872496542763753201752),(1450,14020088508101597437981),(1544,15237474524030059487254),(1640,141303955193942),(1653,4685981958111478079561),(1662,136345952133193),(1767,45943867127314020116799512),(1775,1116958685198360647),(1795,136350314700920),(1816,12282306708)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2446910 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x7e007800d0091 0x4c6758019108d 0x4400e800b003e 0x3c00680210012) (w 0x2e044806a8013 0x464c080550e71 0x34461841f11e2 0x240618813026a)) (q (w 0x246c290804c8027 0x3400488c30026 0x263c0034009801e 0x2427a86a51006) (w 0x446684007801a 0x1a9414d81350062 0xaaa009c4f5083e 0x17e400380131b9e))) (q (q (w 0x2c2003c00f0012 0x3c2fc86a5001a 0x23bc09a80108027 0x9c27a841f0556) (w 0x3e444f85a30026 0xc00380850126 0x4c18380090bf2 0x227c2d184f5083e)) (q (w 0x181407c8093096e 0x17e43528007010a 0x92003c0030012 0x1c00485f9001a) (w 0x181407980948023 0x242fc80070022 0x1cba003c043001a 0x3446282ad010e)))) (q (q (q (w 0x194447400981aa 0xa4c14d82970f8e 0x3407e88c100e2 0x187c00380030d4a) (w 0x4600785df0bce 0x13d401a8b550d99 0x131c449878912c6 0x179c352800d0022)) (q (w 0xbda009c00f0bbe 0x91c0568e3101ba 0x190a00ec003001a 0x743e583d300a2) (w 0x10cc17a80e913ea 0x342f380210026 0x9bc0c586a504c2 0x187c001800705aa))) (q (q (w 0x2ac0824013801e 0x23c460886ab01b2 0x230c1fa8135007e 0x4c06188391026) (w 0x9c40608261001a 0x3c001800705aa 0x231431588f28027 0x9bc0c5800d085a)) (q (w 0xc16a82710182 0x33200ec00f000e 0xab440a827d0236 0x4c001801d0142) (w 0xab4050401d800e 0x4c00e891b0196 0x2a62009c0070006 0x14cc11689a308d6))))) (q (q (q (q (w 0x200c1a9898f026a 0x12dc16a86a5001a 0xf9404280cd012e 0x227c30a82930c0e) (w 0x63c20f85f901f2 0x1c00984270142 0x14a4075401d8006 0x1f744958347015e)) (q (w 0x1ce43cc80d90672 0x23bc60886ab0e0e 0x1a944088135007e 0x9c16a82710182) (w 0x2140668097096e 0x107c149860707ca 0x4c21380a1031e 0x3c00e8003000e))) (q (q (w 0x1a9420f801d060e 0x2140668097096e 0x109c050818f0526 0x7600180070026) (w 0xfc479847301bd 0x245c00a8815074a 0x3cc06683e5003a 0x109c04b80850c0e)) (q (w 0x9c40608013004e 0x3c001800705aa 0x230c2e480108027 0x1c0098151001a) (w 0x1c447740118006 0x2cc00785df0c56 0x4467e800f12d2 0x9c4060826f0316)))) (q (q (q (w 0x70413482e905aa 0x107c0038151001a 0x1a94009849d0536 0x4c00d800f0006) (w 0x62c31580ca8023 0x2413880c104de 0x1c16a8011000a 0x5600780130006)) (q (w 0xd5451e81e500cd 0x1164156821f122e 0x304438380150142 0x44004800507ce) (w 0x30400981c102a2 0x1c16a826f04e2 0x12a002c00f0006 0x2ca411687890046))) (q (q (w 0x3c2ef86a50ae2 0x19dc00b8524800f 0x230c11480071182 0x26002800d1006) (w 0x46408827d0d99 0x1a009c0050cee 0x3400980078e0a 0x14cc6ef83f88027)) (q (w 0x24541748015845a 0x13d414d80131072 0x1a94130800d0cee 0x3c00480050006) (w 0x45c06482868027 0x3044212839b0d52 0xbf43ff88090cfa 0x14085826104fa)))))) (q (q (q (q (q (w 0x255437284190002 0x191400b87870f4e 0x17b42ff878912c6 0x1a9414d80db0bbe) (w 0x4c00484c70006 0x6200dc00f09ea 0x1c8400d818b04e6 0x177c2f685ff0f0e)) (q (w 0x2426380170002 0x1c1400780030026 0x340038011001a 0xb8c17285228003) (w 0x1400181290c26 0x4242dd81ee800f 0x14001846f08e2 0x1e41ea80668023))) (q (q (w 0x6a412e87570022 0x75408e809913ce 0xf6c217863b14aa 0x255425284a70bb6) (w 0x132c2f686e50e42 0x42c44f82611072 0x3c19080050006 0x23fc42d82f68023)) (q (w 0x1b42d9806b000e 0x954703806700fa 0x1c1c19c8301020a 0xfc26586a50022) (w 0x23c400281291026 0x20e40db800d00ba 0x46007800304c2 0x1a9200cc26d0005)))) (q (q (q (w 0x17b4364400b8016 0x6200dc00f0006 0x2c03e80070b66 0xc0408f825500ce) (w 0x62c00d87070672 0x6dc006805d0022 0x20e4409803f0996 0x14001812904c2)) (q (w 0x1e00788f10642 0x1c005c07514ed 0x1a9427a829b0026 0x2452003c0090002) (w 0x20e426586a5002a 0x46007800304c2 0x204c00889fd000d 0x2427a829b0002))) (q (q (w 0x600288fd0d4a 0x9c422881fd019d 0x1e002800305aa 0xd22000c0430002) (w 0x145228677002e 0x2c1c1ef40098002 0x1d74375870d14aa 0x17342e788070ebe)) (q (w 0xc8401787870bfe 0x67c0b081d511e6 0x1fc45089f50f02 0x245c13e88530e22) (w 0x8a4263800b0012 0x291427a891b118a 0xc352800d11fa 0x17b40008005047a))))) (w 0x218007001e 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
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
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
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
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h28 h64 h73 h90 h96 h105 h107 h109
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2446910 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3946,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1128,(R u106 Z2263 106),Z3095⟩,⟨⟨(R u71 Z330 71),Z4044,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1468,Z2511,Z3321⟩,⟨⟨Z675,Z4152,Z675,Z675⟩,Z1712,Z2690,Z3645⟩,⟨Z906,(R u101 Z1941 101),Z2843,Z3837⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3966,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u71 Z1175 71),Z2349,(R Z3179 u64 64)⟩,⟨⟨(R u71 Z368 71),Z4063,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u96 Z1530 96),Z2615,Z3390⟩,⟨(R u71 Z739 71),Z1773,Z2754,Z3716⟩,⟨Z947,Z2026,(R Z2885 u64 64),Z3877⟩⟩,⟨⟨⟨Z163,Z3987,Z163,Z163⟩,(R u96 Z1222 96),Z2406,(R Z3234 u64 64)⟩,⟨⟨Z493,Z4110,Z493,Z493⟩,Z1569,Z2652,Z3505⟩,⟨Z791,Z1860,Z2784,Z3762⟩,⟨Z1000,Z2059,Z2908,Z3901⟩⟩,⟨⟨⟨Z264,Z4007,Z264,Z264⟩,Z1341,Z2465,Z3298⟩,⟨⟨(R Z595 u92 92),Z4128,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1605,Z2674,Z3579⟩,⟨(R (R Z859 u89 89) u113 113),Z1905,Z2805,Z3801⟩,⟨Z1062,Z2195,(R u57 Z2948 57),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3952 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1145 7),Z2267,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z334,Z4048,Z334,Z334⟩,Z1472,Z2564,Z3338⟩,⟨⟨Z700,Z4156,Z700,Z700⟩,Z1731,Z2696,Z3654⟩,⟨Z913,(R u37 (R u7 Z1971 7) 37),Z2858,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3972 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1189,(R u106 Z2372 106),Z3183⟩,⟨⟨(R Z410 u41 41),Z4089,(R Z410 u41 41),(R Z410 u41 41)⟩,(R u96 (R u90 Z1537 90) 96),Z2627,Z3430⟩,⟨(R u71 Z746 71),(R (R Z1813 u97 97) u107 107),Z2762,Z3722⟩,⟨Z954,Z2030,Z2889,Z3881⟩⟩,⟨⟨⟨Z181,Z3992,Z181,Z181⟩,Z1227,Z2435,Z3257⟩,⟨⟨Z514,(R Z4116 u107 107),Z514,Z514⟩,(R u96 Z1580 96),Z2656,Z3514⟩,⟨(R u96 Z800 96),Z1868,Z2791,Z3775⟩,⟨(R Z1017 u92 92),(R u106 (R u105 Z2147 105) 106),(R u57 Z2914 57),Z3907⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4012,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1358,Z2474,Z3302⟩,⟨⟨Z602,(R Z4140 u107 107),Z602,Z602⟩,(R u96 Z1646 96),Z2678,Z3593⟩,⟨Z871,(R u37 Z1910 37),Z2811,Z3823⟩,⟨Z1076,Z2229,(R u57 Z3002 57),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3956,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1161 71),(R Z2299 u41 41),(R u57 Z3110 57)⟩,⟨⟨(R u7 Z344 7),Z4054,(R u7 Z344 7),(R u7 Z344 7)⟩,(R (R Z1499 u89 89) u125 125),(R (R Z2588 u113 113) u122 122),Z3352⟩,⟨⟨(R u7 Z714 7),Z4160,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1750,Z2700,Z3663⟩,⟨Z926,(R u101 (R u71 Z1997 71) 101),Z2863,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3976,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1201,Z2383,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u90 Z478 90),Z4097,(R u90 Z478 90),(R u90 Z478 90)⟩,(R u90 Z1543 90),(R (R Z2644 u113 113) u123 123),Z3458⟩,⟨Z758,Z1829,Z2767,Z3752⟩,⟨Z966,Z2035,Z2897,Z3885⟩⟩,⟨⟨⟨Z185,Z3996,Z185,Z185⟩,(R u57 Z1253 57),Z2442,(R Z3262 u123 123)⟩,⟨⟨(R (R Z545 u73 73) u107 107),Z4120,(R (R Z545 u73 73) u107 107),(R (R Z545 u73 73) u107 107)⟩,(R u96 Z1584 96),Z2660,Z3531⟩,⟨(R u96 Z804 96),(R u37 Z1875 37),Z2795,Z3782⟩,⟨(R Z1021 u92 92),(R u106 Z2156 106),(R u57 Z2919 57),Z3916⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4016,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2485,(R u96 Z3306 96)⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u109 109),(R Z4144 u107 107),(R (R (R Z647 u69 69) u73 73) u109 109),(R (R (R Z647 u69 69) u73 73) u109 109)⟩,(R u96 (R Z1654 u92 92) 96),Z2682,Z3620⟩,⟨Z894,(R u101 Z1932 101),Z2824,Z3827⟩,⟨Z1098,Z2233,(R u57 Z3012 57),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3960,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1169 71),Z2339,(R u57 Z3117 57)⟩,⟨⟨(R u71 Z364 71),Z4059,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1510,(R Z2593 u122 122),Z3384⟩,⟨⟨(R u7 Z725 7),Z4164,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u106 Z1755 106),(R u101 Z2729 101),Z3689⟩,⟨Z940,Z2022,Z2875,Z3873⟩⟩,⟨⟨⟨Z158,Z3980,Z158,Z158⟩,(R u96 Z1213 96),Z2392,Z3229⟩,⟨⟨(R u106 (R u90 Z482 90) 106),(R Z4106 u107 107),(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,Z1564,Z2648,Z3479⟩,⟨Z776,Z1842,Z2773,Z3758⟩,⟨Z971,Z2054,Z2903,Z3897⟩⟩,⟨⟨⟨Z189,Z4001,Z189,Z189⟩,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),(R Z2458 u64 64),(R u96 Z3294 96)⟩,⟨⟨Z568,Z4124,Z568,Z568⟩,(R u96 Z1589 96),Z2664,Z3572⟩,⟨Z833,(R u101 Z1889 101),Z2801,Z3787⟩,⟨Z1028,Z2177,(R u57 Z2925 57),(R Z3923 u107 107)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4039,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u28 Z1403 28),(R u57 Z2493 57),Z3311⟩,⟨⟨Z656,Z4148,Z656,Z656⟩,(R u96 (R Z1658 u92 92) 96),Z2686,Z3639⟩,⟨(R u90 Z901 90),(R u101 Z1937 101),Z2834,Z3831⟩,⟨Z1109,Z2243,Z3052,Z3940⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3948,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u7 Z1137 7),(R u106 Z2264 106),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z331 71),Z4045,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1469,Z2541,Z3322⟩,⟨⟨Z676,Z4153,Z676,Z676⟩,Z1724,Z2691,Z3649⟩,⟨(R u90 Z907 90),Z1957,Z2850,Z3840⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3968,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1182,(R u106 Z2366 106),(R Z3180 u64 64)⟩,⟨⟨(R u71 Z370 71),Z4064,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u90 Z1531 90),Z2616,Z3397⟩,⟨(R u71 Z740 71),Z1787,Z2755,Z3718⟩,⟨Z948,Z2027,Z2886,Z3878⟩⟩,⟨⟨⟨Z164,Z3988,Z164,Z164⟩,(R u96 Z1223 96),Z2418,(R Z3235 u64 64)⟩,⟨⟨Z497,Z4111,Z497,Z497⟩,Z1571,Z2653,Z3506⟩,⟨(R u96 Z794 96),Z1865,Z2786,Z3763⟩,⟨Z1003,Z2061,Z2909,Z3902⟩⟩,⟨⟨⟨Z267,(R Z4009 u107 107),Z267,Z267⟩,(R u28 Z1346 28),Z2468,(R u96 Z3299 96)⟩,⟨⟨(R Z596 u92 92),Z4129,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u96 Z1634 96),Z2675,Z3583⟩,⟨Z864,(R u37 Z1906 37),Z2806,Z3806⟩,⟨(R Z1072 u69 69),(R Z2196 u41 41),(R u57 Z2951 57),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3953,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u7 Z1146 7),Z2268,(R (R Z3103 u92 92) u123 123)⟩,⟨⟨(R u7 Z338 7),Z4049,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1495 u89 89) u125 125),Z2565,Z3339⟩,⟨⟨Z701,Z4157,Z701,Z701⟩,(R Z1734 u42 42),Z2697,Z3656⟩,⟨Z917,(R u37 (R u7 Z1973 7) 37),Z2859,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3973,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1194,(R u106 Z2374 106),(R Z3184 u64 64)⟩,⟨⟨Z440,Z4091,Z440,Z440⟩,(R u96 (R u90 Z1538 90) 96),(R (R Z2641 u113 113) u123 123),Z3432⟩,⟨(R u71 Z748 71),(R (R Z1817 u97 97) u107 107),Z2764,Z3724⟩,⟨Z958,Z2031,Z2892,Z3882⟩⟩,⟨⟨⟨Z182,Z3993,Z182,Z182⟩,(R u96 Z1228 96),Z2436,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z519,(R Z4117 u107 107),Z519,Z519⟩,(R u96 Z1581 96),Z2657,Z3515⟩,⟨(R u96 Z801 96),Z1869,Z2792,Z3776⟩,⟨(R Z1018 u92 92),(R u106 (R u105 Z2148 105) 106),(R u57 Z2915 57),Z3908⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4013,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1367,Z2479,(R u96 Z3303 96)⟩,⟨⟨Z605,(R Z4141 u107 107),Z605,Z605⟩,(R u96 Z1647 96),Z2679,Z3596⟩,⟨Z877,(R u37 Z1912 37),Z2813,Z3824⟩,⟨Z1077,Z2230,(R u57 Z3003 57),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3957,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1163 71),Z2329,(R u57 Z3111 57)⟩,⟨⟨Z360,Z4055,Z360,Z360⟩,Z1500,(R (R Z2589 u113 113) u122 122),Z3353⟩,⟨⟨(R u7 Z720 7),Z4161,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u106 Z1752 106),(R u37 Z2703 37),Z3665⟩,⟨Z932,(R u101 (R u71 Z1999 71) 101),Z2865,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3977,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1203 u32 32),Z2385,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u106 Z479 106),Z4099,(R u106 Z479 106),(R u106 Z479 106)⟩,(R u90 Z1544 90),(R Z2645 u123 123),Z3463⟩,⟨Z762,Z1836,Z2768,Z3753⟩,⟨Z968,Z2048,Z2898,Z3886⟩⟩,⟨⟨⟨Z186,Z3997,Z186,Z186⟩,(R u57 Z1254 57),Z2444,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z546,Z4121,Z546,Z546⟩,(R u96 Z1585 96),Z2661,Z3534⟩,⟨Z806,(R u37 Z1879 37),Z2796,Z3783⟩,⟨(R Z1022 u92 92),(R u106 Z2158 106),(R u57 Z2920 57),Z3918⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4034,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2486,(R u96 Z3308 96)⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u109 109),(R Z4145 u107 107),(R (R (R Z651 u69 69) u73 73) u109 109),(R (R (R Z651 u69 69) u73 73) u109 109)⟩,(R u96 (R Z1655 u92 92) 96),Z2683,Z3632⟩,⟨(R u90 Z895 90),(R u101 Z1933 101),Z2829,Z3828⟩,⟨Z1101,Z2240,(R u57 Z3013 57),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3961,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1171 71),Z2343,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z365 71),Z4060,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1520,Z2594,Z3385⟩,⟨⟨Z728,Z4165,Z728,Z728⟩,(R u106 Z1758 106),(R u101 Z2736 101),Z3690⟩,⟨Z943,Z2023,(R Z2880 u64 64),Z3874⟩⟩,⟨⟨⟨Z159,Z3982,Z159,Z159⟩,Z1215,Z2394,Z3231⟩,⟨⟨(R u90 Z483 90),Z4107,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1565,Z2649,Z3498⟩,⟨(R Z779 u32 32),Z1843,Z2780,Z3759⟩,⟨Z977,Z2055,Z2904,Z3898⟩⟩,⟨⟨⟨Z190,Z4003,Z190,Z190⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R Z2460 u64 64),Z3295⟩,⟨⟨Z576,Z4125,Z576,Z576⟩,Z1592,Z2665,Z3574⟩,⟨(R u65 Z840 65),(R u101 Z1892 101),Z2802,Z3789⟩,⟨Z1032,(R Z2191 u41 41),(R u57 Z2927 57),(R Z3924 u107 107)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4040,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u28 Z1404 28),(R u57 Z2497 57),Z3317⟩,⟨⟨Z657,Z4149,Z657,Z657⟩,(R u37 (R u1 Z1666 1) 37),Z2687,Z3641⟩,⟨Z903,(R u101 Z1938 101),Z2837,Z3832⟩,⟨Z1111,(R u106 Z2260 106),(R u28 Z3067 28),Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3949,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1139 7),(R u106 Z2265 106),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 Z332 71),Z4046,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1470,Z2562,Z3328⟩,⟨⟨Z678,Z4154,Z678,Z678⟩,Z1725,Z2692,Z3651⟩,⟨(R u90 Z908 90),Z1958,Z2855,Z3854⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3969,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1183,(R u106 Z2367 106),(R Z3181 u64 64)⟩,⟨⟨Z386,Z4079,Z386,Z386⟩,(R u90 Z1532 90),Z2618,Z3408⟩,⟨(R u71 Z742 71),Z1788,Z2757,Z3719⟩,⟨Z950,Z2028,Z2887,Z3879⟩⟩,⟨⟨⟨Z178,Z3989,Z178,Z178⟩,(R u96 Z1225 96),(R (R Z2430 u107 107) u109 109),(R Z3236 u64 64)⟩,⟨⟨Z500,Z4112,Z500,Z500⟩,Z1572,Z2654,Z3509⟩,⟨(R u96 Z796 96),Z1866,Z2788,Z3764⟩,⟨Z1006,(R u106 (R u105 Z2144 105) 106),Z2910,Z3905⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4010,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u28 Z1347 28),Z2470,(R u96 Z3300 96)⟩,⟨⟨(R Z597 u92 92),Z4130,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u96 Z1635 96),Z2676,Z3589⟩,⟨Z865,(R u37 Z1908 37),Z2807,Z3820⟩,⟨(R Z1073 u69 69),Z2223,(R u57 Z3000 57),Z3929⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3954,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,(R u7 Z1148 7),Z2269,(R (R Z3104 u92 92) u122 122)⟩,⟨⟨(R u7 Z341 7),Z4051,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1496 u89 89) u125 125),Z2567,Z3341⟩,⟨⟨Z704,Z4158,Z704,Z704⟩,(R Z1737 u42 42),Z2698,Z3658⟩,⟨Z921,(R u37 (R u7 Z1974 7) 37),Z2860,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3974,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1195,(R Z2379 u109 109),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z441,Z4093,Z441,Z441⟩,(R u96 (R u90 Z1539 90) 96),(R (R Z2642 u113 113) u123 123),Z3437⟩,⟨(R u71 Z749 71),Z1818,Z2765,Z3733⟩,⟨Z961,Z2033,Z2895,Z3883⟩⟩,⟨⟨⟨Z183,Z3994,Z183,Z183⟩,Z1231,Z2437,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z525,Z4118,Z525,Z525⟩,(R u96 Z1582 96),Z2658,Z3525⟩,⟨Z802,Z1870,Z2793,Z3778⟩,⟨Z1019,(R u106 (R u105 Z2150 105) 106),(R u57 Z2916 57),Z3913⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4014,(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1388 u89 89) u92 92),Z2482,Z3304⟩,⟨⟨Z609,(R Z4142 u107 107),Z609,Z609⟩,(R u96 Z1648 96),Z2680,Z3610⟩,⟨Z883,(R u37 Z1913 37),Z2815,Z3825⟩,⟨Z1087,Z2231,(R u57 Z3010 57),Z3933⟩⟩⟩,⟨⟨⟨⟨Z61,Z3958,Z61,Z61⟩,(R u71 Z1165 71),Z2332,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z361 71),(R Z4057 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1508,(R (R Z2591 u113 113) u122 122),Z3372⟩,⟨⟨(R u7 Z722 7),Z4162,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u106 Z1753 106),(R u37 Z2712 37),Z3670⟩,⟨Z935,(R u101 (R u71 Z2000 71) 101),Z2869,Z3866⟩⟩,⟨⟨⟨Z141,Z3978,Z141,Z141⟩,(R Z1207 u32 32),Z2388,Z3211⟩,⟨⟨(R u90 Z480 90),Z4103,(R u90 Z480 90),(R u90 Z480 90)⟩,(R u90 Z1545 90),(R (R Z2646 u113 113) u123 123),Z3472⟩,⟨Z771,Z1839,Z2771,Z3756⟩,⟨Z969,Z2049,Z2900,Z3895⟩⟩,⟨⟨⟨Z187,Z3998,Z187,Z187⟩,(R u90 Z1331 90),(R Z2456 u64 64),Z3291⟩,⟨⟨Z551,Z4122,Z551,Z551⟩,(R u96 Z1586 96),Z2662,Z3545⟩,⟨Z811,(R u37 Z1880 37),Z2798,Z3784⟩,⟨Z1023,(R u106 Z2161 106),(R u57 Z2922 57),Z3919⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4036,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1392 u92 92) u123 123),Z2487,(R u96 Z3309 96)⟩,⟨⟨Z652,(R Z4146 u107 107),Z652,Z652⟩,(R u96 Z1656 96),Z2684,Z3633⟩,⟨Z897,(R u101 Z1934 101),Z2832,Z3829⟩,⟨Z1102,Z2241,(R u57 Z3014 57),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3963,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1172 71),Z2344,(R u57 Z3123 57)⟩,⟨⟨(R u71 Z366 71),Z4061,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u96 (R u90 Z1527 90) 96),Z2600,Z3386⟩,⟨⟨(R u71 Z733 71),Z4166,(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1761 u97 97),(R u101 Z2742 101),Z3691⟩,⟨Z944,Z2024,(R Z2881 u64 64),Z3875⟩⟩,⟨⟨⟨Z160,Z3983,Z160,Z160⟩,(R u96 Z1217 96),Z2401,(R Z3232 u64 64)⟩,⟨⟨(R u106 (R u90 Z485 90) 106),Z4108,(R u106 (R u90 Z485 90) 106),(R u106 (R u90 Z485 90) 106)⟩,Z1566,Z2650,Z3500⟩,⟨(R u96 Z787 96),Z1844,Z2781,Z3760⟩,⟨Z993,Z2056,Z2906,Z3899⟩⟩,⟨⟨⟨Z191,Z4005,Z191,Z191⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),(R Z2461 u64 64),Z3296⟩,⟨⟨Z583,Z4126,Z583,Z583⟩,Z1597,Z2666,Z3575⟩,⟨(R u65 Z843 65),(R u101 Z1896 101),Z2803,Z3791⟩,⟨(R Z1049 u5 5),(R Z2193 u41 41),(R u57 (R Z2929 u41 41) 57),Z3925⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4042 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u28 Z1414 28),(R u57 Z2499 57),Z3318⟩,⟨⟨Z667,Z4150,Z667,Z667⟩,(R u37 (R u1 Z1672 1) 37),Z2688,Z3642⟩,⟨(R u90 Z904 90),(R u101 Z1939 101),Z2839,Z3833⟩,⟨Z1123,(R u106 Z2261 106),(R u28 Z3068 28),Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3950,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u7 Z1141 7),Z2266,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4047,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1471,Z2563,Z3331⟩,⟨⟨Z685,Z4155,Z685,Z685⟩,Z1728,Z2693,Z3652⟩,⟨(R u90 Z910 90),(R u37 (R u7 Z1962 7) 37),Z2856,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3970,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1186,(R u106 Z2368 106),(R Z3182 u64 64)⟩,⟨⟨(R u1 Z398 1),(R Z4087 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u90 Z1533 90),Z2619,Z3410⟩,⟨(R u71 Z745 71),Z1791,Z2760,Z3721⟩,⟨Z952,Z2029,Z2888,Z3880⟩⟩,⟨⟨⟨Z179,(R Z3991 u107 107),Z179,Z179⟩,(R u96 Z1226 96),(R (R Z2434 u107 107) u109 109),Z3237⟩,⟨⟨Z503,Z4113,Z503,Z503⟩,(R Z1574 u32 32),Z2655,Z3510⟩,⟨(R u96 Z798 96),Z1867,Z2790,Z3769⟩,⟨Z1009,(R u106 (R u105 Z2145 105) 106),Z2911,Z3906⟩⟩,⟨⟨⟨Z290,Z4011,Z290,Z290⟩,(R u28 Z1349 28),Z2472,Z3301⟩,⟨⟨(R Z598 u92 92),Z4131,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u96 Z1636 96),Z2677,Z3591⟩,⟨Z868,(R u37 Z1909 37),Z2808,Z3821⟩,⟨(R Z1075 u69 69),Z2228,(R u57 Z3001 57),Z3930⟩⟩⟩,⟨⟨⟨⟨Z35,Z3955,Z35,Z35⟩,(R u7 Z1149 7),(R u37 Z2278 37),(R u57 Z3106 57)⟩,⟨⟨(R u7 Z343 7),Z4053,(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1498 u89 89) u125 125),Z2580,Z3351⟩,⟨⟨(R u7 Z713 7),Z4159,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u106 Z1749 106),Z2699,Z3661⟩,⟨Z924,(R u101 (R u71 Z1988 71) 101),Z2862,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3975,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1198,Z2382,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z451,Z4095,Z451,Z451⟩,(R u96 Z1541 96),(R Z2643 u113 113),Z3439⟩,⟨(R u71 Z751 71),Z1819,Z2766,Z3735⟩,⟨Z964,Z2034,Z2896,Z3884⟩⟩,⟨⟨⟨Z184,Z3995,Z184,Z184⟩,(R u57 Z1248 57),Z2440,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R (R Z541 u73 73) u107 107),Z4119,(R (R Z541 u73 73) u107 107),(R (R Z541 u73 73) u107 107)⟩,(R u96 Z1583 96),Z2659,Z3528⟩,⟨(R u96 Z803 96),(R u37 Z1873 37),Z2794,Z3780⟩,⟨(R Z1020 u92 92),(R u106 (R u105 Z2152 105) 106),(R u57 Z2918 57),Z3915⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4015,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2484,(R u96 Z3305 96)⟩,⟨⟨Z628,(R Z4143 u107 107),Z628,Z628⟩,(R u96 (R Z1653 u92 92) 96),Z2681,Z3613⟩,⟨(R u90 Z892 90),Z1931,Z2817,Z3826⟩,⟨Z1094,Z2232,(R u57 Z3011 57),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3959,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1167 71),Z2333,(R u57 Z3116 57)⟩,⟨⟨(R u71 Z362 71),Z4058,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1509,(R (R Z2592 u113 113) u122 122),Z3382⟩,⟨⟨(R u7 Z723 7),Z4163,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1754,Z2722,Z3675⟩,⟨Z938,Z2011,Z2871,Z3868⟩⟩,⟨⟨⟨Z156,Z3979,Z156,Z156⟩,(R u96 Z1210 96),Z2389,Z3226⟩,⟨⟨(R u106 Z481 106),Z4104,(R u106 Z481 106),(R u106 Z481 106)⟩,Z1553,Z2647,Z3477⟩,⟨Z773,Z1840,Z2772,Z3757⟩,⟨Z970,Z2051,Z2901,Z3896⟩⟩,⟨⟨⟨Z188,Z4000,Z188,Z188⟩,(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2457,Z3292⟩,⟨⟨(R u28 Z554 28),Z4123,(R u28 Z554 28),(R u28 Z554 28)⟩,(R u96 Z1588 96),Z2663,Z3550⟩,⟨(R u1 Z823 1),(R u37 (R Z1888 u5 5) 37),Z2799,Z3786⟩,⟨Z1025,(R (R u106 Z2169 106) u122 122),(R u57 Z2923 57),Z3920⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4038,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u28 Z1402 28),(R u57 Z2490 57),(R u96 Z3310 96)⟩,⟨⟨Z655,Z4147,Z655,Z655⟩,(R u96 (R Z1657 u92 92) 96),Z2685,Z3635⟩,⟨(R u90 Z899 90),(R u101 Z1936 101),Z2833,Z3830⟩,⟨Z1103,Z2242,(R u57 Z3015 57),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3964,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u71 Z1174 71),Z2345,Z3158⟩,⟨⟨(R u71 Z367 71),Z4062,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u96 Z1529 96),Z2606,Z3388⟩,⟨⟨(R u71 Z736 71),Z4167,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1765,Z2753,Z3696⟩,⟨Z945,Z2025,(R Z2884 u64 64),Z3876⟩⟩,⟨⟨⟨Z161,Z3985,Z161,Z161⟩,(R u96 Z1219 96),Z2404,(R Z3233 u64 64)⟩,⟨⟨(R u106 (R u90 Z486 90) 106),Z4109,(R u106 (R u90 Z486 90) 106),(R u106 (R u90 Z486 90) 106)⟩,Z1568,Z2651,Z3501⟩,⟨(R u96 Z790 96),Z1857,Z2783,Z3761⟩,⟨Z999,Z2057,Z2907,Z3900⟩⟩,⟨⟨⟨Z261,Z4006,Z261,Z261⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),Z2462,(R u96 Z3297 96)⟩,⟨⟨(R Z593 u92 92),Z4127,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1598,Z2667,Z3577⟩,⟨(R u65 Z849 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z2804,Z3792⟩,⟨Z1054,(R Z2194 u41 41),(R u57 Z2947 57),Z3926⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4043,(R u71 Z328 71),(R u71 Z328 71)⟩,(R (R u28 (R Z1415 u26 26) 28) u32 32),(R u57 Z2503 57),Z3319⟩,⟨⟨Z670,Z4151,Z670,Z670⟩,(R u37 (R u1 Z1678 1) 37),Z2689,Z3644⟩,⟨(R u90 Z905 90),(R u101 Z1940 101),Z2841,Z3835⟩,⟨Z1124,(R u106 Z2262 106),(R Z3073 u64 64),Z3944⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
