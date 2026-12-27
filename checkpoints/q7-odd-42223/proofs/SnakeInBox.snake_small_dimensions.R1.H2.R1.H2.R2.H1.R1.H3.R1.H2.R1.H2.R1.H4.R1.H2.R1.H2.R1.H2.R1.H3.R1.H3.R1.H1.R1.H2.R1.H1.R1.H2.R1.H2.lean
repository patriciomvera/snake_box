import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2472568 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3457393) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905424130181) (lf 12953575613) (lf 16040960235)) (node (node (lf 95118293082253) (lf 100065759117336) (lf 95118293082253) (lf 95118293082253)) (lf 97318390292645) (lf 6241787981) (lf 8523800679)) (node (node (lf 47832447049751) (lf 105565196386356) (lf 47832447049751) (lf 47832447049751)) (lf 30239992635415) (lf 66526963769369) (lf 3514795)) (node (node (lf 8191210140627843104918) (lf 139651399532616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 68723839311901) (lf 107598678076773038304280644) (lf 3359035))) (node (node (node (lf 11074084997) (lf 3219847) (lf 11074084997) (lf 11074084997)) (lf 56628540203047) (lf 13758963909) (lf 130307900350637)) (node (node (lf 1433759) (lf 98966515908636) (lf 1433759) (lf 1433759)) (lf 16040468655) (lf 14832738445) (lf 8389615677)) (node (node (lf 1269787) (lf 12214460470) (lf 1269787) (lf 1269787)) (lf 12953510041) (lf 12765696389844770185242) (lf 3440913)) (node (node (lf 87046201075363972919787536) (lf 15301640278) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 106115557138605) (lf 108203214755541699262988326) (lf 3211591))) (node (node (node (lf 1630343) (lf 11543830572) (lf 1630343) (lf 1630343)) (lf 26940786663461) (lf 1646665) (lf 140203773485287)) (node (node (lf 11879587985) (lf 98967321215016) (lf 11879587985) (lf 11879587985)) (lf 3288670225) (lf 123709085556937) (lf 140203706269886)) (node (node (lf 51129505521685) (lf 125356808634426) (lf 51129505521685) (lf 51129505521685)) (lf 1116998272919437480) (lf 1826911) (lf 3522845)) (node (node (lf 2617548835) (lf 139653412798566) (lf 2617548835) (lf 2617548835)) (lf 35738356244535) (lf 8121032807) (lf 3244369))) (node (node (node (lf 110512261177481) (lf 1106006) (lf 110512261177481) (lf 110512261177481)) (lf 58827831877675) (lf 128107132035209) (lf 974947)) (node (node (lf 10537345173) (lf 100067101294636) (lf 10537345173) (lf 10537345173)) (lf 3959840803) (lf 120960776175764) (lf 991329)) (node (node (lf 2214846487) (lf 13422362691) (lf 2214846487) (lf 2214846487)) (lf 104466155389082) (lf 123710025212113) (lf 3309867)) (node (lf 24741763391493) (lf 140200686117047) (lf 136904835916005) (lf 3391845)))) (node (node (node (node (lf 10872733828) (lf 3391859) (lf 10872733828) (lf 10872733828)) (lf 125906229436549) (lf 12953559217) (lf 1941613)) (node (node (lf 112711552966797) (lf 109961363914776) (lf 112711552966797) (lf 112711552966797)) (lf 130304812884133) (lf 5167947789) (lf 7986798647)) (node (node (lf 1253401) (lf 13893009460) (lf 1253401) (lf 1253401)) (lf 11437512784544503578646) (lf 15101272265) (lf 3211529)) (node (node (lf 35736342749209) (lf 15034081376) (lf 35736342749209) (lf 35736342749209)) (lf 68723570745373) (lf 107598678076773038304034852) (lf 3211583))) (node (node (node (lf 13221601413) (lf 3441021) (lf 13221601413) (lf 13221601413)) (lf 96218610196643) (lf 15369609413) (lf 130307497500845)) (node (node (lf 1187857) (lf 10469531676) (lf 1187857) (lf 1187857)) (lf 12819226791) (lf 647239) (lf 16980476092)) (node (node (lf 50031738724379) (lf 125356540198966) (lf 50031738724379) (lf 50031738724379)) (lf 16711606425) (lf 68725718491165) (lf 3490067)) (node (node (lf 123708011454623) (lf 17046683734) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472877) (lf 131407277777063) (lf 3408201))) (node (node (node (lf 40134925950981) (lf 12214919222) (lf 40134925950981) (lf 40134925950981)) (lf 10920940888539839889416) (lf 57729259986953) (lf 1144045712696787118)) (node (node (lf 1543675923) (lf 11274838056) (lf 1543675923) (lf 1543675923)) (lf 106114751766697) (lf 1008921229322191048) (lf 8523849793)) (node (node (lf 85837127663781805736230924) (lf 139650460008506) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1116998272785121432) (lf 52232909938719) (lf 3359011)) (node (lf 11208532131) (lf 35738356211743) (lf 66527500754985) (lf 3490135))) (node (node (node (lf 7379454313395251101828) (lf 15435874311) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 102816082665643) (lf 8560262142083443769480) (lf 811059)) (node (node (lf 12147990677) (lf 109962706092076) (lf 12147990677) (lf 12147990677)) (lf 11363464594523139899412) (lf 12618104419557713690646) (lf 3162371)) (node (node (lf 4228112411) (lf 15435874371) (lf 4228112411) (lf 4228112411)) (lf 35738222026781) (lf 8302034753247350751392) (lf 3522861)) (node (lf 55528088969221) (lf 105015911309471) (lf 136904835915945) (lf 3359079)))) (node (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (lf 8412526040113757855876) (lf 581699) (lf 8389501029)) (node (node (lf 647199) (lf 123155503644696) (lf 647199) (lf 647199)) (lf 8707709976289488486540) (lf 14027432133) (lf 16712016089)) (node (node (lf 10330573015638421454868) (lf 126455917625396) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12819292327) (lf 14564270233) (lf 3195149)) (node (node (lf 53328528777241) (lf 15436734566) (lf 53328528777241) (lf 53328528777241)) (lf 106115557187741) (lf 129757943210180) (lf 3440961))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (lf 127005875314855) (lf 1630279) (lf 1067481769849749676)) (node (node (lf 3288473609) (lf 10469687324) (lf 3288473609) (lf 3288473609)) (lf 3288719401) (lf 1695943) (lf 2089087)) (node (node (lf 10604478619) (lf 139650191573046) (lf 10604478619) (lf 10604478619)) (lf 12148088985) (lf 15101304989) (lf 3408153)) (node (node (lf 123705863938193) (lf 138553498501216) (lf 123705863938193) (lf 123705863938193)) (lf 139100905971869) (lf 1071984270166769830) (lf 3539273))) (node (node (node (lf 40134926082057) (lf 12886007872) (lf 40134926082057) (lf 40134926082057)) (lf 15637749927) (lf 99135164195684672269221896) (lf 892977)) (node (node (lf 29138736029715) (lf 11274993704) (lf 29138736029715) (lf 29138736029715)) (lf 797232803100295312) (lf 1777861) (lf 1040481)) (node (node (lf 121506572230805) (lf 13893107776) (lf 121506572230805) (lf 121506572230805)) (lf 94905178124558541550665754) (lf 123160269275294) (lf 3375401)) (node (lf 1351717) (lf 69823216705591) (lf 7047258153) (lf 3277149))) (node (node (node (lf 24740957921293) (lf 16912449543) (lf 24740957921293) (lf 24740957921293)) (lf 129205167055019) (lf 876623) (lf 8121131061)) (node (node (lf 17044108140563) (lf 123156845821996) (lf 17044108140563) (lf 17044108140563)) (lf 93091568025196665124454420) (lf 53332287348809) (lf 3252619)) (node (node (lf 86441664369572614550798358) (lf 13422420040) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723570860085) (lf 1013430876934635680) (lf 3473717)) (node (lf 95119098552483) (lf 140200551833775) (lf 128108474212521) (lf 3506535)))) (node (node (node (node (lf 2483200005) (lf 3473785) (lf 2483200005) (lf 2483200005)) (lf 30239724216359) (lf 55530236715013) (lf 7315497005)) (node (node (lf 1302673) (lf 138548666662936) (lf 1302673) (lf 1302673)) (lf 4228259887) (lf 14832738501) (lf 8523833403)) (node (node (lf 88520954912905) (lf 102266795671606) (lf 88520954912905) (lf 88520954912905)) (lf 12282405033) (lf 136904298930329) (lf 3244303)) (node (node (lf 53328528744465) (lf 16913129596) (lf 53328528744465) (lf 53328528744465)) (lf 139100906021045) (lf 1062977070777794724) (lf 3195205))) (node (node (node (lf 581639) (lf 10470088732) (lf 581639) (lf 581639)) (lf 6715398561535624495238) (lf 98531217821735768159698950) (lf 7449960551)) (node (node (lf 14026940557) (lf 136349911810076) (lf 14026940557) (lf 14026940557)) (lf 4362477613) (lf 6510223433) (lf 17114710238)) (node (node (lf 18143888236557) (lf 12482895930) (lf 18143888236557) (lf 18143888236557)) (lf 16711688361) (lf 16980353229) (lf 3522841)) (node (node (lf 123708011454609) (lf 138553766936676) (lf 123708011454609) (lf 123708011454609)) (lf 9298023808194401632412) (lf 7047274597) (lf 3260747))) (node (node (node (lf 110510650499205) (lf 647175) (lf 110510650499205) (lf 110510650499205)) (lf 8560081976655523119240) (lf 128107132035271) (lf 1007733)) (node (node (lf 29138736029701) (lf 136350717116456) (lf 29138736029701) (lf 29138736029701)) (lf 3557187619) (lf 1613973) (lf 8389599297)) (node (node (lf 8117414157133615939732) (lf 126456722931776) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 104466222637226) (lf 53332689952801) (lf 3506473)) (node (lf 29140078338083) (lf 106115691405495) (lf 8121032777) (lf 3440993))) (node (node (node (lf 9887797112474236461060) (lf 85772107743256) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1053944579064430763) (lf 1925327) (lf 8523817079)) (node (node (lf 47830836387863) (lf 138550008840236) (lf 47830836387863) (lf 47830836387863)) (lf 12148056213) (lf 48934106505241) (lf 3350935)) (node (node (lf 10671579287) (lf 125357748158536) (lf 10671579287) (lf 10671579287)) (lf 35738221977645) (lf 7181492323) (lf 3408183)) (node (lf 125906229436579) (lf 1581121) (lf 1117020816129196200) (lf 3285391))))) (node (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (lf 99517413499013) (lf 106115691421857) (lf 15906726059)) (node (node (lf 112710479126669) (lf 102264782405656) (lf 112710479126669) (lf 112710479126669)) (lf 97318390292621) (lf 7315529805) (lf 8523800663)) (node (node (lf 86871620378758) (lf 12080144436) (lf 86871620378758) (lf 86871620378758)) (lf 34638307581975) (lf 66526426767385) (lf 3547567)) (node (node (lf 1318945) (lf 704591) (lf 1318945) (lf 1318945)) (lf 33538661785629) (lf 107598678076773038304280612) (lf 3391803))) (node (node (node (lf 13221568645) (lf 3375485) (lf 13221568645) (lf 13221568645)) (lf 88858040197222780681601030) (lf 125907840344261) (lf 139104127639725)) (node (node (lf 1695903) (lf 100066027552796) (lf 1695903) (lf 1695903)) (lf 11745452199) (lf 15906480269) (lf 114852565098911132447113276)) (node (node (lf 32437673631771) (lf 13893025846) (lf 32437673631771) (lf 32437673631771)) (lf 16711688375) (lf 1810525) (lf 3358995)) (node (node (lf 106113677910173) (lf 15435874390) (lf 106113677910173) (lf 106113677910173)) (lf 106115557138589) (lf 108203214782563847118569510) (lf 3227975))) (node (node (node (lf 1122313) (lf 12080021511) (lf 1122313) (lf 1122313)) (lf 22542605918217) (lf 48933166964805) (lf 140203773485231)) (node (node (lf 14027071633) (lf 100066832859176) (lf 14027071633) (lf 14027071633)) (lf 97318524526761) (lf 114912724066449) (lf 8523849849)) (node (node (lf 85837127663781805736280084) (lf 126456320278586) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1116998272919437464) (lf 69825498701911) (lf 3440927)) (node (node (lf 2885984291) (lf 138555109113976) (lf 2885984291) (lf 2885984291)) (lf 35738356244527) (lf 7047274569) (lf 3359063))) (node (node (node (lf 110512261243017) (lf 15033171975) (lf 110512261243017) (lf 110512261243017)) (lf 10994736874783114616866) (lf 8560262142083443769540) (lf 974899)) (node (node (lf 10268876933) (lf 102266124582956) (lf 10268876933) (lf 10268876933)) (lf 3959840787) (lf 48934106488855) (lf 991297)) (node (node (lf 4228128799) (lf 647235) (lf 4228128799) (lf 4228128799)) (lf 1548349) (lf 123710025212065) (lf 3391789)) (node (lf 55528357437477) (lf 140200686117039) (lf 128108608659657) (lf 3424613)))) (node (node (node (node (lf 1089541) (lf 3424627) (lf 1089541) (lf 1089541)) (lf 6641602578041397330052) (lf 12953559201) (lf 7315742821)) (node (node (lf 918820095555379332) (lf 10201194520) (lf 918820095555379332) (lf 918820095555379332)) (lf 130303739076749) (lf 7315628109) (lf 7986667575)) (node (node (lf 13745439023113) (lf 12080300084) (lf 13745439023113) (lf 13745439023113)) (lf 11437512780695877238806) (lf 16711950553) (lf 3227913)) (node (node (lf 53328528793625) (lf 15301640271) (lf 53328528793625) (lf 53328528793625)) (lf 95509714830349899919622172) (lf 130307766132933) (lf 3277119))) (node (node (node (lf 11074183301) (lf 3473789) (lf 11074183301) (lf 11074183301)) (lf 100616656707747) (lf 13758931077) (lf 139104127393965)) (node (node (lf 1140957193) (lf 109961632350236) (lf 1140957193) (lf 1140957193)) (lf 16040452263) (lf 778319) (lf 16980345020)) (node (node (lf 50029859659795) (lf 126456051843126) (lf 50029859659795) (lf 50029859659795)) (lf 12953493673) (lf 12839366271999406604316) (lf 3522835)) (node (node (lf 88521223381137) (lf 125359358771296) (lf 88521223381137) (lf 88521223381137)) (lf 139101174472861) (lf 128108608413863) (lf 3424585))) (node (node (node (lf 22541666230281) (lf 12482723847) (lf 22541666230281) (lf 22541666230281)) (lf 10920940892388331929608) (lf 44535120437257) (lf 909421)) (node (node (lf 10109040946669330530323) (lf 109962437656616) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 97318390276241) (lf 941365585509941392) (lf 1040505)) (node (node (lf 88521223397525) (lf 12885450816) (lf 88521223397525) (lf 88521223397525)) (lf 1531963) (lf 69825364418591) (lf 3211559)) (node (lf 11476967587) (lf 69823350956087) (lf 57731273269289) (lf 3539287))) (node (node (node (lf 7379454317793297612932) (lf 15436144742) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 102815948431523) (lf 8560262142083443753096) (lf 13651140118578578866226)) (node (node (lf 12147925125) (lf 11543371820) (lf 12147925125) (lf 12147925125)) (lf 11363716799950764785700) (lf 103367511432038939215052822) (lf 3187075)) (node (node (lf 4228112407) (lf 16643981379) (lf 4228112407) (lf 4228112407)) (lf 68723839311931) (lf 1013431976714764448) (lf 3375413)) (node (lf 29140078338053) (lf 140200551866551) (lf 128108608430249) (lf 3408231)))) (node (node (node (node (lf 4630585349) (lf 3375481) (lf 4630585349) (lf 4630585349)) (lf 1368103) (lf 811075) (lf 7315693645)) (node (node (lf 647215) (lf 125354526933016) (lf 647215) (lf 647215)) (lf 8707709974640019669132) (lf 14832771277) (lf 16712007896)) (node (node (lf 10330573011789929414664) (lf 136351522422836) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12819292311) (lf 16711884953) (lf 3244301)) (node (node (lf 35736342732817) (lf 16643981391) (lf 35736342732817) (lf 35736342732817)) (lf 139101174472891) (lf 129757943210148) (lf 3522881))) (node (node (node (lf 73735) (lf 10200743943) (lf 73735) (lf 73735)) (lf 127005338427555) (lf 56630687899719) (lf 1135037413930401964)) (node (node (lf 5436088337) (lf 123155772080156) (lf 5436088337) (lf 5436088337)) (lf 35737416605737) (lf 1827023) (lf 8523735103)) (node (node (lf 12483543195) (lf 105565599039546) (lf 12483543195) (lf 12483543195)) (lf 16711590057) (lf 139103322218701) (lf 3424537)) (node (node (lf 123708011454621) (lf 139653010145376) (lf 123708011454621) (lf 123708011454621)) (lf 139100905906333) (lf 127558852591782) (lf 3162443))) (node (node (node (lf 79791760533807327459983364) (lf 1105987) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 15637749925) (lf 99135754527523827993837576) (lf 663601)) (node (node (lf 29139004465171) (lf 123156577386536) (lf 29139004465171) (lf 29139004465171)) (lf 864788446912512144) (lf 1777813) (lf 1040449)) (node (node (lf 103914654638229) (lf 12885606464) (lf 103914654638229) (lf 103914654638229)) (lf 94905178115550791936065562) (lf 139652943691934) (lf 3408169)) (node (lf 24741763391523) (lf 69823216672815) (lf 66527500738633) (lf 3211615))) (node (node (node (lf 24740957888517) (lf 16912539772) (lf 24740957888517) (lf 24740957888517)) (lf 129205167022243) (lf 12175328519692063703106) (lf 8389566565)) (node (node (lf 30238247673875) (lf 125355869110316) (lf 30238247673875) (lf 30238247673875)) (lf 11363716799950764670996) (lf 66526963769431) (lf 3285391)) (node (node (lf 10805829787) (lf 13893173320) (lf 10805829787) (lf 10805829787)) (lf 33539064438813) (lf 6913040483) (lf 3506485)) (node (lf 125905424130211) (lf 140200551833759) (lf 136904835670185) (lf 3539303)))) (node (node (node (node (lf 4630683653) (lf 3506553) (lf 4630683653) (lf 4630683653)) (lf 56628003282983) (lf 55530505150469) (lf 68726792429613)) (node (node (lf 1433745) (lf 139648178307096) (lf 1433745) (lf 1433745)) (lf 3154468903) (lf 15906480325) (lf 8255266875)) (node (node (lf 10805780629) (lf 105565330604086) (lf 10805780629) (lf 10805780629)) (lf 12282405017) (lf 136903761928345) (lf 3260687)) (node (node (lf 53330676293657) (lf 17046683727) (lf 53330676293657) (lf 53330676293657)) (lf 103916399599773) (lf 1892455) (lf 3227973))) (node (node (node (lf 1122439) (lf 11274616839) (lf 1122439) (lf 1122439)) (lf 8486285992611741450374) (lf 113263121064070) (lf 8523735143)) (node (node (lf 10805715081) (lf 138548935098396) (lf 10805715081) (lf 10805715081)) (lf 3288702993) (lf 53331750363153) (lf 17114710206)) (node (node (lf 51129237069845) (lf 13893058618) (lf 51129237069845) (lf 51129237069845)) (lf 16711688345) (lf 14832738461) (lf 3375389)) (node (node (lf 7084274890716363292816) (lf 139653278580836) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 9298010295745849426076) (lf 66527500755045) (lf 3293515))) (node (node (node (lf 110511187370117) (lf 1105999) (lf 110511187370117) (lf 110511187370117)) (lf 1400875) (lf 128107132035269) (lf 958563)) (node (node (lf 29139004465157) (lf 138549740404776) (lf 29139004465157) (lf 29139004465157)) (lf 3557187603) (lf 14832836805) (lf 1024097)) (node (node (lf 8117414157133615939724) (lf 136352327729216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 104466222637210) (lf 6510288977) (lf 3522857)) (node (lf 55528357404707) (lf 106115691405487) (lf 8121032745) (lf 3490145))) (node (node (node (lf 9887797121270329483268) (lf 92369177608216) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1417261) (lf 15705161932) (lf 8121147495)) (node (node (lf 47832447000599) (lf 139649520484396) (lf 47832447000599) (lf 47832447000599)) (lf 103366241058964) (lf 66526426882073) (lf 3416479)) (node (node (lf 12819095707) (lf 126457259802696) (lf 12819095707) (lf 12819095707)) (lf 35738221977629) (lf 6913024035) (lf 3473719)) (node (lf 95119098552453) (lf 35738356260913) (lf 1117020815994978472) (lf 3342703))))) (node (node (node (node (node (lf 1335429) (lf 3539313) (lf 1335429) (lf 1335429)) (lf 125906229502117) (lf 12953575601) (lf 16040943787)) (node (node (lf 95118293049477) (lf 105563317338136) (lf 95118293049477) (lf 95118293049477)) (lf 103915460059301) (lf 6241755205) (lf 8523800631)) (node (node (lf 100065759912070) (lf 109963242962996) (lf 100065759912070) (lf 100065759912070)) (lf 11437260579116744491030) (lf 12691900407449987498056) (lf 3383707)) (node (node (lf 18144022470681) (lf 1695830) (lf 18144022470681) (lf 18144022470681)) (lf 68723570810925) (lf 107598382910851810972958756) (lf 3440955))) (node (node (node (lf 10000375941) (lf 3391869) (lf 10000375941) (lf 10000375941)) (lf 88859811084653856798556166) (lf 15369576645) (lf 139104127590605)) (node (node (lf 1695919) (lf 102265050841116) (lf 1695919) (lf 1695919)) (lf 12819226795) (lf 8707854109071898083468) (lf 139104127525053)) (node (node (lf 32437539397651) (lf 12214517814) (lf 32437539397651) (lf 32437539397651)) (lf 12282306713) (lf 53332555816989) (lf 3391763)) (node (node (lf 123705863954589) (lf 16643981398) (lf 123705863954589) (lf 123705863954589)) (lf 139101174472885) (lf 108203214782563297027211302) (lf 3342663))) (node (node (node (lf 22541666164741) (lf 12080701492) (lf 22541666164741) (lf 22541666164741)) (lf 57727649128487) (lf 40136939708425) (lf 140203773452463)) (node (node (lf 14027202705) (lf 102265856147496) (lf 14027202705) (lf 14027202705)) (lf 106114751783085) (lf 123709085556881) (lf 1040509)) (node (node (lf 85837127663781805736280076) (lf 136351925076026) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 1116992775226982552) (lf 53332690001951) (lf 3178785)) (node (node (lf 2886000675) (lf 139654620758136) (lf 2886000675) (lf 2886000675)) (lf 35738356244511) (lf 7047274537) (lf 3408215))) (node (node (node (lf 6198790635083801870468) (lf 15033491552) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 10994736881380318601250) (lf 7969930299079227113608) (lf 1007715)) (node (node (lf 12147957909) (lf 105564659515436) (lf 12147957909) (lf 12147957909)) (lf 1482805) (lf 12618104422856315822150) (lf 8120967233)) (node (node (lf 6375612447) (lf 704579) (lf 6375612447) (lf 6375612447)) (lf 35738222026805) (lf 123710025113761) (lf 3440941)) (node (lf 29139809902597) (lf 140200686117023) (lf 128108608659625) (lf 3457381)))) (node (node (node (node (lf 872488965) (lf 3506547) (lf 872488965) (lf 872488965)) (lf 8412526040113757855906) (lf 869299194305052832) (lf 7315742765)) (node (node (lf 918828891648401540) (lf 13892780056) (lf 918828891648401540) (lf 918828891648401540)) (lf 6936768500368374268044) (lf 6241755149) (lf 2039929)) (node (node (lf 18143619751945) (lf 123157382692916) (lf 18143619751945) (lf 18143619751945)) (lf 11437512784544503480342) (lf 15101272217) (lf 3293449)) (node (node (lf 18143888220177) (lf 15302516836) (lf 18143888220177) (lf 18143888220177)) (lf 106115557187765) (lf 130307766132901) (lf 3375425))) (node (node (node (lf 13221798021) (lf 3539325) (lf 13221798021) (lf 13221798021)) (lf 127004935774371) (lf 15369543813) (lf 1135037413930598604)) (node (node (lf 5435957261) (lf 10469629980) (lf 5435957261) (lf 5435957261)) (lf 16040583343) (lf 909391) (lf 139104060407996)) (node (node (lf 50031738740763) (lf 136351656640566) (lf 50031738740763) (lf 50031738740763)) (lf 12953493657) (lf 15101305037) (lf 3178773)) (node (node (lf 123705863938201) (lf 126458870415456) (lf 123705863938201) (lf 123705863938201)) (lf 103915996946589) (lf 130857454854342) (lf 3457353))) (node (node (node (lf 40133852274697) (lf 12483354682) (lf 40133852274697) (lf 40133852274697)) (lf 10920940892388331913224) (lf 48933166948361) (lf 7449976881)) (node (node (lf 1220629) (lf 11274936360) (lf 1220629) (lf 1220629)) (lf 106114751766673) (lf 1008921229322190992) (lf 8523817057)) (node (node (lf 103914654638235) (lf 109964048269376) (lf 103914654638235) (lf 103914654638235)) (lf 94902964506261946789871642) (lf 105785658228184424664121374) (lf 3227943)) (node (lf 11476983971) (lf 34638576148527) (lf 8121032805) (lf 3211609))) (node (node (node (lf 7379454317793767399558) (lf 16643981319) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 129204227498147) (lf 647245) (lf 8389599349)) (node (node (lf 810733705035423876) (lf 13892943916) (lf 810733705035423876) (lf 810733705035423876)) (lf 11363716799950764785684) (lf 12618104422856248573974) (lf 3195139)) (node (node (lf 6375596055) (lf 16912449603) (lf 6375596055) (lf 6375596055)) (lf 33539064504365) (lf 1013431976714698912) (lf 3391797)) (node (lf 55528894341157) (lf 140200551866543) (lf 136904835899593) (lf 3424615)))) (node (node (node (node (lf 1409392645) (lf 3408249) (lf 1409392645) (lf 1409392645)) (lf 30239321546787) (lf 1613893) (lf 7315693613)) (node (node (lf 9961593105864873607174) (lf 126454038577176) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707709976289488437388) (lf 15906513101) (lf 8389615723)) (node (node (lf 10330573015638421454856) (lf 138550545711156) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 104465886920854) (lf 136904298930377) (lf 3162383)) (node (node (lf 53330676293661) (lf 16644694136) (lf 53330676293661) (lf 53330676293661)) (lf 103916399665325) (lf 127558718357668) (lf 3547567))) (node (node (node (lf 188423) (lf 10201653272) (lf 188423) (lf 188423)) (lf 127005875298467) (lf 98530627489893313900199942) (lf 1135037413527748780)) (node (node (lf 82209907429036952849055752) (lf 125354795368476) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 26941055115281) (lf 1958095) (lf 115457101795695841518534718)) (node (node (lf 1286173) (lf 12482797626) (lf 1286173) (lf 1286173)) (lf 16711590041) (lf 123709890863261) (lf 3473689)) (node (node (lf 123705863905425) (lf 126459138850916) (lf 123705863905425) (lf 123705863905425)) (lf 7084401006900703232156) (lf 130857387475110) (lf 3195211))) (node (node (node (lf 79791760605864921497911300) (lf 13422362631) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15637815465) (lf 99135754527527676485877768) (lf 13577299093589848621104)) (node (node (lf 15944596496389) (lf 125355600674856) (lf 15944596496389) (lf 15944596496389)) (lf 3691421747) (lf 1810629) (lf 1024121)) (node (node (lf 6936696433977169445004) (lf 123158187999296) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 105016045559979) (lf 1843297) (lf 3424553)) (node (lf 29139809902627) (lf 69823216672799) (lf 66527500738601) (lf 3318163))) (node (node (node (lf 42333143932933) (lf 17046683655) (lf 42333143932933) (lf 42333143932933)) (lf 837765199746654370) (lf 1695949) (lf 8389566517)) (node (node (lf 47830433718291) (lf 126455380754476) (lf 47830433718291) (lf 47830433718291)) (lf 12685058213) (lf 53332287348761) (lf 3293443)) (node (node (lf 12819112095) (lf 13422477384) (lf 12819112095) (lf 12819112095)) (lf 68723570860077) (lf 7181475939) (lf 3522869)) (node (lf 99517413499043) (lf 7084410014100092207262) (lf 1117020816129425576) (lf 3441003)))) (node (node (node (node (lf 4630814725) (lf 3539321) (lf 4630814725) (lf 4630814725)) (lf 56628540153895) (lf 11953832472922519257092) (lf 59930162339885)) (node (node (lf 1302663) (lf 92369446043676) (lf 1302663) (lf 1302663)) (lf 4228243495) (lf 13758931085) (lf 8255135803)) (node (node (lf 14563877013) (lf 12214362166) (lf 14563877013) (lf 14563877013)) (lf 16711606453) (lf 1117015867454455960) (lf 3293455)) (node (node (lf 87046200935750735069642768) (lf 17047347326) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 139100906021037) (lf 108203214782563847118798918) (lf 3293509))) (node (node (node (lf 1237127) (lf 11275395112) (lf 1237127) (lf 1237127)) (lf 8486322024707362447494) (lf 1035941177416278150) (lf 7449927727)) (node (node (lf 11879456905) (lf 139648446742556) (lf 11879456905) (lf 11879456905)) (lf 35737416572945) (lf 5436416017) (lf 17114579134)) (node (node (lf 18143888187405) (lf 12482953274) (lf 18143888187405) (lf 18143888187405)) (lf 16711491737) (lf 16980353181) (lf 3440925)) (node (node (lf 8265006124671624741008) (lf 136354877866086) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 9298023808193998979228) (lf 57731273498697) (lf 3539277))) (node (node (node (lf 110512261111941) (lf 1695879) (lf 110512261111941) (lf 110512261111941)) (lf 32438747504683) (lf 114912455598217) (lf 958515)) (node (node (lf 10182728842672787832836) (lf 139649252048936) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 3959873587) (lf 14564237461) (lf 1024065)) (node (node (lf 8117414155484147122316) (lf 138551351017536) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 855787295844155546) (lf 6510288929) (lf 3195179)) (node (lf 55528894275619) (lf 106115691405471) (lf 7047028777) (lf 3514795))) (node (node (node (lf 86321394720901) (lf 94568200896536) (lf 86321394720901) (lf 86321394720901)) (lf 90673421238059478307651620) (lf 1679437) (lf 8121147479)) (node (node (lf 30238650327059) (lf 100067638165556) (lf 30238650327059) (lf 30238650327059)) (lf 1499191) (lf 66526963769417) (lf 3449251)) (node (node (lf 14966579355) (lf 136352864600136) (lf 14966579355) (lf 14966579355)) (lf 68723839311925) (lf 1876069) (lf 3506487)) (node (lf 125905692598437) (lf 35738356260897) (lf 1925227) (lf 3375473))))) (node (node (node (node (node (lf 1335431) (lf 3359091) (lf 1335431) (lf 1335431)) (lf 125905692565637) (lf 12953575585) (lf 130857723322538)) (node (node (lf 112711552835717) (lf 10201096216) (lf 112711552835717) (lf 112711552835717)) (lf 130303739125925) (lf 7315497029) (lf 7986798679)) (node (node (lf 100066162565254) (lf 12080242740) (lf 100066162565254) (lf 100066162565254)) (lf 11437512784544503578662) (lf 12691900407449987383320) (lf 3178761)) (node (node (lf 35736342749213) (lf 15033172047) (lf 35736342749213) (lf 35736342749213)) (lf 68723570810909) (lf 107598678058756990325784612) (lf 3244349))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (lf 88859811120685952352403462) (lf 13490495621) (lf 139104127590573)) (node (node (lf 927837191354318982) (lf 105563585773596) (lf 927837191354318982) (lf 927837191354318982)) (lf 16040452267) (lf 663631) (lf 16980476124)) (node (node (lf 50029725442067) (lf 123157516910646) (lf 50029725442067) (lf 50029725442067)) (lf 16711606441) (lf 68725718605853) (lf 3424531)) (node (node (lf 123705863954585) (lf 16912449622) (lf 123705863954585) (lf 123705863954585)) (lf 106115557073053) (lf 131407277777095) (lf 3375433))) (node (node (node (lf 40133852209157) (lf 12214255623) (lf 40133852209157) (lf 40133852209157)) (lf 10920940892388331929636) (lf 48933166964745) (lf 1076488969238724782)) (node (node (lf 7674638256168252833928) (lf 105564391079976) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783081) (lf 123709085524113) (lf 8523849825)) (node (node (lf 85837127663780156267462668) (lf 138550948364346) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 1116998272919339160) (lf 69825364451415) (lf 3277089)) (node (node (lf 87650737709102135901454371) (lf 139654889193596) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 35738356211759) (lf 66527500755017) (lf 3473751))) (node (node (node (lf 7379382255801213173892) (lf 15301927012) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 96218878664867) (lf 8560262138234951729288) (lf 1007667)) (node (node (lf 10537312389) (lf 11543273516) (lf 10537312389) (lf 10537312389)) (lf 33538661720085) (lf 12618104422856315822102) (lf 794689)) (node (node (lf 2080595991) (lf 15033172035) (lf 2080595991) (lf 2080595991)) (lf 35738222026797) (lf 1013431976714764496) (lf 3457325)) (node (lf 55528894308389) (lf 105015911309487) (lf 136904835915977) (lf 3539301)))) (node (node (node (node (lf 1409359877) (lf 3539315) (lf 1409359877) (lf 1409359877)) (lf 8412526037914533249156) (lf 565315) (lf 59930565189677)) (node (node (lf 647185) (lf 10201251864) (lf 647185) (lf 647185)) (lf 8707655931444491223180) (lf 100344827939109294114897932) (lf 13872496543863466164312)) (node (node (lf 10330320810210796666888) (lf 125356405981236) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 93696104730988573316399126) (lf 16711885001) (lf 3178765)) (node (node (lf 35736342732825) (lf 15435874383) (lf 35736342732825) (lf 35736342732825)) (lf 106115557187757) (lf 128108474179749) (lf 3408193))) (node (node (node (lf 7231862348606289805445) (lf 3359103) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005338443943) (lf 1026932878649892996) (lf 1135037413930598572)) (node (node (lf 2214731785) (lf 13892812828) (lf 2214731785) (lf 2214731785)) (lf 1450033) (lf 1712335) (lf 139104060407996)) (node (node (lf 102815008792731) (lf 138550679928886) (lf 102815008792731) (lf 102815008792731)) (lf 16711688373) (lf 16980386013) (lf 3375385)) (node (node (lf 106113677893777) (lf 136354475212896) (lf 106113677893777) (lf 106113677893777)) (lf 139100905971885) (lf 130857454854310) (lf 3490121))) (node (node (node (lf 40134926016521) (lf 12885426183) (lf 40134926016521) (lf 40134926016521)) (lf 11879653543) (lf 99135754527527676485877828) (lf 909361)) (node (node (lf 15944596496403) (lf 13892911144) (lf 15944596496403) (lf 15944596496403)) (lf 106114751733905) (lf 1810649) (lf 8523817025)) (node (node (lf 121506840682651) (lf 12885549120) (lf 121506840682651) (lf 121506840682651)) (lf 94905178124558541550665770) (lf 140202833862815) (lf 3309863)) (node (lf 93469629776035) (lf 34638576148511) (lf 7047258185) (lf 3359067))) (node (node (node (lf 1155085) (lf 16644104312) (lf 1155085) (lf 1155085)) (lf 129205167038635) (lf 745551) (lf 8121131109)) (node (node (lf 1237015) (lf 11543429164) (lf 1237015) (lf 1237015)) (lf 11363716796102272647188) (lf 1777753) (lf 3227907)) (node (node (lf 6375858207) (lf 17046683715) (lf 6375858207) (lf 6375858207)) (lf 33539064504349) (lf 1013431976446263456) (lf 3424565)) (node (lf 55528894275589) (lf 140200551866527) (lf 136904835899561) (lf 3457383)))) (node (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (lf 56627600613411) (lf 55530505183301) (lf 8389500973)) (node (node (lf 1187975) (lf 136349643374616) (lf 1187975) (lf 1187975)) (lf 3288719399) (lf 14027432077) (lf 8389615675)) (node (node (lf 10330573015638421438472) (lf 139650057355316) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12953510069) (lf 123709622395033) (lf 3211535)) (node (node (lf 35736342700049) (lf 16912449615) (lf 35736342700049) (lf 35736342700049)) (lf 103916399665309) (lf 129757741613220) (lf 3178821))) (node (node (node (lf 319495) (lf 10469212167) (lf 319495) (lf 319495)) (lf 127005875364007) (lf 98531217785703672605851654) (lf 1957999)) (node (node (lf 11879456909) (lf 126454307012636) (lf 11879456909) (lf 11879456909)) (lf 3288703017) (lf 1712209) (lf 140203773386943)) (node (node (lf 18143888236565) (lf 109963645616186) (lf 18143888236565) (lf 18143888236565)) (lf 12953395353) (lf 139103322218653) (lf 3490073)) (node (node (lf 123708011454617) (lf 136354743648356) (lf 123708011454617) (lf 123708011454617)) (lf 9298023808194401697948) (lf 1908841) (lf 3244363))) (node (node (node (lf 92918464454789) (lf 13422878792) (lf 92918464454789) (lf 92918464454789)) (lf 15637749897) (lf 99135754527527676485861384) (lf 974965)) (node (node (lf 29139004497941) (lf 126455112319016) (lf 29139004497941) (lf 29139004497941)) (lf 3959857203) (lf 1810581) (lf 8389599329)) (node (node (lf 8117288054694580748428) (lf 125357211287616) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 105015911211163) (lf 6510338129) (lf 3457321)) (node (lf 55528088969251) (lf 96114251527134608856825886) (lf 57731139051561) (lf 3342687))) (node (node (node (lf 42334217805837) (lf 17046757502) (lf 42334217805837) (lf 42334217805837)) (lf 1053937981860438178) (lf 1925325) (lf 7852564533)) (node (node (lf 30238650343447) (lf 136350985551916) (lf 30238650343447) (lf 30238650343447)) (lf 12685058197) (lf 66526426882121) (lf 3326211)) (node (node (lf 14966595743) (lf 123158724870216) (lf 14966595743) (lf 14966595743)) (lf 68723570860061) (lf 6778806307) (lf 3359031)) (node (lf 125905692565667) (lf 9371810785588483047582) (lf 1049465172316979368) (lf 3211631)))) (node (node (node (node (lf 10000343173) (lf 3187075) (lf 10000343173) (lf 10000343173)) (lf 56628540137507) (lf 11953940561512599404548) (lf 139104127639781)) (node (node (lf 1433735) (lf 94568469331996) (lf 1433735) (lf 1433735)) (lf 12819243183) (lf 15906611405) (lf 2072701)) (node (node (lf 7969714099905612644488) (lf 109963377180726) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12953510057) (lf 6376104027) (lf 3326223)) (node (node (lf 87046201075363972919820304) (lf 15033172054) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 139100906021021) (lf 108203214782563847118798886) (lf 3342661))) (node (node (node (lf 1368199) (lf 11543085063) (lf 1368199) (lf 1368199)) (lf 1384489) (lf 126457663250566) (lf 110621361574202983892762670)) (node (node (lf 14026940553) (lf 94569274638376) (lf 14026940553) (lf 14026940553)) (lf 4362477609) (lf 101553310987325458780586000) (lf 140203706269886)) (node (node (lf 33537319477269) (lf 123157785346106) (lf 33537319477269) (lf 33537319477269)) (lf 864791196094234776) (lf 139103053652125) (lf 3490077)) (node (node (lf 1335331) (lf 138553901154406) (lf 1335331) (lf 1335331)) (lf 1564735) (lf 57731273498665) (lf 3178833))) (node (node (node (lf 110511187435657) (lf 704519) (lf 110511187435657) (lf 110511187435657)) (lf 32438613270563) (lf 128106595131529) (lf 1007735)) (node (node (lf 86321931657349) (lf 98967589650476) (lf 86321931657349) (lf 86321931657349)) (lf 3691405331) (lf 14832672917) (lf 8389402689)) (node (node (lf 8117414157133615890572) (lf 139650862661696) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 103366643761306) (lf 106389051217826615441096736) (lf 3244331)) (node (lf 29140078370853) (lf 140200686117051) (lf 66527500509225) (lf 3375461))) (node (node (node (lf 95117487743109) (lf 98966247473176) (lf 95117487743109) (lf 95117487743109)) (lf 90673421238059478307602444) (lf 5436448837) (lf 8121147447)) (node (node (lf 47832446984211) (lf 102266661453876) (lf 47832446984211) (lf 47832446984211)) (lf 34638307680279) (lf 53332287234073) (lf 3482023)) (node (node (lf 14966841503) (lf 138551887888456) (lf 14966841503) (lf 14966841503)) (lf 35738221912093) (lf 55531981545509) (lf 3522871)) (node (lf 125906229469349) (lf 11806208975238779502624) (lf 109412288176133265261609002) (lf 3441009))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x27262e685c11369 0x272e2798501111d 0x2736110863d0b3d 0x273e0d881a5014d) (w 0x20544e8c8270ed9 0x2756413881493a7 0x1bde00086f90ded 0x1aa24ebc6fd0edd)) (q (w 0x14bc35349d9874a 0x1bbc40887b693b7 0xfd24eec00108e6 0x11ea4efc0990136) (w 0xfac1da49e18a66 0x14e423d49e387c2 0x1e4e381879293cb 0x1f924f3c2d505d9))) (q (q (w 0x27ae3b889e99006 0x1bc437749ed8b06 0x208438b46f18002 0x27be00080950dda) (w 0x1e344f8c8310eed 0x8741ff830713e7 0x1fa24fac6890566 0x27de3ef87e99062)) (q (w 0x20924fcc9f11025 0x14b423d4825904e 0x27f616b82ec93f7 0x1a8c17689d71051) (w 0x79c17549ff85ae 0x1bec404866a9403 0x1a3c381881c8df7 0x6e405348098eea)))) (q (q (q (w 0x7b41754a038352 0xbaa503c385140b 0x1be438f4a0983be 0x20414a46f9812a) (w 0x167c334830a8e3f 0x3a417d4a0b8d12 0x1c5440f8706941b 0x19aa02ac09500aa)) (q (w 0x29a383c705100e 0x7cc0044807836a 0x1db44138730941f 0x25d2508c1130edb) (w 0x1c0c3ba4a1389f6 0x2250ac2ed0eeb 0x167a50bc1f90412 0x196c32b8a19843a))) (q (q (w 0x2876312847a9437 0x1aba4f0c9e10d4e 0x28863138a1f8a7a 0x139a50ec61f1439) (w 0x204a382c7050f86 0x187c23d4a238fd2 0x289e26a8596944b 0x164a417c831105d)) (q (w 0x1c0c3bf4a298bde 0x1fb640b87ec8eff 0x16b2515c4d90b2d 0x1f743ed4a2d8c02) (w 0x28be29e86aa8fb7 0x1aa4355862313c9 0x28ce26885949463 0x11cc38b88210f69))))) (q (q (q (q (w 0x20c43974a35812a 0x28de08887778eee 0x1d4251cc17d0261 0x28f61858a3b93e2) (w 0x27d251fca1705f5 0x17843494a418782 0x29160db85709487 0x1aaa523c0e509c1)) (q (w 0x21340044a49874a 0x1f8e40b87e29497 0x16e413f85850eca 0x22526c5730c2a) (w 0x10942c84a4f90a2 0xcf419b895a94a3 0xcc419b890094a7 0x295e212859494ab))) (q (q (w 0x20843ae4a598be2 0x296e42080088ebb 0x1a3a52ec6270d51 0x21140044a5f902a) (w 0x298e371889694c3 0x22532c8170ec9 0x29943b74a6790de 0x1d8e413876294cb)) (q (w 0x1b844ae89db12a9 0x29ae1d486a894d3 0xdcc4a34a6d8c4e 0xf7c1ad4a6f8712) (w 0x29ce41387e094e3 0x1f82163c2c7014d 0x200c3b347e193aa 0x1d0638187408ecf)))) (q (q (q (w 0x29a4eac6ff0ee1 0x29a0bac29f02ea 0x27ac2c343dd87ba 0x29de1f086ba94eb) (w 0x96253cc2d505dd 0x8a60f882c30452 0xffa415c8031055 0x1bfc40c4a7b8782)) (q (w 0x29fe287869294fb 0x2a0624d84990d4d 0xbea541c67d11a1 0xea43554a8583ea) (w 0x26ba544c52f150f 0xdf447c4a8b8dce 0xe7c1ad4a8d86f2 0x2a461be8898951f))) (q (q (w 0x29a549c5f314fd 0x238a54ac3e307ca 0x1aaa54bc37906ca 0x2a6e29e8a998756) (w 0x73a54ec4c10ae1 0x2a861098a9f84b6 0x14dc551c3b10d55 0x2a9e21284e0954b)) (q (w 0x47a554c5370d55 0x1aaa555c51101c2 0x2abe29e8aad873e 0x47a1eec3db07b9) (w 0x84c0e74ab1835a 0xfb41f780a69567 0x24641b688e0956b 0x29ee1b28a7a956f)))))) (q (q (q (q (q (w 0x2ae6311862b08f5 0x1cfa55dc53d0d5e 0x182435347018e02 0x2af61f383588e7f) (w 0x2af23dac7b508e5 0xfa41ad4abd84d2 0xfa655e80a7025e 0xc22558c5171561)) (q (w 0x26da55fc68507a2 0xbaa560c91303ce 0x199c2c38ac393d6 0x1a641a74ac58cca) (w 0xab41538358958f 0x10ea564c6010c92 0x160a565c43f0bd6 0x2b3e3378acd8ae6))) (q (q (w 0x2b4616b836505d5 0x11ca569c67d1161 0x1aea375c6eb0f66 0x29c30087b387c6) (w 0x1a9c26084c708f6 0x22ec0db852f0ae2 0x20e437186d5114e 0x13ec43c84ef115e)) (q (w 0x22cc2a784f71156 0x2b5634788b109e6 0x15ac0db86e3114d 0x2b6636a88ba95af) (w 0x21e456a8ad70a5e 0x22c427984fb1166 0x22f256ac68f09de 0x2b4e5698ad50d96)))) (q (q (q (w 0x164a56ac6e5114d 0x100c3554ad783e6 0xf7c0fe827495b7 0x181c2c9822d045e) (w 0x190430f85af0d76 0x22ec45e89e115bb 0x1b8c36a86cb114e 0x170445a889d116e)) (q (w 0x16dc45785cd0bb6 0x278656986e11166 0x2b4e100842d0b29 0x287256fc5e314ad) (w 0x22d433688bb115e 0x22d42cb89e10cde 0x22ea570c9e10cde 0x2b8e4f0866d0d4e))) (q (q (w 0x22cc17d83a515a9 0x19b445d852f09be 0x278457086711142 0x2b545128ae295ab) (w 0x22ec4578ae10852 0x278433788b50cda 0x19bc45088b5142e 0x278641c89e10ce2)) (q (w 0x374374881f0e59 0x1fe43c540dd8002 0xe14175472d8e36 0x14108478b8cea) (w 0xf641ad420d841a 0x1f0e41887c28423 0x2896297850b09c1 0x92256ac9d305d5))))) (q (q (q (q (w 0x4c2570c21d0b96 0x91a571c36102f2 0x22fa572c5bf043a 0x7b40f388f50bd2) (w 0x16dc2c085890ae6 0x19fc27e868e95cf 0x2bae07d89a895d3 0x2bb6344821d060d)) (q (w 0x2bbe2ee84b908a9 0x2b5a403c1a7100d 0xb5c5044ad78bca 0xe74137829295e3) (w 0x2bc61b68af095e7 0x2bd635186650b05 0x1bf437f88290fca 0x1cda37ec76f0ee2))) (q (q (w 0xf3418347378fba 0x22414a476f8432 0x11cc37987b895ef 0x78412646f38fa2) (w 0x1ee6214859683c3 0x1a3a3e8c5171539 0x17942c94af98b8e 0x2bf6099815895f7)) (q (w 0x45a57fc3a90d59 0x17b43494b0180a2 0x2c160c88b009607 0x1d4a583c213048d) (w 0x200c39a4b0994e6 0x2c3608b8b0b8eae 0x2c3e15f8051049a 0x1edc2394b118336)))) (q (q (q (w 0x2c4e33f89308f6f 0x8745768a3b0495 0x165a58ac2dd0782 0x205c3aa4b17893a) (w 0x2c664fc868e8eab 0x1d5a37fc6ff0ead 0x2241494a7d94fa 0x2c762f386929637)) (q (w 0x103258fc17d0265 0x2b5434742d185a2 0x27ac1784ad58ce2 0x10cc2b9859c9643) (w 0x2c963b681169647 0x2c9e16b81e705d2 0x252594c9d10f51 0x1c0c39c47178e2e))) (q (q (w 0x1cce40b87328e07 0x1f9239cc4ff1609 0x18442c047e59056 0xb3416280a69057) (w 0x2cae21985a0960b 0x2cb607d868b0611 0x27f23abc9d50ead 0x79c53c49d586e2)) (q (w 0x3dc07989ee93fb 0x4067819e965f 0x204440f86ef0e8a 0x1bbe04a87190e2a) (w 0x2cb2598c2d50f15 0xf0416e83ff13e6 0x1a8c3f2858293e7 0x1f9633986670cd2))))))) (q (q (q (q (q (q (w 0x2cce298850909c1 0x26a259ac67d1351 0x13ec4d44b3789e6 0x2cee16a830a9673) (w 0x2cf616b836505d9 0x2cfe08b876d05d9 0x16fc5728b090b05 0x9dc1b04b418ae6)) (q (w 0x2d1610983149687 0x9325a3c5150d25 0xbea5a4c1e70ba2 0x1db40874b4b872a) (w 0xdf44af4b4d85da 0x147628e84e0969f 0x2d4659687770229 0x24c45a9c68b1351))) (q (q (w 0x7c08c806496ab 0x35c5a64b578176 0x1f0c3d34b5985aa 0x1c2e408870a96b7) (w 0x1e6a5aec0fb0225 0x1ba4000479b9022 0x6ac0af46e9903e 0xdc41784b5f8102)) (q (w 0x9ac0e74b6185ae 0x7c4135828c96c7 0x2d9e302827696cb 0x29a5b4c3eb0d79) (w 0x19142d74b6b909a 0x1f0c409422f845e 0xfc41f980a696db 0xb1e16782c696df)))) (q (q (q (w 0x2352167c2d51411 0xbaa5b8c1ed03be 0x25ea5b9c7e50dfa 0x91a5bac5c10bb2) (w 0x2de61778b778eae 0x19fc2ea81e715a9 0x60c2064b7b85aa 0x20e4558883496fb)) (q (w 0x1032558c03d0076 0x24f25bfc38f07be 0x150e49f89490a86 0x2e0633e867f1249) (w 0x23ca5c1c2d515d9 0x19e45894b8583ce 0x1c6e3fc871a9627 0x1cb61eb872d0129))) (q (q (w 0x47a3fcc2b10582 0x15ba5c3c0ef0086 0x1aea5c4c4b3095e 0x207c3a24b8b8c82) (w 0x28d23a2c0950e2a 0x22922a3c54b0a8e 0x1a3a2a5c38706e2 0x180435d4b8d8ba6)) (q (w 0x2e4605e802e971f 0x2e4e43d81e71125 0xe6c5cac26f06b1 0x2dae49d8b6a972f) (w 0x2e6601e803f0629 0x2e6e24f84a10521 0xd625cec26d039d 0x84c1854b9f84d6))))) (q (q (q (q (w 0x2e8e2ef868e9743 0x5d25d2c6690b05 0x20c43c040c18182 0x1e0610e824882eb) (w 0x252376c6ed0001 0x3ec273471b8e36 0x2ea62b9859e974f 0x131c0534bab8c76)) (q (w 0x2d5e01d8b56975b 0x1aa5b3c2a716cd 0xf4082406b8076 0x15462598550820b) (w 0x19222a9c4b30aa5 0xfc11c4649896a 0x191e25a86468473 0x8f211dc03f0475))) (q (q (w 0xf4083423d807e 0x40e01e8102820f 0x1332264c4af0991 0x12bc26544cd895e) (w 0x1b601d806c8997 0x192033c03b00cd 0xec03440658076 0x12fe25384be80d3)) (q (w 0x10da21ac0390869 0xe421c44378072 0x14e01980528873 0x107a20ec40f0839) (w 0x12ac2a6441f881e 0x18fe256863e8a9b 0x88a112c0370449 0xdc1134223806e)))) (q (q (q (w 0x2afe16e8abe844f 0x2bca567c5bb159d 0x19d44ea4af38c46 0x2d8633a8b6093ab) (w 0x2732503c673140d 0x19c457449cd8d12 0x156019805495d3 0x2b12520c3671481)) (q (w 0x19dc57346598cb2 0x2b2625a8ac8958b 0x2c3a37ec6730df9 0xd45974ae78bba) (w 0x2c462ee8b10961f 0x23fcc2bf0ff1 0x1c6404a40018dea 0x1c5638a80948deb))) (q (q (w 0x2d204ac71d0129 0x1c9406540b58e42 0x1c7639480ca8e33 0x32a390c7270195) (w 0x1cac06547238e46 0x5c63a181708197 0x11ca0e3c749038d 0x1ef424744738f76)) (q (w 0x14863e78520891f 0x19aa2ffc7f50bfd 0x203c33547259016 0x19ae406866a8e4f) (w 0x71a391c8310e45 0x20c429041c79062 0x1ca640187ac8a43 0x2002395c8030fdd)))))) (q (q (q (q (q (w 0x1f743d747439006 0x1eb63ee87c88e93 0x1e0a38ec7dd0e39 0x209c38c4783904e) (w 0x1eae40b87aa8e33 0x1c92390c8170e41 0x1e543b44725902e 0x1d6e3ca875a8ed3)) (q (w 0x1c52065c7950195 0x20843884715903e 0x1e5641087988e23 0x1ed2376c8210dd9) (w 0x20443d147999042 0x1d36408874c8f47 0x1e72386c7d50e19 0x1f54000479d8faa))) (q (q (w 0x2563ea80948003 0x10d2239c7d508e5 0x104421b44358822 0x10e62088438886f) (w 0x10da21ac4a90869 0x12a421c44378952 0x10f6258843c8873 0x10fa21dc4b10875)) (q (w 0x104004443f8962 0x1ed642e847a8f5f 0x223ddc4b11595 0x20f400447bd90ae) (w 0x1f3e43b80088f93 0x223eac8670011 0x21ac00447dd9072 0x1fd643080088fdf)))) (q (q (q (w 0x22400c8490011 0x21cc0044803906a 0x203643280089017 0xfa2407c2dd1481) (w 0x179456e43e98736 0x205e27f8b109023 0xc1a045c0290115 0xb54184481f85aa)) (q (w 0x22740f388b49043 0x29c097835c904f 0x184446a483187ba 0x21762ba87069073) (w 0xe3c16282cd1061 0x290602b80c6858b 0x1bc2565c3eb06b1 0xd8216cc2d905b6))) (q (q (w 0x13f44444add87d6 0x140c4bb4b118a02 0x223a588cb111122 0x2222597c4f70a06) (w 0x1de2509cb2f1426 0x20841768b2f93a2 0x13ec4484baf85aa 0x1fd24e5c9cb133e)) (q (w 0x31a5d8c80309f6 0xb361668bb3898e 0x10b4016862d0529 0x7c411581ce8c5b) (w 0x1904303422b84d6 0x1c7e1cd871e976b 0x2ede1cd80810519 0x27ba5dcc179020d))))) (q (q (q (q (w 0x16b25ddc8cd1192 0x197c1a74bbd8c82 0xb7410c825d060e 0x2efe34283068cbf) (w 0x238a5e0c1e30499 0x22925e1c36906fe 0x2f165e1889f06ce 0x2f1e3be87ad09d1)) (q (w 0x24cc4a38a4911fd 0x2f2e10a8b0e9793 0x27ba5e6c0fb12a5 0xf3432f4bcf84ba) (w 0x2f462a086bc8cbf 0x2bba5e5c2191795 0x25fa5e9c05109fe 0x91a5eac9bf0bce))) (q (q (w 0x2bb25ebcaed1476 0x1d841314bd993e2 0x1ca439a4bdb8002 0x2f7e3ad87b097bb) (w 0x2f8615a807104fd 0x71a5f1c0450491 0x9325f2c25f0af6 0x25f45f3c0510bba)) (q (w 0x12c0cc811697d3 0x2fb62f385ae97d7 0x8742df85730b41 0x1e8c21b4bef8d12) (w 0x1440258bf18dea 0x44c1e783cd043a 0x1cdc596830b09d2 0x1dac3b989f10f86)))) (q (q (q (w 0x2fce07d868b05ba 0x16b42d982ab0c91 0x2fde2f0859297eb 0x139c5fcc7c30e5d) (w 0x2ff6491847a97f7 0x2ffe0cd818f1165 0x160a600c6010c8d 0x242423d4c0383c6)) (q (w 0x301e312861f180b 0x1ea2604c9e90b05 0x16fc2c147a994e6 0x2c345a44c0b8ae6) (w 0x30363958770961b 0x932607c1df17cd 0xcc0894c118eae 0x77c5c24c13806a))) (q (q (w 0x30562f38958970b 0x238260bc95108f5 0x306e4728c198646 0x1e413086eb0e1d) (w 0xd4a60ec27f04fa 0x15042734c1f824a 0x308e31b86ba9843 0x84c2d74c25877e)) (q (w 0x1a0c4d24c27848e 0x108c2f185909853 0x30b607881109857 0x182e30585750b05) (w 0x2c0a617c74d044d 0x189c3574c318a2a 0x30d6467847a9867 0x67a61bc4130e0d)))))))) (q (q (q (q (q (q (q (w 0x74126419f8e8a 0xec444f4c39808a 0xec44534c3b875e 0x15ec2d04c3d874a) (w 0x30dc16e891c987f 0x310e02882489883 0x4612380110495 0x160a5a2c3bf1689)) (q (w 0xf4c38b4c4583ae 0xafc47243d387aa 0xefc35d43d5856e 0x312633f88fc988f) (w 0x18ac625c6231809 0xad615a824c989b 0x11ea627c47f097d 0x1fdc31f4c519332))) (q (q (w 0x314e1e783088fef 0x70612681c10495 0x315602281e90499 0xc2262bc219060d) (w 0x91a62cc3071796 0x78262dc1d3042a 0x1f0c27441e1808a 0x31162bb8c4498bb)) (q (w 0x82410281f914b5 0x14ae379852a840b 0x452379c6050d81 0x2bb262fc18b01ee) (w 0xdc44804c6185ba 0x7543764c6386d6 0x1c5a633c71718cb 0x22a451a4c698eba)))) (q (q (q (w 0x15dc3784c6b906e 0x5a41a74c6d8f6e 0x3dc6294c6f86a6 0xb743b74c5385ba) (w 0x31c62ba85808edf 0x1bd2639c5751805 0x244263ac3cf079a 0x22ca63bc9050bce)) (q (w 0xc2a63cc8f1074e 0x15042724c7b978e 0x8e263fc7c318fb 0x16cc2d68c818556) (w 0x321630d8c029907 0x24dc643c5e71285 0x13945ad84549913 0x18dc623830696b7))) (q (q (w 0x322e344821d0b3e 0x1392646c6430d75 0x139a647c7f10f5a 0xc34648c77d0f5a) (w 0x2f62649c0fb09f6 0x2b945a087510cba 0x18545a04bd983c6 0x27ba64ac1e3056e)) (q (w 0x1bd264bc0f901ea 0x31ca2a4c7b70a92 0x19c41764c738c1e 0x1f4264cc0d706de) (w 0x153c5d647d18a5a 0x1dea5d6c56b0ae2 0x2bb42d18c9b8e56 0x1c4438b4c9d843a))))) (q (q (q (q (w 0x50c0a4816900f6 0x79c16a8b7880f7 0x327e07d81108e23 0x318a633c1e518cd) (w 0x23fa650c933063a 0x20a21b5c37d06d6 0xe4409847258e4a 0x2e9a651c36106b2)) (q (w 0x150e32b893d0a86 0x1aa25d3c6e1127d 0x1aaa652c93b143a 0xe945d38ca78a5e) (w 0x19c447f866d128e 0x8240fc8a4a9953 0x32b630f86a69957 0x24ca657c6a50b2d))) (q (q (w 0x32a66548cb18dc6 0x84c10e85b31285 0x45439789f10616 0xccc34888c500a2) (w 0x66c277865d0cae 0x143c426843b126e 0x144c441893d01f6 0x32a44a2831d1232)) (q (w 0x32d619789329967 0x32ce65489451966 0x138465786df128d 0x32a44a2832f1266) (w 0x32be6558cb305f6 0x84c2a086f3039d 0xc2c2a184e7077e 0x1cbc4f887c3165a)))) (q (q (q (w 0x24f423d80fb022a 0x246432e86571276 0xcbc499819b063a 0x24dc02884ff0852) (w 0xccc4628caf084a 0x32ac49f83351106 0x10b45258ca9128a 0x31ea2a1c93f195e)) (q (w 0x197432b821d0866 0x17845168bf68de7 0x3ec27c86f31286 0x24dc49e843b08f6) (w 0x246449d84250852 0x220c19988c5063a 0x25144268cab066a 0x188423d4a2d9952))) (q (q (w 0x14c429685970772 0xbec5168a2509c2 0x32ac2a1850b065e 0x150e65489451276) (w 0x22516c93b1439 0x1bca63dc1f7040e 0xcec48c888301f6 0x251c35483b50646)) (q (w 0x13c463d88ff0cea 0x251c29e884d127a 0x24dc35388ff0cea 0x17bc2f68943118a) (w 0x28b42cb85910bc2 0x32a44a28a25127e 0x150c47f8675128e 0x32ae26a86a68de7)))))) (q (q (q (q (q (w 0x23fc33a8947145a 0x2f9a2a1c6f30a86 0x1b9c49f46f3857e 0x3ec18e8918995f) (w 0x9343ac8737022a 0x220c49b85d700a2 0x13bc289850f032a 0x65651284e1127e)) (q (w 0x2c2e1268b0b0229 0x3222659c5d700a2 0x1f9c3ad8ae517ce 0x1a4c30485b70b0a) (w 0x65420a84d10d4e 0xc7448c893d0cb6 0xec445283351106 0xebc47182b303c6))) (q (q (w 0x19cc4a3832f1266 0x32a44a28333118a 0x150c4a0867711fe 0x6542978cae832b) (w 0x19cc4a3832f1266 0x150c4a0867711fe 0x24ca0cacca9128a 0x19dc47f832f0dce)) (q (w 0x32a44a285431282 0x32de653893e9913 0x19cc4a381951912 0xffa0cac5431282) (w 0x1eb43f845438f22 0x32e60f98a4a9913 0x1a4a65dc1910221 0x32e40ca859509ba)))) (q (q (q (w 0x24ec4f24cb995a6 0x32f65fc84e893cb 0x23fa65fc4d30329 0x33064a086770666) (w 0x17bc6604cb99972 0xcac6584cb99972 0x32e44a2867111fe 0x32e60fc8a569963)) (q (w 0x167a65fccbf0d25 0x87431d830b1936 0x143c49b4cc18b8a 0x139c5fc81109987) (w 0x1b8c524893297f3 0x23fc0fc859509be 0x19bc33889471282 0x65465f89450cda))) (q (q (w 0x33162898692997f 0x32da663c2f70329 0x23140ca80cd102e 0x1fa464548179962) (w 0x1d444a48cb793e2 0x250c4fa8ae50796 0x246440b89370bce 0x196c0c78bc3063a)) (q (w 0x3a445285b70cba 0xadc0ca80e51106 0x32c446288e303c6 0x188c4f243cb996a) (w 0x250240bc6a90d56 0x205c1e589f5945a 0xf2e65f8cc70d52 0x27d647f867713e9))))) (q (q (q (q (w 0x27d45e1c4d70d4d 0x32d21e5c1950796 0x251c33a88ff0dba 0x28b42cb43cb8796) (w 0x19b44a3819509b2 0x250433888ff03f2 0xf2e1e589450cde 0xf2c0ca80eb1495)) (q (w 0x10b4015859893eb 0x38c52545999496 0x250265ac3cb032a 0x6541e586770b32) (w 0x19d44a38a2d11fe 0xf2e47f86771282 0x274417483631949 0x197415b8be70ea6))) (q (q (w 0x32d44418195019a 0x19d44a38cb1118a 0x25041e585ed126e 0x32a44a288ff0cee) (w 0x238c3138bc28797 0x19d44a381950796 0xf2e47f86771282 0x77c47186271455)) (q (w 0x23140ca83cb03a2 0x250433a89471962 0x6564fa88ff0cee 0x154a1e5c7070ed5) (w 0xa24106459982ee 0x28940a9857093eb 0x3296297849b092a 0x1b4c1df86bb1291)))) (q (q (q (w 0x18043f3879307fe 0x289420a847b0b12 0x65449d818302a6 0x276c1b186091266) (w 0x1f9c3ad8be69953 0x105422d8589126e 0x2c1a658c5b7032a 0x292c3b881cf0dfe)) (q (w 0x289406680e705e6 0x15c431886031962 0xed41598ca51952 0x1824499819511c6) (w 0x14bc34885b713b6 0xd8c4a088ff03ce 0x276c49d89f51572 0x2f9c49b49f5918a))) (q (q (w 0x250c3f385e70eb6 0xacc20a8b410b12 0x238c512891903c6 0x27d41d782f7063a) (w 0x16dc3048933032a 0x14bc4ed86ab1282 0x2ae41da49f5918a 0x162420a8a2501c2)) (q (w 0xb54175877113d2 0xca447f891903ce 0x23144fa8883066a 0x16dc30481951276) (w 0x276c35583631282 0x10cc62e49f58a5e 0x1dac07d84f9160f 0x289406682ed127a))))))) (q (q (q (q (q (q (w 0x329634482d5032a 0x11ec0f6862311c5 0x16043f3877505d6 0x15cc65284150936) (w 0x220c49b894305aa 0x17cc2f488ff1232 0x27d41998327067a 0x24ec29786ab06c6)) (q (w 0x16dc4ed8609032a 0x27d64ed8a2d1282 0x2f62516c75717cd 0x142c3494ca58566) (w 0x321a4fac9f51953 0x2f9c5bc8937043a 0x1dc406b86ff056e 0xd8c1d58a09114a))) (q (q (w 0x220c16a81950d56 0x77c19189190676 0xfe45e48339118a 0x14bc54388e30d3e) (w 0x142c34985b713ea 0x2f2615b8be693eb 0x330a643c7ad0ee5 0x1a4c19c88c50bae)) (q (w 0x143c2ee89369963 0x250419c88c51486 0xce44624cb19962 0x32c44a189370b96) (w 0x35c4524cb194fe 0x32d6289853d1106 0x115408a855909d5 0x1df439487370f5a)))) (q (q (q (w 0x10cc07d830b0ef6 0x44a2acc4ff0d12 0x24f265fc30b0eee 0x231410e80510ab2) (w 0x24dc19d83391106 0xb5465889f5127e 0xc8c48c832f11fe 0x84c2d9455994fe)) (q (w 0x330e16a8cbf1963 0x32d406b8a991149 0x24dc21d80511986 0x213434580fb0a1e) (w 0xcbc47f83231232 0xcec441869309de 0x15644a18339118a 0x10645e54559927a))) (q (q (w 0x44c5f584570492 0x1dc439b87490dfe 0x12e402884ff0ee6 0x250449b89fd03ce) (w 0x24d449c85e10bce 0x2c3a54cc5b7032a 0x92c0ea81e50532 0x1bfc5768beb15c2)) (q (w 0x1dcc3b889f10e6e 0x1a240288cbf0ed6 0x2fae16a84ff043a 0xd8c65ac81711c5) (w 0x2fac17782ed03be 0x16dc0ca89351272 0x156454c894305aa 0x160a5f5c9f5127e))))) (q (q (q (q (w 0x1fa44f4859f0c9a 0x79c388876b0ee2 0x17b44a0857313fa 0x1a2410e8beb126e) (w 0x24fc0ca8a991286 0x1c462ac85b713ea 0x35c38883231231 0xeac45283a511fe)) (q (w 0xbca388c33b1106 0x160c54cc7e70eea 0x25040f686150ae6 0x65438888c50bde) (w 0x238c1b185590b6e 0xe9447f80d70752 0xcec44183ab114a 0xadc0288b0c8e23))) (q (q (w 0x179c4a088c5126e 0x250a586c5e10bd2 0x13d42ac8b0d0e22 0x35c1d488e3127a) (w 0x22940c883a511fe 0x220c4fa893f0756 0xf942a845598676 0x279430086b90d76)) (q (w 0x24fc36889490d56 0x15662ac86a913ea 0x32ba388ca771291 0x15662ac893313ea) (w 0x28024f2c50f1639 0x1bdc3cf49f585aa 0x1aec0bf8550961b 0x1f0c2724beb8d72)))) (q (q (q (w 0x133e26786a6995f 0x1ce2605c1e71815 0xecc3574cc781ae 0x1c5438780789993) (w 0x332e0ef824c8e1f 0x13aa51bca371041 0x74417d4c899912 0x333e11a8314999b)) (q (w 0x250a668c31d06d5 0x92c4a0821d0bc2 0x18ec5914cd39692 0x16e45d54b238d06) (w 0x170c21984549757 0x17440f3824699ab 0x156436d894699af 0x18440f38acc99b3))) (q (q (w 0x336e5d282ea959b 0x2d243a989d114e6 0xbb266ec61103ce 0x1bd437682d901a2) (w 0x40c18a4cdf8e2e 0x156436e894699c3 0xc8c672c93319c7 0x33a621984e899cf)) (q (w 0x3396441833b19c9 0x1ea62c087a9089d 0x2502675c0e109c1 0xeb45064ced9606) (w 0x33be1548238941b 0x1cac18586690b41 0x1a243e587c70efe 0x33ce64d85a099e3)))))) (q (q (q (q (q (w 0x10cc678ccf109d1 0x33d634480fb09f2 0x339449b85cb127a 0x33de6738919043a) (w 0x1de45398acd19d9 0x65449e80fb0616 0x1a246728559128e 0x246416a8cf7043a)) (q (w 0xcbc47f4cf999ce 0x338c4998cf919f7 0x33e42df8cec99f3 0x33b667b850f19ee) (w 0x339c48c82d519f5 0x32c267bcce31266 0x250c4f2884d0876 0x32441854cf999da))) (q (q (w 0x24fc27a8cf719f2 0x24f434580fb1952 0x33f66728ce71232 0x1a2c67b8cf90615) (w 0x2464672893d01f6 0x8544f74cf999ce 0xac466f49ef8432 0x92412581d505ce)) (q (w 0x1cdc08a819913de 0x1dec3be89d10dfe 0x15142ee8cf90ef2 0x330c06c80d119fa) (w 0x279449b843b00a2 0x24e4654893f09ea 0x654426884b126a 0x3ec3458ced1286)))) (q (q (q (w 0x339c48c8ce5127a 0xb9e671893319f6 0x1bbe37780d5033d 0x1dfc08a81631659) (w 0x1532661c0fb0e06 0x334c67d47d38fa6 0x337e59687f919a7 0x24e43bf875b1986)) (q (w 0x33dc67189331096 0x1442db8ce71232 0x24f42f3893709f2 0x250c17386c519ca) (w 0x33e62ac894719da 0x1cb431b80b30ca9 0xefc3fc82190d7e 0x3ec3458b2d0616))) (q (q (w 0x339c669891899f7 0x1442db8ce31266 0x250c17385e7126e 0x1bba669cce519da) (w 0x1bfc66982c10562 0x139c2a08cfb0ef6 0x24d449c8113022a 0x3ec3458cf71096)) (q (w 0x13e40288ce71232 0x339449e85e7126e 0x1b144a48ce319b2 0x1f9c62288050f96) (w 0x15644a3861119f2 0x17844a085b7032a 0x1bbe676894305ce 0x1cd44f886ff19bd))))) (q (q (q (q (w 0x212c49c86ef0e5e 0x24f467b8ce71232 0x179c49b80510b6e 0x1b14671893319ca) (w 0x251c676894305ce 0x5bc5a846ef8ab2 0x1f2c37784e702ca 0x24dc02884f919f2)) (q (w 0x1a2c07d82e70bce 0x33b44a18cf7127a 0xb9e6728ce71232 0x62c2a28bfb0229) (w 0x151604d80668317 0x251c19c86dd1265 0xb9e17388c50ab2 0x168a2accc5d0fbd))) (q (q (w 0x1f8434746ef9446 0x1392511cacf1097 0x1b544a24b518866 0x19f449e4bfb85ce) (w 0x336619588fe99a7 0x5640aa84a10119 0x6bc0d180a68943 0x338e0f3858899bf)) (q (w 0x1bc2672c1ed15a9 0x19a42c341dd83ba 0x34c1764ce785d6 0x33de27b893c99db) (w 0x334e1738cd31289 0x33e617386e31289 0x251a67dc74d0de9 0x121c20e4cfd97f6)))) (q (q (q (w 0x246267fc5870b06 0x325436586010e22 0x2a1c47189db08f6 0x65449d87d10a5e) (w 0x24cc0db82e7128a 0x1c465fd894719f2 0x1eca3e8c60913b5 0x14bc5d687b38c8a)) (q (w 0x24ec42686cb1292 0x24cc0db82e7128a 0x2fec4a3851719f2 0x32d2388c7111286) (w 0x160a426c3630706 0x1e5c20e47e18fc2 0x121e243893b8dd2 0xb9c4a28711174d))) (q (q (w 0x2e9e53e868e8e23 0x251c4268cf716f5 0x24cc190891917f6 0x2314388893719f2) (w 0xbca388c2e7128a 0x213640e8775109a 0x13ec49e4937832a 0x25143888883196b)) (q (w 0x21343474cf785ce 0x2fec4a38cd319ee 0x79c388888301ae 0x25140ca88c50baa) (w 0xea440b471185ce 0x35c49b81ed11c6 0x160a40bccf91266 0xcdc388484d8fa2))))))))) (q (q (q (q (q (q (q (q (w 0x220a49bccf91266 0x205e67e8937102e 0x24de17385cd1289 0x65449b8cb50d1d) (w 0x334c40b82e7128a 0x65419b8882832b 0x65667c89330e22 0x3392388c57518d9)) (q (w 0x205e33f82d50706 0x198c33487e10d1d 0xb6c06882ee8fc3 0x19fc56a493783ce) (w 0x87467a4c6d85aa 0x21f447a88e911de 0xdcc1a84cb583be 0x2c5e2518b1699a7))) (q (q (w 0x339615282a9039d 0x26ca50ec9951439 0x2267bc6e10d96 0x22bc23d4cf9805a) (w 0xbac33386a2915f 0x33f633a89d1104a 0x16ca680c0d705d9 0x340e10081f30f5e)) (q (w 0x34161c3837b12b9 0x1b9c683c6d112bd 0x26cc36289b09a13 0x34365d282f09a17) (w 0x45a21ec5ab0879 0x40a023c0d9008e 0x16e42cf417982f2 0x12cc35c45ab8ae6)))) (q (q (q (w 0x1a045d54d0f896a 0x15cc2dc85829a23 0x345633986111a27 0x345e33a8673121d) (w 0x133268cc1ff14ad 0xdd446f4d1b892a 0xdb447c4d1d86e2 0x2b7268ecd1d122a)) (q (w 0x3ac0044d1f82f2 0x3ec644859c9a43 0x344a644c6890866 0x2c8630a81ed1642) (w 0xc3e3448cf3061d 0x1aa23ecc7d90abd 0x9842ff4cf3875e 0x1eb433545ff8c72))) (q (q (w 0x1b744aa466b89d2 0x1aea692c6db1a47 0x27dc2ce4d2787d6 0x105c20c89dc9a53) (w 0x16f42b98b2a9a57 0x2cae41286a28b7b 0x344a696c22d0b5d 0x34be33b81ed0c2a)) (q (w 0x312a29fc53f0d59 0xea435586a9093e 0x34ce0738a609a63 0x10ea69ac39f0d5d) (w 0x34de2d9843b8082 0x16ca69cc61f0d51 0x39c5334d3b8bca 0x34fe1188d3a9a7b))))) (q (q (q (q (w 0x35060f9820114cd 0xba6174865d05e5 0x31c252814f0261 0xa14140828706b6) (w 0xa0603f802d0042 0xa1e1d986230d59 0x132a6a1c50b133d 0x267423d4d458922)) (q (w 0x13e465e81109a8f 0x172c67a4d498866 0x35360248ae09a97 0x25226a5c21d1a95) (w 0xebc1cc88fb101e 0xbac06d8c649a9f 0x13d465d4c6585da 0x188c3544cbb81f6))) (q (q (w 0x9662a282589aa3 0x15161b283c1175d 0x161c2c180d9090d 0x274453989fd126e) (w 0x19dc0df830b0ef2 0x25bc48b820f05aa 0x23744dd81d110ea 0x354e137835e890f)) (q (w 0x66422a8bdd0229 0x2f7c22a44bb8976 0x1d5c1754bdd95c2 0x355e3bf87269aab) (w 0x35662e282bf048d 0x2eca6adc1cd0475 0x2143e74bb38102 0x25126aec39b02be)))) (q (q (q (w 0x10421f494585ce 0x1eee02087ba887f 0x10f2045c49d0115 0x265423d443d807e) (w 0x23b6476847a9abf 0xb32650ccd11941 0xb845f242cd8372 0x326616b8c9897cb)) (q (w 0x27d2642c6731909 0x16e459149f58cee 0x33462f88d189647 0x2eea681c5e51a05) (w 0xe444184bbb9076 0x31ae4568c6a9063 0x2b3249dc40f1275 0x19743f04acd8b8a))) (q (q (w 0x34663438c5c8fc3 0x151a5d6cb891759 0x12ac2a445478956 0x32763448c9c8a93) (w 0x330264bc035192d 0x1a2c6494cc18d0a 0x27be01b89ee9927 0x34aa644c4f91911)) (q (w 0x13fc25d4d2b881e 0x18b6014862c8977 0x33c266ec67519b9 0x172c5ee4cf18d16) (w 0x35263438d4897bb 0x18be31784770c69 0x24da31ac67713f9 0x19dc60549378cee)))))) (q (q (q (q (q (w 0x2b3633a8acc93fb 0x18b225dc04d0975 0x174466e462d8856 0x337630183609817) (w 0x2f026b0c77f0fcd 0x7c45b14bc18bae 0x35961df86bc9ac7 0x25fa2a1c7550a85)) (q (w 0x26c26b3c7550de6 0x6c46b4c95d0dce 0x14242b84d6b835e 0x1d140ce4d6d8a62) (w 0x15cc4258c02833b 0x75437847458cde 0x1f40af484b83ca 0x180c1ac41af835e))) (q (q (w 0x35c6134828c9adf 0x9c61ed827106b1 0x6646b9c04b0229 0x35de0fc82fa9aeb) (w 0xd726bcc49109c1 0xf7c1ac4d7b87b6 0x35fe53e8be69afb 0xb626c0c76d05d1)) (q (w 0xf445df4d8381b6 0x1aa424f86aa977f 0x348e69189b09b0b 0x25e26c3c6110b11) (w 0xba26c4c5d10bba 0xb141fb4d8b93d6 0xb546b08aec9b1b 0x1b1e3638d0a9ac3)))) (q (q (q (w 0x363e46a85b911ad 0x363c2e885c51369 0x363614f8d8c9b1f 0x11ea684cd091a45) (w 0x7d45064d918c52 0x364e24a84c8941b 0x2aea6cac2bf1681 0x364c0634abb8736)) (q (w 0x101c1ee80810522 0x9ac003839b067e 0x364e002806b141a 0x3422683cd0712a9) (w 0xe6c6c98acb07b2 0x29a6c9cabb04d6 0x8a41af8d9782f6 0x364c0f88bb700ce))) (q (q (w 0x9ac00380050736 0xd7c6728d9680cf 0x1c1cd81f1176e 0xa2c303422984d6) (w 0xfa41fb8ce5055a 0xf7455a835f02f6 0xe6c044808108f6 0x16d2145c26b000e)) (q (w 0x364e3008bb78876 0x2ad4564cac9176d 0x337c6928d6a9b2f 0x365c24a809b018e) (w 0x7242fb8d9308f6 0x1ac148828d0b1a 0x141cd80670452 0xa2c55d826b000e))))) (q (q (q (q (w 0x8a616a8b2c80cf 0x348a6b5c6211b21 0x1c1628abb0dce 0x2572691c26b00ce) (w 0x19c1628d231a4a 0x19e55d826b000e 0x1ee2691c2bf11a5 0x2e7a3dcc1f70c52)) (q (w 0x3632033c39b00ce 0x2d9411582cb156a 0xa2c135839b000e 0x47c1898bb88457) (w 0x30414f80a7017a 0x17dc3494d8d82f6 0x364e2898ac91b23 0x1ae26cbc2bf1181))) (q (q (w 0x2d7c29d847b0c02 0x35ac0e48d93156a 0x8ac6c68291051a 0xd7c145817b0aa2) (w 0x19c070851306b2 0x19e13580070736 0x2b22115c50b1b21 0x9ac148828d0392)) (q (w 0x15a406280a69593 0x154c56480c1053e 0xd641af817b000e 0xf7c19f4ac984d6) (w 0xfac4e7815f01c2 0xa4a5afc53107da 0x8aa6c6c1f71ad6 0x28342988b5f1592)))) (q (q (q (w 0x142c1ac828b1b1a 0xe6c003826b00ce 0xb2c67280a680cf 0x5ec03381f116ca) (w 0x1c1ac835f0516 0x73a033c26b0736 0x9ac0f88b65049e 0x2ee4555833e8457)) (q (w 0x13540af424f8622 0x2f41274ac989b2 0x73c06082c5014e 0x2834003828d19ca) (w 0xa2c115835f02f6 0xe6c033826b06b2 0x11942f3843e849f 0x3145648b5f88d6))) (q (q (w 0x30414f80a7017a 0x16bc21f40c58a1e 0x14c42b5445988b2 0x143c55a8d1b0aa6) (w 0x346e36d88da96cb 0x3ec2434d9191a6 0x2704345821d0ae6 0x24c44dd89a91136)) (q (w 0x1b1c36889b0890f 0x2b32243cd91090e 0x24044ab891b1ac2 0x2aac35c84868d8f) (w 0x35a2555c4411772 0x2aac1ec8d619a4a 0x16dc5b28bb30aa2 0x180422c84670b6a))))))) (q (q (q (q (q (q (w 0x2aec5af849508f6 0x8ac0028d8d141a 0x314148824f0392 0x2b24003835f02f6) (w 0x143c13583590516 0x2d92555c39b00ce 0x14c42b44ac9817e 0xf7402f84868ad3)) (q (w 0x363c2208d6107b2 0x2aac56485530ad2 0x8ac12780c50522 0xd7c0bd828b1b1a) (w 0x2aec135839b06b2 0x143c0038005141a 0x17c19f40c580ce 0x31455a83df07d6))) (q (q (w 0xa2c003822b141a 0x9ac1cd806706b2 0x6ac19f40c59556 0x34220d5cab507d6) (w 0x6ac22d85530ace 0x52c2708693080e 0x8ac4f280c5029e 0xd641af828b02f6)) (q (w 0xe6c55d80670a1e 0x19e506826b000e 0x3164ae86e31385 0x27140d5c6c51385) (w 0x26dc30889c28457 0xa2e29d84a4849f 0x358a243c6e312b9 0x1b744ad44a5845a)))) (q (q (q (w 0x2712555c6d50ad3 0x1b744ad8d7d0d8a 0x9ac1cd80670daa 0x25746be89c69593) (w 0x2b244e186e30d96 0xe6c13580671576 0xa86150864880cf 0x2aee3348661060d)) (q (w 0x1b74564c6c512bd 0x2ece341890a96cb 0x92a684c76d0221 0x198c1824d618eb6) (w 0x79c4884305861a 0x1b14498430d936a 0x2b926b1c9f11706 0x5ac0884d699476))) (q (q (w 0x364616a82ea9b1b 0x1a4a514c1f31451 0x2b0a6c9c59509a2 0x19dc16a8d2f03da) (w 0x1ae44ce4d9986f2 0x15b26cdc4b50966 0x27f26cec1b30a6e 0x2b426cfc1e71586)) (q (w 0x36860f389fd13d6 0x368e25a84b10b59 0xb7e16f80f30615 0x9f2364c6c91b35) (w 0x1b026d2c2b303be 0x27ca360c4b3096a 0x202464c4da7831e 0x36ae0f382489b53))))) (q (q (q (q (w 0x25ca6d6c6771681 0x144c287888d1a96 0x2e260db8b889b5f 0x16d26d8c52f0acd) (w 0x36c44c44db38426 0x36de14b82489b6b 0x2efa6dcc3930d51 0x8741824bbf85ba)) (q (w 0x14c38586f49b77 0x36fe59689849b7b 0xba269ac5371a69 0x36bc4c24dc183be) (w 0x371619189229b87 0x368a5c4c5191711 0x1b4c6cd4dc78bc2 0x12bc3688db49b93))) (q (q (w 0x366c36289990966 0x36d46e189909b6b 0x274431a898d1b8e 0x223406b8dbf0ef2) (w 0x26246ce88af1712 0x266425984af0da2 0x37244a88d9b0d8a 0x25446e2847508f2)) (q (w 0xb546e244759b92 0x11d66e4895108ea 0x262423cc6d11b35 0x36760e682389713) (w 0x25cc2b98b031319 0x36d607d8d4b1982 0x26442da8d9d1945 0xf444a289851b6a)))) (q (q (q (w 0x12d4191892305aa 0x8fc25880a50146 0x366c6e489510d1a 0x922051c475077e) (w 0x18d2052c30b1476 0x254223ac1130eda 0x2923b6cdc90646 0x26346c481e71b66)) (q (w 0x26446e38da30bce 0x12d44c280fb1b5e 0x248c34282d50962 0x1442878972814b) (w 0x366c051876d014a 0x28c19d888c8147 0x2422051cdc912a2 0x2542051c0a3065e))) (q (q (w 0x28ba051c0a31b92 0x33ec11340a58762 0x12d66c182e88963 0x26723b6c1350261) (w 0x28c4ca8d0f0d96 0x223610e8baa8147 0xc2a484c52f1491 0x8d40e7492393de)) (q (w 0x28e05188ce92e7 0x233e2b985b90b01 0x28c364833912a1 0x28c36a89948147) (w 0x34406c86f68147 0x26161c983588d93 0xd6a4c6c6f70f49 0xe0c4f349918726)))))) (q (q (q (q (q (w 0x13e407d8d189757 0x142c6d84d0f8866 0x12bc25984791312 0x1b0223cc0a31332) (w 0x1b8c4ce895115b6 0x12cc297856d0d96 0x266423c8995095e 0x22e2051cb890146)) (q (w 0xdec4e18479945e 0x33fa257c36306fa 0x22ba259c6610cae 0x3142360c53d0a72) (w 0x202a4a8c8bb0a76 0x14f44e1498981ce 0x189c47749959172 0x355412649999342))) (q (q (w 0x161a4cec6630cae 0xd8c5174adb9612 0x33fe3ab86f29713 0x3556331865705de) (w 0x1926c1c0d71429 0x31c1f44d9b8176 0xac00f8295092a 0x14d40af8a670006)) (q (w 0x357c04480670366 0x368e05183d9172e 0x36be30a85d11805 0x36ba6d8c5d10b05) (w 0xbba6d7c6610cae 0x79c2e8861113da 0x36ce33086630cae 0x36d634286831249)))) (q (q (q (w 0x36d26dfc03f0b65 0x1b4c34189530646 0xbaa33cc6791852 0x10540e884571652) (w 0x198c32b85910b26 0x36d61b186aa9653 0xdc445c8da31289 0x232a6d1c363070e)) (q (w 0x235a6e1c5e90bce 0x14e46af4dc5864e 0x372620a84e09b8f 0x372e311862b1a8d) (w 0x37360518b9508f5 0x37345b386bb11f5 0xd944a283591b0a 0x2e7c1b1868d06f2))) (q (q (w 0x1a341b2894506c6 0x14f46e586ae9b9f 0xd8c6e783eb117a 0x1a341b2894506f6) (w 0x180c4764dcf8cf2 0x23ec6c286a91596 0xde41b289451b9e 0x373e1b1868d0cf2)) (q (w 0x2394565836d1289 0x1aa460b86230c06 0xd8c346895f1b0a 0x22bc311889e9ba3) (w 0x2aa66c286a91552 0x19e41918dcf1ba1 0x3746051847a9b9f 0x28c605183631461))))) (q (q (q (q (w 0x11ea6e9c67916a9 0xf7c6eac0a3171e 0xcfc3548d851ba6 0xd8c08482e51b9e) (w 0x376634588ee9baf 0x375c4a28ab706da 0x2ade3468dcf1462 0x229a5a7cb4f138d)) (q (w 0x373e68288bb06fa 0x39c6ebc42b09c1 0x376c28585509bb7 0x2409786bd1bbb) (w 0xfac5cc835b1b9a 0x373c0338679169e 0x28c1b18ab70646 0xa045c8871e9bbf))) (q (q (w 0x54424c849f0926 0x2403f8dcd1bbe 0x2e641ad83e9025e 0xd8c1f58acb00ce) (w 0xc8c6e78679169e 0x25720a8c0a3156e 0x1a344a28ca106ca 0x25741c288e48503)) (q (w 0xa040a88a8d951a 0x26fa0a8cab70646 0x24bc62886890c82 0x2b2e34587f48503) (w 0xb141484b919002 0x11ec042826f171e 0x11ee0518b9f1722 0x22bc3448641116d)))) (q (q (q (w 0x19043f74ca19146 0xc42487b50d12 0xa041c38ca108f6 0xa0635d8363173e) (w 0x11ee497868b134d 0x3286451868b1161 0x2d52140c2811ba5 0x19e41408dcd87be)) (q (w 0xb940a8833f156e 0xac0af42818212 0x377e044828d1736 0x37726f0c1511ba5) (w 0xd741628b9b025e 0x14ec0ad4b9b8146 0x337c5bf8b05025e 0x2e7c5c88b9b04d2))) (q (q (w 0x2e4605180890d7a 0x2e6e0f386110b05 0x2e440018acb1091 0x424172833f173e) (w 0x378423d83871942 0xa040a88ab706c6 0x54419f86791b9a 0x552140c10905ca)) (q (w 0xdc423d41558266 0x2adc3468281128a 0xe144e3428182a2 0x37644704acb91f6) (w 0xa0423d83851723 0x2d520a8cab702a2 0x188c6a34281864e 0x254a55bcd850d52)))))))) (q (q (q (q (q (q (q (w 0x25625cfc91b0d16 0x2e7a650c91b0d12 0x25626e6c47b06fa 0x37326ecc9bf06fa) (w 0x54419c83271462 0x3736631895c9463 0x28c45c88379173d 0x5460a883270672)) (q (w 0x17444f6c9ed05d5 0x297430489bb03ce 0x198433186570d52 0x1444f289809463) (w 0x35c33c84ef167e 0x355252ec6570cc6 0x179c4dd898103ce 0x63c52e86931486))) (q (q (w 0x28c41d988bd01ae 0x26a2518c1510cf2 0x237451889c10d0e 0x273a518c67912be) (w 0x28c05349cf8146 0xf7605183dc814f 0x280a1f4c0a307d1 0x28c4034a038146)) (q (w 0x29760518a94900f 0x2dba54ac0a31569 0x28c0604ab58146 0x20c605188308183) (w 0x2c12162c0a30589 0x28c66f4b058146 0x19e051806696df 0x35aa4fdc0a313f5)))) (q (q (q (w 0x28c55c4cdf8146 0x28e05182c69573 0x28c4163cb65138d 0xc8c5aa4a318cf2) (w 0x2d4e33c8b5296ab 0xa0433c8b551461 0x2d544af4a318cf2 0x26025aac6790dce)) (q (w 0x300c4dd8c311792 0x142c30486930b6e 0x27a4330865713b6 0x77c50487710dfe) (w 0x23ec0a886630cae 0x19e45aa89b31462 0x14461889809aab 0x1984642824d1376))) (q (q (w 0x35ac2db8ca89ad7 0x24c4191895f0566 0x271c5a986ff13d2 0x77c5048d550ee2) (w 0x2d544d9828111ba 0x198c32b8a3111f6 0x3742140c1510cf2 0x1a2c4ba4a318852)) (q (w 0x337c2c94b53923e 0x249c345899e96ab 0x13842c586a69aab 0x1b0430f8a269ad7) (w 0x2e1445f46c19ad6 0xecc5174ddd96e2 0x1a4c2f489a29bc3 0x2f9c0e88a329bc7))))) (q (q (q (q (w 0x143c4698d2312ee 0x269a6f2c6930a16 0x379e52189bf0d0e 0x26ac6f4c1e70de5) (w 0x142c28788d312ee 0x188c3158c349bd7 0x1b026f7c8bf1bdb 0x209a360cd930d22)) (q (w 0x7443608ddd1bc2 0x35562858d548d83 0x24ac6c9c6871249 0x1a243458de29be3) (w 0x355434985e91be2 0x37ce29c8dd09be3 0x35c3604df58d4e 0x1b0617682eb019a))) (q (q (w 0x37de477868711e9 0x268a6fcc4db0b21 0x364a6fdc92b0d16 0x77c6fb4d938d12) (w 0x25ec4ed86f30c4e 0x290c58189ad1b8a 0x1bcc0ef89989b8b 0x23444cf897513b6)) (q (w 0x2c0c2be8dc50d0e 0x198c32b86c09b8b 0x1bfc6e246c182a2 0xb9419f86c10ee2) (w 0x25e26e2c3f90212 0x198432b8977109a 0x234c42688d49bef 0x198432b8df70de6)))) (q (q (q (w 0x13e40288b3e9bef 0x195c0f389a112f2 0x37b44ed4dfd8cc6 0x35c0c78dfd11a6) (w 0x37dc6ee8de1104e 0x268434389b49bdb 0x26b4343899e9bef 0x235c34388d09bfb)) (q (w 0x276c304858303ce 0x37b44f28df71bfa 0x16dc0a886610cae 0x1dc44f486ff0d26) (w 0x30b26e2cdc50d82 0x1ba438a80d10312 0x1a1c10b821b0a0a 0x1e5c3ca89bf0f9a))) (q (q (w 0x25fc259824713ca 0x11439b86ff13d2 0x1dcc3b880510096 0x26e40f382eb133a) (w 0x265c46d82bf1bce 0x16dc6e2887112da 0x1a3433186570d26 0x37aa259c6e702a2)) (q (w 0x1b043b886ff1bca 0x12cc348850b1362 0x1a2c4d044b38dce 0x1b9c6f845059252) (w 0x268a259c4b3064e 0x12ca360c97b09f2 0xc8c5a944b38dba 0x1a2c4614795929a)))))) (q (q (q (q (q (w 0x30b646388d10646 0x37164aa8323124d 0x37964ab83230a09 0x30226f3c60914d5) (w 0xbac4ce87710ca2 0x1984331865703ce 0x1eac0c887d8933b 0x1f6625c84ff17a6)) (q (w 0x1a4c2f384b30f29 0x37ae2f08de49813 0x54460480511339 0x12cc3498deb0b6e) (w 0x25624cec4b3185a 0x37ea604c9530d0e 0x30241918d939b26 0x37ae29c8c169813))) (q (q (w 0x2676259899d1811 0x2ca46f6c625182d 0x37144ae84b90bba 0x28ca594c2fd0646) (w 0x13bc5948c830392 0x2ef461687950a16 0x1a44287843b0b66 0x1b6c6e24b299812)) (q (w 0x1b6c6aa4c8385fa 0x2ca62858b291906 0x1dc437f8cb10491 0x79c32b866305d6) (w 0x1445948de50bae 0x1e5461681510502 0x3024348850f0876 0x2e7a0a8c4b3133a)))) (q (q (q (w 0x12cc0a883270672 0xa06617871282a3 0x254a259c1c90471 0x5e41ad47958d0e) (w 0x230c34588d0933b 0x30263118c349653 0x30b64c085f311b9 0x2712617c9cf1759)) (q (w 0x2cd633c8151166a 0x320e2f18a1d14a1 0x256a658c6231abd 0x267a6aac1511516) (w 0x19f44a98de58dca 0x2a0c46c4d559aaa 0x26f434389a49be3 0x109c07384e09bef))) (q (q (w 0x37f60e885969bf7 0x37926ffc42709c1 0x28744ed4de58cfa 0x380e6aa81511c03) (w 0x18243b889e91b61 0x195c25789db05d6 0x2b04702c6610cc6 0x35541728e03136e)) (q (w 0x380e0a8895b11b2 0x381e31486211abd 0x380c704c6dd1385 0x1b8c701c15112b6) (w 0x380e701867d12a6 0x2fa2705cd851abd 0x27a46d789b71906 0xadc50487710dfe))))) (q (q (q (q (w 0xd8c1d488f703be 0x195c53b86411c16 0x24b434389bd0cc6 0x5444e28e030d16) (w 0x1b6c4e14be98cf2 0x38364d781511907 0x38326edc53b1bb5 0x2fa60a889a517d2)) (q (w 0x36bc2c18de711ed 0x379e33086570ba2 0x2e6e33086571735 0x383633e86e1133d) (w 0x1a9a707c64114ed 0x384e29c8e118c4a 0x9225f4ce0d17d1 0x3742706c59503a2))) (q (q (w 0x38044e14e158c56 0x187c6e84e1782a2 0x386e70989db1c33 0x384270ec67d134e) (w 0x19046e84e118a66 0x19ec5c089a314ee 0xdbc45d4e1f8cfa 0x385e70e8e169c43)) (q (w 0x22e41b18d830fcd 0x195c54d8e0b1bce 0x24b453b86410cc6 0x54434389bd0d16) (w 0x270c4db8ac1134a 0x360e70b815105ca 0x35c2c189eb05d9 0x1aac458860906c6)))) (q (q (q (w 0x198c32b8a9b13b6 0x79c2ea85330cc2 0x269c33e89a11c3e 0x385c59a8d830cfa) (w 0x2a726c1cbe91c06 0x29a6f3c52d0a12 0x14b42b884c51732 0x55c1c881329c2f)) (q (w 0x29c0418e1d82be 0x6cc70b84d31732 0x16a470640838a5a 0x44c07783150426) (w 0x25f427780510bba 0x1a1c4de8de71c2e 0x280a706c68b125a 0x1cdc37f8e0d1732))) (q (q (w 0xe1c17687730ee2 0x28c404188b901ae 0x1af4320854f1abe 0x198c32b8a770f66) (w 0x24b41f08687137a 0x5444d281510d16 0x380c5f48b351b06 0x20c36a8d828107)) (q (w 0x35e66bc85708107 0x93447b82af1b45 0x1dd43ad8a0705d6 0x2e6a6d1c6630cae) (w 0x1442eb8da30fce 0x379c4be4b9b82a2 0x6cc7078d5f1736 0x24b46d980d71172))))))) (q (q (q (q (q (q (w 0x544343868b137a 0xb944db8ac1134a 0x380c0418d8302a2 0x360c36a8be9166a) (w 0x24b434589a48107 0x5440418df09737 0x2fa629c8d468107 0x256a6c1c1790629)) (q (w 0x360c5474da38dce 0xd94458893d07d6 0x18946e84a8f86f6 0x36ce5288d838c3e) (w 0x25e26f8c6231ba1 0xc52701c5d90b9a 0x12142274e0d87d6 0x269c1188a8e9c1f))) (q (q (w 0x19f433d8b811346 0x1a2c18f892c951f 0x385e0418151134a 0x20c70b831f1701) (w 0x268a6aacd551c2f 0x37de6fb867b0cfa 0x357a70fc61f0b2d 0x18ac38f4e238c56)) (q (w 0xb2c53381fb1abe 0xfac5ca806707d2 0xd9445c88f7128a 0x21bc1b1837b06f2) (w 0x2a3c4a9471f9386 0xdbc4534a8f8cfa 0xd944a34e259266 0x2bcc2628d469c4f)))) (q (q (q (w 0x2043e781fb1482 0x12941f481b10596 0xd9445e88fb1292 0x21dc4af837b06f2) (w 0x1c7e38f895a894b 0x29061bd83651149 0x2a3c38f4af39c4a 0x19e4084869f094a)) (q (w 0x12966aa808302a2 0x1c7e4ad837d0e3d 0x19f44a9837d151d 0x3896713895c951f) (w 0x3894631837d1265 0x2a3c38f4c6385ca 0x19e408484a5169e 0x2712252c08302a2))) (q (q (w 0x12bc4ad471f9626 0x20c0848a8f02a2 0x19e40a884a50e3e 0x11aa252c1511bee) (w 0x173c4be850900c2 0x1dc44f485830b6e 0x26dc47b81ed05d6 0x29c24a8a810c56)) (q (w 0x19043228d5f143a 0x195c35e86bb0a9e 0x182443786610cc6 0x32c44f144af93b6) (w 0x2eb423581b11502 0x14242f58061098e 0xfc429786ab13b6 0x16d2030c86f156a))))) (q (q (q (q (w 0x12542b646798c82 0x1c7e1d989cf0c62 0x1adc38f8e2313c5 0x10ec69d86790b6a) (w 0x1aac25783f100c2 0x8c4172852f13b6 0x5444378d550106 0x254a030cb35094a)) (q (w 0x186030867d0dc6 0x5444ad81511c11 0x1b644d3408380c2 0x19f403089530cfa) (w 0x1eec2d740618106 0x1845cd40838b6a 0x37dc0308b8102a2 0x6cc45c406182a2))) (q (q (w 0x18670b806082a3 0x223a252c62b0a7d 0x12be030889b0d06 0x1aa229fca911109) (w 0x21f4341cd851be2 0x12ba38fc36306f2 0x30a44e244af8652 0x2262257cdd3095e)) (q (w 0x2a3e03087bb8dba 0x2242548c05f014d 0x2c4e19480610dce 0x18459ac3291109) (w 0x355636d895c9853 0x2252589cb131851 0x30a6194888f0d0e 0x2d1a6e9c50b1485)))) (q (q (q (w 0x175c4264b478bce 0x1dc44f48b471112 0x198c32b871f05d6 0x224c5c980610cc2) (w 0xca4030887b1ba6 0x2cd45898329151e 0xc9c0308c2900c2 0x2a3e11a85b28e3f)) (q (w 0x165a589ce070b2d 0x38047044c298c4e 0x26ba6fbc6e7135e 0x2b044db86e71c0a) (w 0x37de17288d91bee 0x3822702c52d1abd 0x37de38f895b1bee 0x225a675c53d19d5))) (q (q (w 0x1c7c6fb8061064a 0x2204345888e8e3f 0x2faa70bc0611bef 0x364a711c6930b52) (w 0x29cc4264e2593ca 0x14140f38cd70ea6 0x198432b8e231486 0x21361098b291b26)) (q (w 0x213423dc6dd08f5 0x38945a985dd057e 0x2ca45cf8e170a26 0x388e6c28dd0909b) (w 0x18246fa4e2786c6 0xbac3b889e90b06 0x290c28281e71c4e 0x364c33086630cae)))))) (q (q (q (q (q (w 0x17842d945058bba 0x19e4282847a9c4f 0x2e7c7128b530876 0x144c4268b291b26) (w 0x37c4478447b9c2e 0x213660488be8a0b 0x2ed2594c39d0d51 0x11ec2574b5384de)) (q (w 0xcf46fb447b8e3e 0x2e6c23d871f00c2 0xc8c6fb447b8e3e 0x12be23d833b00c2) (w 0x225c23d83211735 0x165a23dc061095e 0x9fa257c42d040e 0x11ea30cc61900ee))) (q (q (w 0x11ec33e89531bca 0x12c601b84b08e3f 0x14dc1438e151a69 0x19f445888ef127a) (w 0x11ec1bd837906ca 0x24f670d871e86cb 0x26842ea81e713d9 0x195c4ed8609127a)) (q (w 0x11ec33e86610cc6 0x11ea1b2c71f06ca 0x11ec33e89a70db2 0x11ec33e895306ca) (w 0x195e29e8cc886cb 0x1845c08321111d 0xd961b2847b0cfa 0xd961b28a8308f5)))) (q (q (q (w 0x19f40308325111d 0x11ec5c0836508f6 0x1845d9891680c3 0x8dc1f3831486cb) (w 0x37e06f880a87cf 0x11ee0fc820914cd 0xdae1b58c631229 0x2a5c47f836711bd)) (q (w 0x23041be88da8e3f 0x12d625a82ea927b 0x30ca541c4a917e1 0x212c25a4a97873a) (w 0x61c0c986f4896b 0x2e060ca89408327 0x7e45cdc2091015 0xd64151823a9767))) (q (q (w 0xdec44f423b862a 0xc540e6835897e3 0x2a4601d8a90839b 0x3692604cb6d09cd) (w 0xe42754cc986f2 0x73411d4da5806a 0x8ee1518d5a839b 0x356e33686711229)) (q (w 0x88e376874b0445 0x37026f2cd2f11f5 0x16fc6424df786f2 0xb6c6764c858ae6) (w 0x178c6d944b5896a 0x36ce33b8ad099db 0x1d4270bc39d11bd 0x188c60b4e258e0a))))) (q (q (q (q (w 0x19944f64e298c56 0x299a333c6770cce 0x17c423349ed81c6 0x38b60318e2b884a) (w 0x2ca2717c0e3149d 0x7b41744e319572 0x38d668c876a9c67 0x320271bc4a30119)) (q (w 0x32062d985ad0392 0x10ba4c6c98d086d 0x8742de40298052 0x38e623d82fa8b7b) (w 0x2efa71dc0990119 0x8745d44e3d843a 0x5ee0bd81309753 0xb9433a8d5b1385))) (q (q (w 0x39062f68a509c7f 0x5ee1ac817b06bd 0x338a1afce150d5d 0x2fb45db4ce38cee) (w 0x376c1378dd0976f 0x19c1cd800906b2 0x37b630f8dec9bb7 0x16162c2865b0b11)) (q (w 0x16263bc8a730b0d 0x255270ac3791411 0x35c2721c6d10da6 0x8b42d94d718586) (w 0x391e30f85929c8b 0x10fa724c39d0d55 0x35a45764e4b8b36 0x393602789ee9ad3)))) (q (q (q (w 0x3912727c21d1ab1 0x1b9c4af4e458bd2 0x390e72189b31ca3 0x1612729ca1715bd) (w 0x1aba245c4850916 0x13bc0234e558c56 0x391e2f78e46808f 0x1c3a72bcaad114d)) (q (w 0x96c13e400d801a 0x1442ef824c9cb3 0x397616e89449cb7 0x397e2b985bf1805) (w 0x1c1a730c12513b9 0x9a41694e6385c6 0x3996028824a85a7 0x399e20784130b01))) (q (q (w 0x892734c0fb11dd 0x2aec2d041c5838a 0x39b61018b4a9cd7 0x2ab2737cd4b1215) (w 0x36146254aad8a6e 0x39c646f8c4b9652 0xd8c1bd83791551 0x39ce3158bfc9553)) (q (w 0x30d273ac62511d9 0xccc43f4e778c3e 0x385c7384e79867a 0x39ce3118e729ce3) (w 0x39ee0af808514cd 0x385a73ec2db05d9 0xa8c6ce4e178732 0xa624e80288547)))))))))) (q (q (q (q (q (w 0x207a1b5c3f906d5 0x184410449d80c2 0x208601c8a82903f 0x361a252c3b30949) (w 0x116421d4a838ce6 0x1516030854488b3 0x36b2340c6811119 0xda46d3488d83ce)) (q (w 0x35e62968d7886d3 0x2ea22dec68b0b79 0x18456a4ba98b7e 0x2ebe0308bae95ab) (w 0x17fa51bc061146d 0x19c6ae45ff8d36 0x2c1e3438b069abb 0x1c426c3c6771b3d))) (q (q (w 0x2ac00644138826 0x62e07c818a801b 0x1ab2388c5bf0e89 0x30a2249c493092a) (w 0x1a245d4474583ee 0x17fe30685fe9753 0x32306c6771b41 0x13d40c5400d8066)) (q (w 0x1c4633d87108317 0x30a61cf839d113d 0x24d649a86991881 0x310601c80370b41) (w 0xd422a3c54709c9 0x355c5764d9d8f06 0x39c4014d578ae6 0x368609e83fe9b3f)))) (q (q (q (w 0x1a4a6d3cd830d4d 0x17bc3494dad8bd2 0x37260668dc89cff 0x3a064fa8b2f1705) (w 0x37fa726c0491c99 0x41c08f4e8381c6 0x10bc24d828e9d0b 0x27c424e4e878052)) (q (w 0x42c2744e898426 0x147e28f84e49d17 0x3a3627f84f9133d 0x57c747c02909c1) (w 0x3a4e073815e9d23 0x2eba74ac0fb134d 0x3ec62e4e9781ae 0x170c2e288ca9d33))) (q (q (w 0x96612c86489d37 0x32be2198caf0e5d 0x26b274ec5790b39 0x25dc4cf89271a96) (w 0x3a3427a89749d3f 0x39ea750ce8d12ee 0x299a73dc0670736 0x1b9c4934ea381d6)) (q (w 0x2c9659282e89d4b 0x150c5e04ea781ae 0x27c455f45438566 0x228c6a588b69d53) (w 0x79c6d94eab9162 0x79c2eb8c111b67 0x3ab66fc86a69823 0x32a22a1c3670a85))))) (q (q (w 0x34f473d4eaf8bde 0x150e02885429a7b 0x3ac649483691341 0x3ace15f8369134d) (w 0x1eba75ac5ed14ad 0xda44d14eb783e6 0x63c4074eb9916e 0x3af62f68a7e9d77)) (q (w 0x295a75fc0411ca5 0x118c05f80650042 0x1fba032c42508ce 0x192233c8f500ce) (w 0x1392032c50f0bda 0x189473b4a578f96 0x81c0fb8a669cef 0x3b0e47b8ec19626)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14942159955973048942596),(6,23576857594766550171230217),(8,10920940892388331929605),(20,125357748953229),(35,84632813588743944178704389),(41,9740205143287027277828),(42,193140408490553001469529890820),(48,974901),(50,9187509983536232071320),(51,102815948365981),(52,900812294115631236),(53,900812294652502148),(54,900812294652559497),(61,212522434585259103273066868442397856799337966311882756),(65,130857387237542),(69,108312365498509),(74,14942214005766452543494),(81,869292046204256390),(82,16980025501),(83,95668115996806),(90,126940162754778232313184264),(96,105015240040582),(98,138555109671036),(101,15975105562108967944211),(110,163418362088262686699541282820),(111,9297888682611179692156),(129,10604445847),(130,12215058583),(131,12215107735),(168,9150598476589773553692),(170,56826376431345803499569292),(184,126940679326662691903455254),(186,3383611),(188,10403119255),(189,103366643761308),(197,4353868498390145507336),(201,119686534126683053747314694),(202,837725059920863261),(206,1947304454500553425822304321011718),(207,1947304459941199242945950717706246),(213,138555109138552),(215,66498041368780108037496965),(224,10920940892388331905032),(226,10847144907794861588519),(227,124825206662251983023669283),(230,69520245237368733740368022),(238,982954919004746136508650536964),(240,89464347790447414392070149),(258,125906229436460),(262,1026919682631073957),(264,869298094726373530),(273,1338772745269375909803418336673796),(274,10847144907794660253730),(275,10847144912193109418018),(276,11437373172956055117849),(277,139654890193016),(279,1148545463831879849),(284,819750800968704162),(285,126455314186407),(286,1035927981531660455),(295,1135043460841013357),(300,345766600224705865125995893882824367997060),(312,1058452027922145455),(320,9924807708507631837218),(323,1139539913106366621),(325,8707800064226497896588),(336,139654017663153),(337,100067035119783),(346,89464347776934416151093256),(354,58337570675921678262050950),(355,139654889734270),(358,68009493813730367887212680),(359,93091568025197764837482537),(360,477902286077347973616089956496),(361,58035339221018021035573392),(364,14647012061241271173124),(367,11437512780695071825939),(371,16711630906),(372,1387141674136010772),(386,1396149973036613654),(390,8486529193584326156325),(391,2109625644049131916409294293352470),(431,1139539363350675629),(434,17047126135),(436,26296534919090384597655577),(437,1135009372758876221),(485,11400637341586013569074),(489,118479416146543790589607942),(490,105564659392553),(494,869299743993495686),(499,1040434330542137494),(500,6899906537417474179206),(521,250093812170447533423001124868),(526,1459208065542299652),(527,1459221259950268420),(538,179226167279687),(539,179227241021511),(540,179227241136199),(541,1638599),(542,128106528039079),(543,1884359),(556,130855911088294),(563,8486344533357234012204),(569,14942340130748496445506),(570,2048741264040418498981349084528648),(572,1139547057784029212),(573,1117018613817319544),(579,138551351017593),(581,13134550210374026240036),(583,130567973429475023482552332),(585,139102248345788),(590,1396149973036736550),(592,465517444485211665817465389188),(594,139101979648157),(599,129757741424773),(600,252563344060155608334577418256),(601,819750800968704165),(602,8052879218775196961843489800429574),(605,31435650307131915578294289),(607,12396644407632368042000),(612,123159329734856),(613,114912656949392),(614,123159329734800),(615,16980476121),(642,9335119977567713230892),(654,74961665948353913049776276),(655,103367511427536988922372166),(656,15237560095721850101786),(661,262472305979671133941301526556),(671,9298023787845046935576),(673,2048704128861886609078791503609881),(674,35061247111296446449762324),(675,3813600311999395485091287276343471735079829510),(676,8032096675049588280127517135863814),(677,837755300986986549),(678,12913288357932669026334),(680,15034212510),(681,17047478430),(684,13171506741769000239126),(692,136352327770232),(706,13134568226422339960868),(708,93998262588092412110340132),(716,17047478433),(725,13208400242012121243686),(734,108202661339699891323461673),(767,15495746963707577983021),(773,13134604256868827963428),(774,32644797613773472336879657),(780,90672277539926908315402269),(790,76170960599260626574221445),(791,138554371768492),(794,11363649243207575085076),(799,13503584176538450182190),(803,131407344877742),(804,139654017663150),(811,139104060022941),(812,37178306330818128495681572),(815,777520038636113977860575043625),(819,37178453918299658996064292),(821,2474746160557239868493734651248662),(828,1148547113099509926),(832,13208440770560342286377),(833,16980082861),(864,1035937872303824921),(867,4624864813620432626024280010244137),(868,123615100264523036400721926),(884,14351864145614343290884),(885,14352044320389790793794),(886,14499438098204019703812),(887,113945612425733335698423846),(888,14647012050793696116740),(889,10920801290145732263961),(890,14610172612439680614406),(891,15089733908562725355524),(892,15089787958356128956422),(893,15385134061507276718130),(894,765084727195193116863389728804),(895,3481897),(896,3514653),(897,3547417),(898,15237542081323072151574),(899,15237560108917600305202),(901,3252489),(902,3318025),(903,1582216129874555527191914881269764),(904,36573991003988746660323369),(906,14351918195407746891782),(907,14462598659850004201478),(908,15384809751750262292499),(909,14794640053176776130566),(910,15827531609519291531283),(911,837768498280669245),(912,15532383704339938705427),(913,15237235799160585879571),(914,14056968488200189001778),(915,15938536383718563266610),(916,3481929),(917,3481959),(918,2555776748051376657561661292544006),(921,3449113),(923,3514649),(924,84628386370159656615223316),(927,16980344941),(928,3547421),(929,3481969),(930,1139536612960870563),(932,3514697),(934,3252519),(938,3449129),(939,2531625),(941,3547433),(942,3219755),(945,3416365),(947,3481901),(948,3547437),(950,10604470301),(951,11437512782895236112425),(954,3547445),(955,2547993),(959,3547447),(960,89464348038150891455676424),(961,3416379),(965,11363757328498919055396),(969,3547457),(970,105561103065152),(972,14499618272979467206722),(973,3252549),(974,3318085),(977,3252551),(980,19275996696640531701773554442528407620),(981,3449161),(982,3514711),(983,13355991172),(985,140203236270255),(986,15705145479),(987,14610298737421724516418),(988,125907840114851),(989,138548666179608),(990,109962035494984),(993,3383639),(996,92369849450536),(999,139648849444990),(1000,16980385901),(1001,14462814860124271362078),(1002,125355198283876),(1004,240188780772654427937049911321),(1005,3514721),(1006,89070911914012),(1008,36573991008492346287743012),(1009,3449189),(1010,309517654655852345188011106340),(1012,3383655),(1014,3449191),(1015,126454709911654),(1018,10872717398),(1019,14462814868371346866222),(1020,311984466277949303550063656966),(1024,100066430844982),(1025,89070643478552),(1027,1013405584475758726),(1028,11400632837986386247768),(1029,138549337817212),(1030,123156175028320),(1031,31132238197548901095252000),(1032,77078356111406828315222185),(1035,299612925305010656780795355165),(1039,1396149973036736534),(1040,3763460089245669244944),(1042,3416445),(1043,8412471988114417819676),(1045,107599010154195162095173700),(1047,3383679),(1048,58337570662409229239976070),(1052,1026913082406707240),(1061,119988322805682997972582406),(1062,9335119966570180608040),(1070,124826092412252982304612402),(1094,32644797613767974376046633),(1111,128656551936028),(1127,13134604257418516668484),(1142,128656552067116),(1156,139103321989301),(1169,3456776132010745004018079223040450416768843780),(1178,124828453883730841331204163),(1179,11363649242107258019859),(1181,22972247214591635689095172),(1182,9297969753445880012840),(1186,12483231802),(1192,1135035763789889564),(1209,1040432130646376611),(1218,1139516821349032106),(1220,1134996177076527228),(1222,252561531298705554139634515972),(1224,1139516821349032090),(1226,1117014211945234460),(1228,1139541004564217900),(1230,855787295844008087),(1252,126459139006569),(1253,123155503849561),(1254,13208337187768711438383),(1255,1013405584475791494),(1256,3416373),(1257,3088693),(1258,1387177408666705940),(1259,3449141),(1260,139104060186805),(1261,16980476129),(1262,2150158270771006118228631549427716),(1263,864796144299327633),(1264,206718655995932),(1265,77076068507949713904205980),(1266,16711999689),(1267,11363716799950899027988),(1268,3481957),(1269,2924853),(1270,1116981778298609784),(1271,1582191373794258791636246970105860),(1272,3383607),(1273,215421214094099937019488895001),(1274,11363649245956488470569),(1275,2941285),(1276,3088695),(1277,15705317597),(1278,13134568225872584024105),(1279,2535603292888878115688804153466900),(1280,93091568209848098338783273),(1281,1013416030708703366),(1282,93091568209848098338783277),(1283,11363757354887399489581),(1284,93091568025196665124528169),(1285,886458763938104537794700689430),(1286,99517413482653),(1287,1031417234474451076),(1288,11400484168065083408392),(1289,109961364316249),(1290,15975402818378152689684),(1291,125906229436550),(1292,886400735498763035597200613417),(1293,108203177889075699699343401),(1294,1139547061073256568),(1295,139104060145821),(1296,1139536612423999645),(1297,2454463750953957205017653802631204),(1298,1139547610023493780),(1299,129757741818020),(1300,1121526064956645539),(1301,129757741351061),(1302,11400416626716331769881),(1303,16980082845),(1304,15705350341),(1305,127558718529700),(1306,2150158270771006118235229424582662),(1307,217896187293811511616619069460),(1308,14966554779),(1309,2548009),(1310,10957897434779428896790),(1311,1031427680908771462),(1312,837755296960454709),(1313,136904701681880),(1314,8302025743848535761049),(1315,990910678432129177),(1316,139102986444981),(1317,102265454100538),(1318,255046175978761042409321431052),(1319,105563988983872),(1320,129757943210185),(1321,92919001186368),(1322,92919000727604),(1323,15938518356124035113030),(1324,125907571646628),(1325,94568872706092),(1326,1148524020670529670),(1327,15348236069760230293592),(1328,98966919217204),(1329,136349642924056),(1330,2531629),(1331,136350314561656),(1332,1062955073498193984),(1333,139104060186797),(1334,139103590424749),(1335,1135009364772757533),(1336,1148524020469555354),(1337,3416421),(1338,93393799678285097522987044),(1339,140203706032311),(1340,11363716797201985601556),(1341,96716463911642534359990304),(1342,3088681),(1343,16712007881),(1344,16980222149),(1345,13134644787616005259300),(1346,846776247359135892),(1347,139102986444973),(1348,139103321989293),(1349,136354475212865),(1350,1135012670756855861),(1351,1044962120432017571),(1352,905319193217540233),(1353,16711753897),(1354,1148522920890466438),(1355,1139536614571597997),(1356,13171497719174300729364),(1357,16980123805),(1358,8302025743848334500000),(1359,91270472294443),(1360,90170892574759),(1361,139102986346653),(1362,139103321890973),(1363,1031445275444060308),(1364,1139534405145436213),(1365,16644571261),(1366,139103321940125),(1367,16980074653),(1368,8301940138067320078360),(1369,93469495549991),(1370,1148522920622030982),(1371,1144053406190903422),(1372,16980484269),(1373,1396170314471628838),(1374,846779546565206189),(1375,1396185707433091094),(1376,9150611980239077974053),(1377,13171497719174300844068),(1378,881488572200419183259267137589),(1379,94905362591999278646181930),(1380,139650862653504),(1381,9372080991117005791285),(1382,13134644787066249322537),(1383,13134626775416653520932),(1384,11363716802699946532900),(1385,127558718136453),(1386,36573843362459620236214308),(1387,1062976521021759651),(1388,138548935073820),(1389,89767022219441209998868516),(1390,1148520721598988442),(1391,127008962584740),(1392,89464311009554755215458312),(1393,855786744947376279),(1394,89464311135655545251635236),(1395,217899512208696292325005139988),(1396,113643491624268672593748021),(1397,1143983578275848215),(1398,11437445230550093021225),(1399,99135496273106796059893768),(1400,11363716799401008930857),(1401,864793393506000949),(1402,63145550647122476612680803369643114532),(1403,71334187369106840803901597),(1404,113643491687329514750935113),(1405,1062976521021759652),(1406,66497856892333821625868436),(1407,1139540462862344365),(1408,84628054328766330044620820),(1409,136904567357641),(1410,869292046472691846),(1411,15237474524030059487254),(1412,2924841),(1413,2109588490735310581555671108599816),(1414,11990680904179520684036),(1415,1582191373794443236556237485244420),(1416,1008916277895307353),(1417,9150616492638356144248),(1418,257522660409556646080314417160),(1419,125907840041101),(1420,11474419814281224454232),(1421,71334187369105191335133341),(1422,136904701575369),(1423,14966800539),(1424,287233222680575848485231108116),(1425,13208440770560342548553),(1426,217895582757038166813528195080),(1427,16783288447400322568032357254172934152),(1428,139104060137645),(1429,126035128930346452313145404),(1430,11437373172956055093273),(1431,2548021),(1432,11363757329598632009764),(1433,1013420430231576724),(1434,1121501872612966424),(1435,1143983582705623129),(1436,1143983582705557529),(1437,11437512780696078565398),(1438,11363716802699946532884),(1439,2352977409606350870395089460559880),(1440,287234733911821991750637264932),(1441,70729171052472615723876506),(1442,100615380787239),(1443,136904701649097),(1444,10920927384338698674184),(1445,842272647731773588),(1446,2352908082848419943241010011865096),(1447,9372081002112122069045),(1448,103367511472574634463518793),(1449,9408902456312050704557),(1450,127558718169252),(1451,92369782481033),(1452,2352908083452993533514966081126408),(1453,2393581853172072248880866102132744),(1454,84628054391824420939399176),(1455,9187451440589568508040),(1456,11363757331797655191572),(1457,842268249215500451),(1458,17047224445),(1459,131403183644834),(1460,140202632241335),(1461,837765198806908986),(1462,3088727),(1463,869290396399935622),(1464,1026913077574344741),(1465,2535588435190407518493646237638692),(1466,126457259958377),(1467,11400556238304780271652),(1468,2353017021571877128771592339619860),(1469,36573732681995178113146921),(1470,869299194305052705),(1471,9408708775136103604384),(1472,1026922973514604573),(1473,11437445230550093045801),(1474,1026915276597567525),(1475,7969714099905477402633),(1476,16979828797),(1477,140203505017022),(1478,113643491687329514616717385),(1479,140203639267518),(1480,100067101827116),(1481,8412471985915394564120),(1482,1058450378654703789),(1483,1058450378587480221),(1484,12752183431),(1485,9298190436981158461564),(1486,1058441031329284259),(1487,105565331054656),(1488,11437733491712570310678),(1489,113643491687329513744179241),(1490,107598678076773038303895588),(1491,10957910980217357008984),(1492,13208364209366676987945),(1493,93091568002678666652000276),(1494,631417430230437543553942159494),(1495,35061136435335603819823124),(1496,729666711377092697),(1497,1135033012326801532),(1498,1148547663124029610),(1499,136905171460262),(1500,12215083159),(1501,415961757322706005379592093700),(1502,1148547113166889158),(1503,1396185707433091110),(1504,89464237222574612355031048),(1505,16980476053),(1506,837764099160416317),(1507,11474406286987721490454),(1508,10920801279150615986201),(1509,1582191373794258791633498526580740),(1510,864726316518416407),(1511,106179065807071620372715647736749119029252),(1512,17114316895),(1513,12101501001654193168409),(1514,9298280537558256238664),(1515,2109625633168246083508376011325476),(1516,267426182052018772385477271593),(1517,2150098839976533167854894152990724),(1518,2089306090804246212804507454439432),(1519,2695465),(1520,742796666782169733297973993489),(1521,89464347758918368374235141),(1522,124825391170226766032961571),(1523,10920801280799883427865),(1524,1144053409278304382),(1525,17114710240),(1526,1121527164602753190),(1527,13208332683067693391913),(1528,6346382558636177530924),(1529,51343216404662640004009029381694586886),(1530,1144042963783704774),(1531,1121526065091354788),(1532,292182262275129476396125175828),(1533,12483272762),(1534,128656552149046),(1535,1008892082800304153),(1536,131407546204334),(1537,881448370804924729788666847273),(1538,128656552132660),(1539,1139541013222031412),(1540,13909376508015984435222),(1541,37782658375505168960921608),(1542,2941237),(1543,89463204114834492072730649),(1544,250085953230197253612597747720),(1545,1261056275853246471),(1546,9187527997934338359360),(1547,128656552230976),(1548,1121502421630500908),(1549,1121490869510651948),(1550,224496517633718386492145986908729745885438107503951876),(1551,777463219122592087540249108499),(1552,12618577314011329257494),(1553,17114316911),(1554,17113669695),(1555,732932442903541832069157298212),(1556,1139514622123278364),(1557,1062976521022054601),(1558,9372067513853228417064),(1559,631417430230437543553942134918),(1560,136904567431369),(1561,1139536614571606189),(1562,128656552034344),(1563,15237560108917600051250),(1564,89464347885024655834292229),(1565,1139514621720625180),(1566,1139514621720789020),(1567,108203214755541697383677987),(1568,13208400238713586335751),(1569,89464347903035205851840537),(1570,107598678076773038303813667),(1571,17114710079),(1572,819754096349077556),(1573,9334899280843396980788),(1574,1139541009933639732),(1575,12396644407632099581968),(1576,138554170245244),(1577,11437512782895235981337),(1578,89464348029139843910148101),(1579,93696104730988573316472873),(1580,421969742677092898114105378711087295365124),(1581,89464347821974261319671843),(1582,15237542078024470020118),(1583,84628386437721347741392904),(1584,11437445230550361497641),(1585,1135012671696379957),(1586,534975058430475924070153993122502391513094),(1587,12961311729172319095035640455412973574),(1588,11031504262140027600902),(1589,386269332112014665571836854288),(1590,36573843362459620370456612),(1591,94905178115550791936065567),(1592,107598678076774687773073476),(1593,107598678072269438676475945),(1594,119686534117683002794442758),(1595,9187527986383426224180),(1596,8265010643660253265948),(1597,125905692565638),(1598,12618577314011329257542),(1599,15238014972478085587014),(1600,8560329690579020873893),(1601,138555109081185),(1602,13134644787066249257001),(1603,2810165),(1604,2231322579063310946032723608133657),(1605,7261870238004513334668136271986729),(1606,140203504681135),(1607,13245293721362440577094),(1608,11474406290286323621910),(1609,36573474423075646063558681),(1610,4280108551391263694889),(1611,1764762774112797123438590556241924),(1612,11363739317399145652249),(1613,2941239),(1614,272378244514438206082985115689),(1615,84628054391824421409202196),(1616,1035933479626268736),(1617,869299194237894814),(1618,267426182052032287033119842345),(1619,16980385980),(1620,16712007905),(1621,16980476101),(1622,139103993372892),(1623,84931392723451539549249609),(1624,9335169524310440517752),(1625,2048741269480400219812491260272662),(1626,4665449436845016871649891034931237),(1627,1022615545308111231649531183145),(1628,1044961021121700003),(1629,84628386433217747979804692),(1630,10367601642565148393494),(1631,2393542227302386202213211216969736),(1632,38387195243426663872405526),(1633,1072082673599152034199323746312),(1634,16712007833),(1635,84628386370166254490329113),(1636,90673421260580225223573545),(1637,89464347812967062064930824),(1638,103366240927781),(1639,1040435979809480854),(1640,125907571744937),(1641,777463219196379063835288641562),(1642,99135717634043377827258376),(1643,10920927384338698674214),(1644,869296994005762100),(1645,7221300425027028199148617258672164),(1646,1067482317055287450),(1647,15906676909),(1648,855784545655701656),(1649,107598382910851808959569961),(1650,105015105847459),(1651,7221300425026880611667086758289444),(1652,103367511472571335861411862),(1653,1139529466135158937),(1654,139103724937417),(1655,860287595661549730),(1656,257522661258232982507327111190),(1657,139104060088493),(1658,31435871731112846156939289),(1659,17047486585),(1660,108312969625734),(1661,10883930309550351187974),(1662,126035128867282860168880164),(1663,11400416636062180605977),(1664,93091568025196665124397081),(1665,1040457419346722981),(1666,1135012663307706397),(1667,139653010686016),(1668,11400484171913575448596),(1669,139654889996384),(1670,59156893081821415007425472583042367508),(1671,15237474523479364001817),(1672,1612358492500041766),(1673,13134604257418516668452),(1674,1603350193733672996),(1675,125356406186101),(1676,15237474524030059462678),(1677,138549740183592),(1678,1135006073687089211),(1679,9408681751338913300631),(1680,99516675170438),(1681,1008898681950707761),(1682,15033958525),(1683,140203705983159),(1684,107900983327660189825122374),(1685,2150185509078721673959301611405318),(1686,1071984270166532259),(1687,1603338098971156525),(1688,1139516820677828660),(1689,810737003905851444),(1690,1139540463197839517),(1691,127558852608166),(1692,139103993372860),(1693,1040457421292904614),(1694,614084757305488916328662409336),(1695,1040457421293019305),(1696,1117018613012013176),(1697,136903761068118),(1698,114912388489360),(1699,139653681873022),(1700,31133049917325893372657684),(1701,3800421132487614603289),(1702,89464311009554755215458309),(1703,42208120783796846229567851774746107936),(1704,139103993036973),(1705,1058449279075852442),(1706,138551350796352),(1707,2474746160557424394467522000601129),(1708,10920936398134553395236),(1709,138550545686645),(1710,628940037776913478527738871934),(1711,136355146989688),(1712,15975348768584749072392),(1713,1022615245954447485431978565673),(1714,17114579007),(1715,1042421682784182024677563334681),(1716,255046175757377596626382954532),(1717,9335101965919057543316),(1718,1013424278857842845),(1719,1067482317055295675),(1720,56826413392396192471875724),(1721,84628054184646193696653329),(1722,84628386437713650757320721),(1723,1031427680908894356),(1724,1013428677172789396),(1725,7121289991997915218074),(1726,1148524020469555370),(1727,13909173820740830789657),(1728,1265544484197007380),(1729,16980484325),(1730,16980222140),(1731,32644797613770723155132457),(1732,125357748199465),(1733,1607818055877165076),(1734,84628054283725385901482004),(1735,126459139391593),(1736,11363716799950899028004),(1737,15436529783),(1738,287234733911821997248665165860),(1739,810740296265924657),(1740,3800484178484351377453),(1741,756693258285949060),(1742,126035017979635242799349786),(1743,729669461498568728),(1744,792301272474878621167380504589),(1745,136352327729249),(1746,12618104422856315822087),(1747,16980418780),(1748,2454463750953809558983277610770457),(1749,89464348029142592689324040),(1750,136904701575337),(1751,1603346895064113193),(1752,107598678076771388835045412),(1753,11363649248705535975465),(1754,16980344893),(1755,89464347794952113531158536),(1756,139104060186811),(1757,11437445230550092947478),(1758,1582206226354241226135316910358532),(1759,127558852591751),(1760,11363464594522804396052),(1761,1121524415822626856),(1762,1121519458960539702),(1763,1139547060871864440),(1764,120960775135253),(1765,1144053409479237758),(1766,9298023803238411116603),(1767,1135012669683114037),(1768,1917132),(1769,136904701681889),(1770,140203639013566),(1771,990910679035838597),(1772,9298194946623871098933),(1773,7969849226587675009158),(1774,1026915284315185189),(1775,507612242114560930430376452229),(1776,16979959965),(1777,1121515065813286998),(1778,107603769666379853054386229),(1779,123708817088672),(1780,89464237222583958740738073),(1781,1139539363417817152),(1782,1139541013222129728),(1783,1139541009127276584),(1784,139104127385773),(1785,16980459741),(1786,16980476138),(1787,11363487112520941248532),(1788,1062977070777999577),(1789,990910678767476869),(1790,129757741613093),(1791,990910678767403141),(1792,1139547060536352888),(1793,125357748330601),(1794,1117021365549637752),(1795,1117023015085121656),(1796,138555109081153),(1797,1139547060871594104),(1798,1148520721598955670),(1799,812120101274010199155186147398),(1800,139103590686925),(1801,16980418765),(1802,93091568047714663261380649),(1803,1139514622123343916),(1804,139104127590604),(1805,16980418785),(1806,66498041242679868830941324),(1807,1139539913710534820),(1808,9297861642865298858037),(1809,16980459708),(1810,10957897456222456176662),(1811,1121523316177813670),(1812,1139541010738946112),(1813,8449581673792694198408),(1814,8449581673792694198425),(1815,864780199165861952),(1816,16980074669),(1817,11363649245956354187284),(1818,11400551756698472726550),(1819,1067447679351627908),(1820,9150616488240846372984),(1821,918828892655034500),(1822,11437553339481406758953),(1823,138555109056565),(1824,136905037226185),(1825,17047486656),(1826,1121523314097201315),(1827,9335174026812233949348),(1828,139102986395821),(1829,1630311),(1830,1582208708279871308746537518120969),(1831,10920936398135492943908),(1832,139650862661729),(1833,1040457421494329478),(1834,1139531665762648237),(1835,9335043398780720775196),(1836,90675745743992145096056868),(1837,89464975092337560468619289),(1838,102262634897459),(1839,107598678076772488548032553),(1840,144294678971646624732295564830579313655812),(1841,124826092412252981700288531),(1842,89464347903039054343880729),(1843,13134604257418583777347),(1844,774649375430483991),(1845,7261870196598804012851694345314342),(1846,842272647731642501),(1847,54405462240730509887217689),(1848,1139513522141954092),(1849,1139541010067857462),(1850,9335119983066949713964),(1851,1139541013221933096),(1852,136900539482136),(1853,614084757305488915228949381240),(1854,11363716799950764539923),(1855,136904567357609),(1856,31133566376635756515336233),(1857,990910678767444101),(1858,65288709594695617777664136),(1859,564561111473924030507882152068),(1860,1860078459486134325),(1861,846786653429897548216701984777),(1862,123151275597849),(1863,8412706208290255831181),(1864,564567156804106473091441598612),(1865,8117414157133615825029),(1866,1134975279509479447),(1867,287220829678269266492460834838),(1868,124825944703176458405077017),(1869,109962437927015),(1870,108203214782565496453390406),(1871,69521499670006186899742745),(1872,123158724812825),(1873,1116992224263053432),(1874,123157516656694),(1875,217895582757038166813796671496),(1876,1860056469052252182),(1877,69519949945285684618297369),(1878,1139540463667945689),(1879,136904567431337),(1880,564555667728567452137953665049),(1881,623959258898582184253152534553),(1882,136904567234724),(1883,1031433727417557124),(1884,569499569941668454443222695961),(1885,255035295314320597772304359449),(1886,16711983305),(1887,1040457421494476981),(1888,1117018614824018040),(1889,1117018614823583788)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472568,get4 s2472568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c3a762c0fb1349 0xc1c1848221043e 0x3b2600188029d8f 0x2752765c37b1229) (w 0x2321e5c2d70796 0xe0476540b7816e 0xb8412f8ac68703 0x3b365b386ba9d97)) (q (w 0x3422703ce0711ed 0x58c6c64ecf81f6 0x3b460be85509b1b 0x14d44d84ed395ba) (w 0x85c5f245359176 0x78c12341d383a6 0x1ffc32a4be58ba2 0x181415386469dab))) (q (q (w 0x3b5e3008dd0854f 0x3b6e6c28ed98d52 0x18046024edd8d76 0x24fc1e089269dbf) (w 0x15603880549dc3 0x3b8e28a84c70ae1 0x7b43f0c7e115a9 0x2a0431285909dcb)) (q (w 0x3ba631586a69dcf 0x326c5f74eeb8a66 0x1f9c2c24bef95da 0x3bb63c683fe9937) (w 0x145434985f3067d 0xf2e34b83ca9ddf 0x132a74cc68b1d31 0xb5c48c4ef1892a)))) (q (q (q (w 0x384470c4ef385aa 0x3bd61f58edc9c23 0x10fc2314ef7873e 0x3be631b8ba888c7) (w 0x15e02b81fb005d 0x165a51bc0fb146d 0x27e45964efb99be 0xde44504efd8d1e)) (q (w 0x2fc446f4eff86fe 0x28e435e4bf19dfe 0x7bc0ee4f0187d6 0x3b3e76789e683bb) (w 0x3c0e2a086371911 0x3c161df8d650d76 0x26e2783c7ad19d1 0x1b7448a89bf1b32))) (q (q (w 0x142c6548dad0bde 0x3c2e36e88f89e13 0x26c2786c6dd125d 0x1b7446d4f0f8dba) (w 0x3c2c1998f089e23 0x3c44784cf0f1e1a 0x10cc74c4f0b9c12 0x242c48289111d33)) (q (w 0x3c2e3738f0a9e27 0x7b478aca1d136d 0x3c5278bc9db1b22 0x1de44e88f170cee) (w 0x244c4d283c10452 0x276c5518363128a 0x26544968a2f155e 0x36424cac1350d3e))))) (q (q (q (q (w 0x2a2a78ac67703da 0x265678588f7132a 0x2f1a78bc9df0995 0x3ec59684f90866) (w 0x24144858d931222 0x4242858eef1b5a 0x242c15c89f2978f 0x23045e3890d0336)) (q (w 0x29416e83c107f2 0x142c6cc8de29b27 0x33a26f1c99f1342 0x36b44bc89b509f2) (w 0x3c544d5850b1dde 0x1de43be89d10f5a 0x4246f180fb0452 0xf04373806107f2))) (q (q (w 0x33a64f882288f5b 0x235478a876b11a2 0xf046d38d930f5a 0x29429e8aaf128a) (w 0x3a923d6cf0b132a 0x24aa6c9c5ef1952 0x249c2858d2f1b5a 0x2b443b889e90dce)) (q (w 0x364c494867703da 0x230c47e8aaf128a 0x26540528b890f5a 0x1b9c47847ad9e16) (w 0x364e2f78ca91713 0x32a451284151589 0x3345398b89144b 0x3ec11485450ef2)))) (q (q (q (w 0x364c479867711de 0x1a9c4a286090782 0x22fc46f853d155e 0x265405287ad11c2) (w 0x380454547ad9e16 0x15c4023897c932b 0x12546f380a90e1e 0x357c4e780a708fa)) (q (w 0x1af45c586450a9e 0xffc1df83c50d76 0x264c437886d026a 0x11fc20c870e808f) (w 0x1c3e2e785850caa 0x30bc6af83f11715 0x1c3c4be85091bce 0x65c37c87fb0c7e))) (q (q (w 0x97402381830312 0x9fc13e89bd04c2 0x1d0c3c882b91a26 0x275c39b876713d2) (w 0x251456887730ee2 0x1ac44ed8ef70c12 0x264c437886d026a 0x7b433b83790a7a)) (q (w 0x26544db8a8b008f 0x23dc70483191226 0x374231fc7ad11b2 0xc9c31f470f8a76) (w 0x1a9a3fdcf110f5a 0x25cc00449959cee 0x234c12d8a2501ce 0x34bc373827d11ae)))))) (q (q (q (q (q (w 0x1dc43b389e90572 0x8346ee867705d6 0x1a9c304899511aa 0x22fc460853d05ae) (w 0x251438f8327107a 0x18fc3fd8ef7014a 0x19a42d2463f8f5a 0x1f1c3bf872b0616)) (q (w 0x1a8a2d2c6890f96 0x1cc02a413b8276 0x22d202ac27f09f2 0x17bc45b88a11b32) (w 0x142c6548dad0666 0x1c7e44f88a31166 0x3c223d6c49f0c65 0x26923fdce090dce))) (q (q (w 0x24b44b9c94506d2 0xf2402a8110944b 0x2ebc39b8767078e 0x7b43b98771169a) (w 0x38044db8f150cee 0x244c16a80d7134a 0x18243558a250732 0x264c76289db0a5e)) (q (w 0xae40c7837f125a 0x18fc47b88b91516 0x150438240558ff6 0x28dc0888d650e5e) (w 0x25145e289f28ff7 0x18fc373871e944b 0x3ec3fd471f80aa 0x267c7578de28ff7)))) (q (q (q (w 0x3bb251bc90b0dce 0x13e42b98f051e26 0x2b464828911121e 0x13e43608d9912f1) (w 0x17bc56880d70ff6 0x63c3498dad0b6e 0x1fea568c68b0572 0x13bc285890d01ae)) (q (w 0x2b425c4c68b031e 0x2e22568c6930be6 0x28de51b8ad10dce 0x13e434985f311d1) (w 0x237c06b87fb09de 0x63c51b8b9111de 0x34bc0f68d8a946f 0x36b42f7892b1252))) (q (q (w 0x142c7524ad18d26 0x238447e80d715a2 0x1c7c1998bf1146e 0x1ae202ac63f00aa) (w 0x3b741f785511db6 0xcfc38fc399194e 0x236c46882b9144a 0x227445f818f0dba)) (q (w 0xfe408480551186 0x11242c240558c7e 0x13e459284e5088a 0x27a43b587c300c2) (w 0x2b72224c2e90ee2 0x1d9c13e825b1e02 0xae40f682e90ee2 0x18241da8a1d136e))))) (q (q (q (q (w 0xfe429789db0d56 0x244c45c88f706fe 0x244c06b8a8b144b 0x236470488b90632) (w 0x15251bc0550c7e 0x234a568ca37064e 0x18147694b918dce 0x278c1da86bb0d7a)) (q (w 0x14bc61a861f0d52 0xc741fc89951c26 0x1af42a08448932b 0x235c1df8ca91b86) (w 0x185468983ff11a6 0x27a43c882b90dce 0x19dc174877113ae 0x35c4ca88d51bba))) (q (q (w 0x1b7446d831d1182 0x22fc468818f06fe 0x15431f8ad1113a 0x19c69e4055946e) (w 0x32c44ed44498a62 0x289c353463f9dd6 0x382431f8a8a932b 0x34244f3463f80aa)) (q (w 0x148c0378148946f 0x1b7419989149517 0x18842c94ad18c7e 0x19d433b89b8978b) (w 0x32c6033880c97e3 0x34260fe85ef16a9 0x3ec1be8f05175d 0x20043ea87bd0ae6)))) (q (q (q (w 0x39c3f787f51016 0x1aea69ecbf1019a 0x5741468c0106ae 0x13840148d71052a) (w 0x16dc12982551a7a 0x14c43498eef1b5a 0x19c17283f90212 0xa321abcd090736)) (q (w 0x214017862d04de 0x1b9c787462d8736 0x15431f83571a13 0x142c787435795a2) (w 0xd5e31f83570dce 0x260c4b28ec71345 0xefc54a82290152 0xb54005800300c2))) (q (q (w 0x191c13483609a7b 0x18041474d9388ee 0x28e46c98dd104de 0x34f26c9c6bd0d76) (w 0x3c34597c9e7165e 0x373c02a80251b26 0x36b41fc80cd06ae 0x17bc5f8825504a6)) (q (w 0x3b4568863f0d26 0xd5c56882e50212 0x380607d8d489bc7 0x1a4c3fd85f31d41) (w 0x2ffc0308927133e 0x3a9636e880a9cef 0x190c0534eaf96c6 0x1fc043854f1ba2))))))) (q (q (q (q (q (q (w 0xc6c986bd0d76 0x29cc2b9882a810f 0x105445d88b7116a 0x1fc02b80d70ef2) (w 0x21c54a8b2f1a7a 0xfe46e78eaf0006 0x94c2db82511b5a 0x1a4c2f78bf104aa)) (q (w 0x35c73b40579e1a 0x15c373807f9166 0xd5c31f80551bc6 0x2e244cf405795a2) (w 0x21e28582e51166 0x249a415c63f0dce 0x142c415892f0dbe 0x2b4431f835700ae))) (q (q (w 0x3ec36e89a680af 0x2c7c2b543578a8a 0x19443d4454582ae 0x13e421985730ca6) (w 0x26e44bf89bf13e6 0x15140c186dd134e 0x33427084150052 0x2fc41fc8c6306ae)) (q (w 0x1b7445d46538a62 0xd5c32980d70dbf 0x16dc2f78bf11e1a 0x142c3498eef1b5a) (w 0x2514172863f0212 0x342456883f900ae 0xd5e2198e3480af 0x3c4431f832700ad)))) (q (q (q (w 0x194e66f8a2a80af 0x1ea633a80610795 0x20ae1ce83331895 0xf043738bc71219) (w 0xccc1fc88fd05ba 0x20ae4158945064e 0x28ae7758df113b5 0x1b9c493808700fd)) (q (w 0x15c4158de11456 0x3bd203fc0550c7e 0xc9c03f4087873a 0x28ac5c8407f8c7e) (w 0x15e02a805700fe 0x13a203fcecd15b9 0x1f0425f463f8822 0x28ae51c83609057))) (q (q (w 0x207a568c1e70499 0x131c6b6416d82da 0x2e2618e8a66965f 0x38ea5c8c6d512b9) (w 0x5640af8133004e 0x2f1e704895a804f 0xc440e7860304f1 0xf046304c4b87e2)) (q (w 0x23940f188c698c3 0x140c56a4d0992ae 0x293a6b6c5d31a7b 0x8745054d9381ce) (w 0x1fa44f8863b0b8a 0x2f9615b8be49bc7 0x255271ac6cb12bd 0x1b844ae86ab0a5e))))) (q (q (q (q (w 0x19a46d84e3b8daa 0x293a73bc2f10fc6 0x24040158a8d03ee 0x1b544ad4eaf85f2) (w 0x257426b86aa9d9b 0x3b6e4fb8b229da7 0x349276ec1f3149d 0x10ec7224eed9952)) (q (w 0x7c44728d2f12b2 0xbe4480802b149e 0x246c53c877113d2 0x110406681d1064e) (w 0x255c17c89010cee 0x2bce0bd8af29deb 0x476076811d0d25 0x28bc780ceed12b9))) (q (q (w 0x1a5c6374f05823a 0x98c517895d18c6 0x1d2c3a7875d012a 0x182c16082b1044e) (w 0x1bfc4f48be70492 0xbbc3b5877102ea 0x24cc02882fd05ae 0x3840338885067e)) (q (w 0x19dc066884f129e 0x9ec46385cf1202 0x13140534c6f837e 0x19042b5854f182e) (w 0x34942b88bb70c8a 0x184437e852316ca 0x2bcc7698bb790a2 0x46c194891b0c6a)))) (q (q (q (w 0x1a442cd8c6f01da 0x7240e58f050bee 0x3bd4463820d041e 0x3340e889570b9e) (w 0x110417c89010056 0x3b4e30f8c1698df 0x3bd663786a91b0a 0xf5276ec02b1db9)) (q (w 0x22145278be703ee 0x3c1601581d101c2 0xca4123821d1235 0x7440fb80ed07aa) (w 0x17844ac8a4f0056 0x231c2ee8f051dda 0xba43b886ff1dba 0x31bc77a895d1d5e))) (q (q (w 0x240401580cd03a2 0x38ec4ad4c6f85f2 0x2402637cc6f1d5f 0x28bc6314af395e6) (w 0xbe44808af300ce 0x345460a4af38396 0xd24517895d1e02 0x253417c81d101c2)) (q (w 0x30563b889e918de 0x2ea476ec64d15c9 0xb544ac8d871deb 0xca408e891b0bce) (w 0x305471d80ed12b6 0x1dac3b887e90dfe 0x8341078af305d2 0xac06681d1118e)))))) (q (q (q (q (q (w 0x31bc4a682f91202 0x27944ac411d92ae 0x1dc44f48d2f15e7 0x256c193891b14f2) (w 0x3340f888e51c76 0x47433b8c6f129a 0x74417c890112ae 0x293a08ec02b149e)) (q (w 0x3bb44ad4c158056 0x29446f6895d0daa 0x38ee08e8c6f129a 0x47471d85ed1d5d) (w 0x254a08ecc6f129a 0x38ee3478c6f89f6 0x36340578cfb0449 0x44c088830b053a))) (q (q (w 0x254c07d822909ea 0x8fc427894f1a5e 0x23940f98957037e 0x1dcc39b876b13e2) (w 0x744174877113d2 0xcf444280cd06c6 0x18408e8c1503e2 0x2404193891b05aa)) (q (w 0x32a44aa4cfb85f2 0x140c5c64cfb99f6 0x31bc2e6868e971b 0x221417489d1102a) (w 0x19dc1b18061019a 0x257a6c6c90112ae 0x28e41b086cb152a 0x21442b8856b098e)))) (q (q (q (w 0x201c1178e349d5f 0x256469b88511d5e 0x255c3538609159e 0xed4297850d01c2) (w 0x25546c680e1077a 0xd8c06681d11b16 0x72c0f881c9023a 0xbe44808c1503e6)) (q (w 0x2b8a117ccfb12b6 0x8ba571ce0d07d6 0x8be67d895b0dc2 0x256a60ac5010d1d) (w 0x94c1174cfb8dc2 0x94e3588b64845f 0x390c4ed8d3792ba 0x27a44fe4d8d8d62))) (q (q (w 0x2edc3b8861112b2 0x2b8c48d811b0c6a 0x3340708513076e 0xa1446383631202) (w 0x2f0c4ae85b70392 0x83c0e88d8d12be 0x15f410682890056 0xede08e82f9045e)) (q (w 0x344c4ac8691176d 0x54c3b8861113d2 0x25741db80ed05d2 0x3340e885b71786) (w 0xa24480867706c6 0x83c0e4811d041a 0x8bc17c802b0afa 0x8341448bc31e02))))) (q (q (q (q (w 0x47417c822f0afa 0x2bce579894c876f 0x1dc437f8f0501d9 0x2ede75e82e9129a) (w 0x7dc2c68bc30779 0x3842898a4f0d26 0x255c08e82f90056 0xedc4ab8bb7076e)) (q (w 0x240401580cd03a2 0x231c08e836305f2 0x176c71d43b7845e 0x274440a867100c2) (w 0x231c1db895b05d2 0xbe448081d1045e 0x221408e80cd06c6 0x255476989da976f))) (q (q (w 0x7dc1de86e11c26 0xac5db80e1149e 0x47417c83b712b6 0xa2436a8a68877b) (w 0xedc4ad83bd041a 0x47617c811d045e 0x50c34e80171cc1 0x64406b87070292)) (q (w 0x246c4ad8329110a 0x27a45d485870dc2 0x1dcc3b887e90e02 0x18dc17586130ed6) (w 0x181c33b85731b0e 0x252c0df81f712ae 0x25540e8884f129e 0x229c291836313b6)))) (q (q (q (w 0xb5c2fe86a70a7a 0x2404030839d1266 0x2ed44ac85c5075e 0x24ea117c6a9050a) (w 0x64439c8143024a 0x246c10b8329110a 0x15cc4278ba90b3e 0x246c06b8b348513)) (q (w 0x181c31b8ba90512 0x27a42c386e112b6 0x1dc43f487370e02 0x184c005876b0ee6) (w 0x15cc6c3820f05d6 0x8fc0e8857d0cee 0x148c1b189db12aa 0x24cc16b853d114e))) (q (q (w 0xebc4808061073a 0xa145da89590b8a 0x14e460b822f0d52 0x254a117c95f0d4e) (w 0x31ec4ab42859a96 0x2d9a117c851045e 0x278c57186bb04e6 0x87448d8a17076a)) (q (w 0x9d2139c8510426 0x2e2c0e58355054a 0x308c50d4275976a 0x2e0c50483bf0513) (w 0x2214194891b05aa 0x1fa44e882e901ae 0x91c3a8875313e2 0xbd4480820d04e6)))))))) (q (q (q (q (q (q (q (w 0x25642e286e112b6 0x8bc47283d504ea 0x14f429c88a7182e 0x1aa4353895506c6) (w 0x257c11f81d113b6 0x35c29e88a6845f 0x9d6171871884e7 0xd5647283d5181d)) (q (w 0x2c921dbcded0d4d 0x8ec70643bd80a2 0x10846e8423b95ba 0x374431285968e73) (w 0x9a46bd4a699c3e 0xa42571c39b16de 0x35ba148c26f058a 0xdb417543dd87ba))) (q (q (w 0x3a7259ac2d703da 0x2ddc3c546398c72 0x2d9e0ef82d5043a 0x283a5bbc5990acd) (w 0x2ec2507cadf15a6 0x2ede27784e1084e 0x2f0e1ac82a70d75 0x28d23e0c79b0f81)) (q (w 0x36ea607c2c10562 0x33bc5c54c23988e 0x2d2c6844cef8cf2 0x193c5d44b4b83a2) (w 0x2d043ef87e91af7 0x363630886731a2a 0x1a4a392c7250d45 0xef26ddc52f1ad6)))) (q (q (q (w 0x29d417843bd83be 0x28441744a758cee 0x38d675489329423 0x15cc2df8d2913f9) (w 0x2bc0cf4d2980c2 0x9cc72b89329c77 0xbac17482d701ae 0x395e2e58e649c87)) (q (w 0x248e16e8c531245 0x19fc2ea88090c69 0x1e8421b84e89cc3 0xc2c10a821d0dda) (w 0x36440989f10f86 0x1754730868f01a2 0x19c407d84fb0cfe 0x13462688a429ccb))) (q (q (w 0x36b44a68355118d 0x27a468989590bce 0x1a4c72187710dfe 0x3a7647281ed0cee) (w 0x32ea502c6771409 0x66408a4ea981ae 0x3a643b54199809a 0x3c0634b87069d5f)) (q (w 0x3c16073842d09c1 0x91a678c43319e1 0x188460b4f0983be 0x18246894f0b8c52) (w 0x1de44ae86a914e6 0x3a0418386c706c6 0x255c0f3867700c2 0x240448d82d5043a))))) (q (q (q (q (w 0x3c3e3048bb48d8f 0x384c769822f1329 0x17bc4638d070d62 0x14bc1db422f8d26) (w 0xb04125422f845e 0x168a4cac04f076f 0x1382683c63d0436 0x373c03385311b26)) (q (w 0x3040af4d93951a 0x33e404280230c5a 0x14c46ed84d9149e 0x318c6e78d9300ce) (w 0x13664288363151a 0x35c499839f114d 0xd8c17582e905ae 0x364e0288c108c5b))) (q (q (w 0x3b4e3b889e91a5d 0x1d3a788c677166a 0x1e76113841d0f3a 0x9fc2c2829b0912) (w 0x2f9462a8c451992 0x7b433b85d10c2a 0x15c4d44f138566 0x9fc24485849e33)) (q (w 0x29244af44898c3a 0x329a78dc6e30c3b 0x13ec3884f1d85ee 0x256c442895912ae) (w 0x1192388c953118e 0x2ec600846b0b4e 0x2a7426081bb0136 0x153c3008dd11502)))) (q (q (q (w 0x14bc28486bd0d76 0x173477241bb93b6 0x3c7e71488e49dcb 0x6ea6f8ceeb1be1) (w 0x27ac4fe41bb93c6 0x2e1447988f505d2 0x23dc02b8c31168e 0x3c4a775c87d11be)) (q (w 0x1aaa789c44113fa 0x276c6f8852f0376 0x73c3ea41bb9dde 0x9f4109825b1e26) (w 0x1bfc3b389e9048e 0xbf46ee82e90ee2 0x312c6998d9f0f92 0x379c6e886010d76))) (q (q (w 0x6ec557815301ce 0x16dc2f9820d0572 0x3bac3498c311dde 0xd8c2848df10dc6) (w 0x276c304852f0d56 0x11c51241bb819a 0x244c44b8a1d136e 0x1b8c77581bb0686)) (q (w 0x1aac1b18609019a 0x11e4ed8df10a5e 0x13ec7728e1b12ad 0xd8c4ed860912b6) (w 0x24044a9852f0d56 0x3a744ab41bb910a 0x239444281bb1862 0xd8c30480471202)))))) (q (q (q (q (q (w 0x276c6f8852f0d56 0x379c6ea40478a12 0xd0e20581bb8802 0x14bc4ed86ab008e) (w 0x1aac0db81ba808f 0x21aa0ddc52f13b6 0x211422c8d990cf2 0x2144420803f10ce)) (q (w 0x2b745c78a951092 0x15c42b584c71472 0x187c08d86010c06 0x169c54a86ba944b) (w 0x11942358041087e 0x2a7426081b50232 0xed45128dd11502 0x37c402380e10376))) (q (q (w 0x14bc28489db0d56 0x2a742608b76808f 0x34ba0ddc52f0a12 0x27145a389c11532) (w 0x26ec33b81ed0dc6 0x3744311861f11f6 0x276c35583630376 0x257c48b80cd0a5e)) (q (w 0x38ca2d3cf1d008e 0x7240414a2586f2 0x2f9446e4a99841a 0x2a640e78213045a) (w 0x13ec44d8e830f9e 0x19dc47d80610d1e 0x26a44dd85cd122e 0x34bc4e08b1d138a)))) (q (q (q (w 0x274437f89e9102a 0x19dc0f682f10ee2 0x180c30082d71376 0x37444a488fb0c3e) (w 0x6ec1b183930752 0x245c2d389db0d56 0x14240668f1d008e 0x1d6c5f240478a5e)) (q (w 0x8b42c288dd0fce 0x27140e785cd0426 0x245c0f68b1d1532 0x1c1a0ddc8fb1376) (w 0x34bc2dc87df0cb2 0xb5c0dd89c10ae6 0xe4c33b81ed1292 0x1aac48b836506c6))) (q (q (w 0x26ec20a83f90c3a 0xa6c2d545a791f6 0x43b082650c7a 0x2cd451282db002a) (w 0x1dd43b4827d140a 0x29343ef87e70fd2 0xde433b82b91a5e 0x6ec4e0400183da)) (q (w 0x21d448b83650002 0x23ec0df89bb12de 0x2d1c78d89c48003 0x22f40c78d4e802b) (w 0x2a9449888dd1136 0xc746538333066a 0x544e08f1b138a 0x18042d3895f0002))))) (q (q (q (q (w 0x1f3c30486230c06 0x10846e885fd084e 0x14bc2708415084a 0x64ed8509008e) (w 0x56030867d1215 0x255c1f184031759 0x19c4337890e8377 0x219c37181ba86cb)) (q (w 0x47c5db8ee48377 0xf400388451082 0x29742a283b48b4f 0x117404685a7152a) (w 0x10842138571098e 0x169e1b1850909c2 0x6b440383ed0769 0x214477284fb110a))) (q (q (w 0x100c4a98f1f1202 0x37c430486e30b4e 0x138421281bb06c6 0x1aec35585090a5e) (w 0x10846e889db0c02 0x6ee284852f09c2 0x312c201c6e3149d 0x1424270842705ea)) (q (w 0x2417a81ce8b4f 0xaa61fa809f0552 0x6ec52483990b4e 0x1aac3018df1084e) (w 0x180435d86b90a9e 0x13842108dd113b6 0xaa20ddc52f0a12 0x142429784e1084e)))) (q (q (q (w 0xbd462542a98732 0x29241cc82a91712 0x180c6f886ab084e 0x180435c854f0d76) (w 0x13842108dd113b6 0xaa60dd852f0a12 0x15c33c860d0fdd 0x214442288671562)) (q (w 0x30bc18880070082 0xfac1f88135128a 0x1fba2d3c3e113c6 0x200401f86791b32) (w 0x293c3ea8a610f5e 0x3bba2d5c00914b6 0x36644db461d867a 0x244c47b892d137a))) (q (q (w 0x83467288068cb3 0x3bbc30e845f023e 0x14bc27084250d26 0x127222fc0070a12) (w 0x3a240e748018426 0x19646c88a990ed6 0x23dc0f68677125a 0x117c4ad8913136e)) (q (w 0x138421384250b56 0xd0c1df85090a5e 0x6ec15485a7020e 0xd8c35c86bb0a9e) (w 0x18246f886030c02 0x374400089db0d56 0x138421284270842 0x6284852f008e))))))) (q (q (q (q (q (q (w 0x3a12023c0fb1d2d 0x11c44b81bb80be 0x280c59788b9134a 0x24b471f837114ba) (w 0x14244e1891310de 0x25141f283e3077e 0x3a0444942a987be 0x22d21a1c87b112a)) (q (w 0x1daa22fc9a1008e 0x3a044fa89a319d2 0x2344023889c8b4f 0x2bf222fc45f0b4e) (w 0x117c1a145ab8a62 0x117e3088d868687 0x24a449588c3125e 0xd0e7798bf10686))) (q (q (w 0x2bb42918b2b0ef1 0x19cc34b861105ba 0x23f448888c1175a 0xd0c4228915121e) (w 0x24541bb88a08687 0x19642a58e208cb3 0x101c2d583430cb3 0xce45a38c310676)) (q (w 0xf944a284010552 0xefc28483df07c6 0x1b7436389588553 0x1b1e36e88c68687) (w 0x26fa1a1c3bf0686 0x26e449788db1d02 0x24021a1c3bf0686 0xd0c48a88758dba)))) (q (q (q (w 0xaa45e38b470552 0xd0c30e8bc68687 0x3ada1a1c0010552 0x29642f88e2d15a6) (w 0xaa46188bc6944b 0xfbc40381ba949b 0x37320ddc3ed152a 0x6ea1b5c94506d6)) (q (w 0xe0455841bb8a12 0x3bbc08481bb10a2 0x6ee154836b178e 0x2144422837d10e5) (w 0x29340dd83428553 0xdf448941bb8002 0x2f0a1a1c9c312b6 0xd8c1b5834313ca))) (q (q (w 0x16ac0be856a86d7 0x19640d9853102b2 0x14244f28bc3128a 0x6cc22445ab86c6) (w 0xdc447b88b9128a 0x270c4898385070e 0x2da1b5c36b0b56 0x39ec206815f084e)) (q (w 0x14c41c88b331bce 0x181435d40b78366 0x1af42a78ca28893 0x11266f38d5f0892) (w 0x23dc1c782691af9 0x236471589b71a5e 0x27c44f4830b043a 0xbb4021876b0ee2))))) (q (q (q (q (w 0x35c4de843f169a 0x280c44b87b31d8a 0x22e42248183036e 0x6ec1b58509016e) (w 0x1840008e3f10de 0x2de489892d05aa 0x1ecc20a88cf1379 0x26dc351852309c2)) (q (w 0x1afa224c9c3049e 0x138470285630c86 0x27a44148449084a 0x35c4ea877113ae) (w 0x6cc50188971172 0x21bc1b58509036e 0x270c34b89131c7e 0x119405e840c8893))) (q (q (w 0x153c2b083bb014e 0x1aec35e8ec10c86 0x21bc2128b3309c2 0x14246af8b8b087e) (w 0x148c39240bd9bce 0xb540308509175a 0x26dc64685730d2e 0x2e2c4de80bd049e)) (q (w 0x25142248de71abe 0x21bc4968e3f016e 0x6ec1b589c31226 0x27ec27040b78002) (w 0xbaa05ec5090e72 0x363463b44499de6 0x245448788fd1182 0x20e4328824c8b57)))) (q (q (q (w 0x19666c786970d46 0x24bc46d8ba9137d 0x1bfc41486591372 0x1dac3b889d70fd2) (w 0x7442d58bf10892 0x328c0048945039e 0x11045af804300b2 0x279435d82a70c6e)) (q (w 0x29c291856109aa 0x280c11e854f175a 0x142405e8c8d0d7a 0x2794618833906d6) (w 0x184416a8d8680b3 0x212441e886b0b57 0x1966422886710e6 0x30c465489e500b2))) (q (q (w 0x6ec1b580b70672 0x135423240598002 0x153c5d68a910ac2 0x2f464686bd100e) (w 0x187421f86590a12 0xdac61889e51dde 0x40dd8059178e 0xb0414c8c6680b3)) (q (w 0x924125810101fe 0x27c437f830b1706 0xe1c4f3876b0ee2 0x2d5c2b885311172) (w 0x87421284650086 0x33428488d90bea 0x1844c9886d12d6 0x16dc4de892d05aa)))))) (q (q (q (q (q (w 0xe1c0a840b7887e 0x2f648989c30686 0x15c43f3877513ce 0x119420a84df0b02) (w 0x93c4db857304ae 0x33428480b70be2 0x244c71f892d1386 0x2de21f85b7137a)) (q (w 0xb245bf83cb1289 0x1dc44f48d2f11ee 0x5462b9806113ce 0x5441b182550819) (w 0x270c06685f1136e 0x2c4a0a8c9131c7e 0x2d9c5bc88f703a2 0x3b0a0ddc21d05aa))) (q (q (w 0x23642fa81bb056e 0x270c0668a5d02a2 0x244c71f892d10de 0x131c22d85b7137a) (w 0x190c6e84151816e 0x5442b28a030d7e 0x131c2608bc714ba 0x2de4d2886f016e)) (q (w 0x10c0a8c43f08d1 0x24b416a8ec5169a 0x14240a841bb9226 0x4640dd889682a3) (w 0x38fc0668183017a 0x137c23140bd9226 0x14240a880bd0ae2 0x21bc52e8568817b)))) (q (q (q (w 0x32342b08bac8233 0x270c08c81518d7a 0x14246af84c710de 0x16405b80bd0982) (w 0x190c35c41198002 0x280c2b441bb9abe 0x130408c85650376 0x270c02c80b7017a)) (q (w 0x280a05bc00110de 0x38146af8a9d0f66 0x2f643785091716 0x381412d8f0f0d45) (w 0x15c434b834f0a46 0xf7c26381b9128a 0x256c05e83bf14ba 0x275c0ba88290dba))) (q (q (w 0x33428489e70ed6 0xe1c49682d510de 0x14243d98c2e817b 0x2f445c85690a62) (w 0x244c4378e3f016e 0x2de02c80011386 0x229c33b86111b29 0x228441388a3116e)) (q (w 0x2f645a889d1176 0x28e435d82a706c1 0x79c7274119928a 0x1b744dc88db137e) (w 0x2fc44f387710dfe 0x245205ec0bd0702 0x2f605e81bb8dba 0x13644ab85ab118d))))) (q (q (q (q (w 0x2f44ae890112b2 0x2f4786891a817b 0x334284833f01c2 0x362a05ec9e51862) (w 0x24bc0f38acd070e 0x23f4451892b1186 0x2c20e43439252 0x122c375879701da)) (q (w 0x19941c386a30a4e 0x160c305898f116e 0x20a45668ce31cce 0x18d43b889d713d2) (w 0xdae066861103ce 0xc2c1c0c0fb1341 0x279c3b589f108c7 0x22d4449821d070e))) (q (q (w 0xdac16a8061136a 0x45f880cd0882 0x11a607d88d086d7 0xefc1e581190d79) (w 0x15cc1c38469175e 0x235446b889d10f6 0x16dc4f280cd06d6 0x18419d8ca90be6)) (q (w 0x4660008c3117e2 0x1dac4f88e950615 0x236c4df8635043a 0xb5408c88991372) (w 0xd0c05e833b00c2 0x30c44f28ca90be6 0x402c80cd016e 0x323450181508233)))) (q (q (q (w 0x2d7c52e84c11ba2 0x109c012801f059a 0x325446f80ed0a12 0x243c4608c771a2e) (w 0xd0c08c8845122a 0x279461880cd0882 0x42f980bd0676 0x9602c80b71952)) (q (w 0x3b244a283710b4d 0x219c4398849107a 0x29741ef8007108a 0x27ac5664119877e) (w 0x20f443582cd8c6a 0x211443388731092 0x15c46e8811902a2 0x14c40d98de71dc6))) (q (q (w 0x17cc05e833b004a 0x2dc6188ca913ca 0x42848059019a 0x1666348264804b) (w 0x182c32a8577015a 0x4945e740ad8b06 0x1a641a88ac70246 0xbc4532827e816f)) (q (w 0x39f205ec1df056e 0x1094599411981a2 0x29cc4128af482a3 0xdae0c88ea68687) (w 0x139c27280f51319 0x11a613986aa8797 0x2824177895d06c6 0x22140ef876b140e))))))))) (q (q (q (q (q (q (q (q (w 0x18b423444d98cee 0x22140ef82ef85de 0xf2a234c6690cee 0x19544a9855b0aae) (w 0x25341098bed0c6e 0x1d0c5f38be503c2 0x252c23487710dfe 0x22140ef8061109e)) (q (w 0x15dc30a85d1056e 0x13643e1857312b2 0x19a4370895b1aaa 0x1dd41778d5488d3) (w 0x300c3f381df110a 0x19dc30a85d108d2 0x136633b8e4285df 0x13641c18ef7114d))) (q (q (w 0x1b446aa895f1236 0x2bc449982ef05aa 0x11a460187e70eea 0x174433b888503be) (w 0x173c2c042ef8c2a 0x2252234c6730c22 0x270226cc68d00ae 0x208427544df804a)) (q (w 0x1b744df45578a82 0x1b4c02b89c08ab7 0xe6c571815a8b57 0x18760428e928beb) (w 0x6cc29880670fde 0x376447a88b71286 0xd8c1c2838706e2 0x1b6c4df4659937e)))) (q (q (q (w 0x1c9670c86a68dd7 0x26f4403c6e312b1 0x1b544de4821863a 0x208618b8820919f) (w 0x15dc10a825f038d 0x27ee3378b8c931b 0x1b544df89091359 0x280e29e88b69213)) (q (w 0x26f2484c6e11211 0x6140884a4d8676 0x6346b94a5b81ee 0x19bc2ea8c1494cb) (w 0xcbc48489bc9533 0x78615b81e09213 0x1a0a403c909100d 0x27cc4d14683875e))) (q (q (w 0xd9c410892b0336 0x136415988951286 0x1b4c4e089bd066a 0x23d44848959100e) (w 0x2a9475c419b8d06 0x1364159819b135a 0x1a0c47a8335112a 0x26f44a188211256)) (q (w 0x256440386d31382 0x1b744ac419b9212 0x13664df890906cf 0x1c7c26c419b8336) (w 0x256436989c10336 0x144753419b9212 0xb5c1a944d989fe 0x36406889ee8d07))))) (q (q (q (q (w 0x1846ba81130616 0x35b2403cc5f05aa 0x2252410c2d703da 0xdc417549098676) (w 0x1b844de4a9d85ae 0x2ac61ec8358954b 0x1aaa56ec33b12b1 0x1843fd4af58726)) (q (w 0x1fec191892a8ff7 0x3340cd89111346 0x225445b8191112a 0x26fc4e0833b1536) (w 0x1b9c36d86d112b2 0x268a589c6e1137a 0x256419d889509ea 0x2cae37089bd0dce))) (q (q (w 0x52c5714b139626 0x7760ee860a8297 0x2cbe47a83a91865 0xbc2599c5111c59) (w 0x2d1e20f801b003a 0x28d25a6c2691945 0x2b720eec6f503ba 0x2dde37089bd0dce)) (q (w 0x2a043538ed717d5 0x155427086d11382 0x77c5974b139626 0x2a6c45b836b061a) (w 0x36d4595819b1222 0x25ec5bb889500a2 0x1b844de8b130a1e 0x2cbe37389589627)))) (q (q (q (w 0xc9c4954b139626 0x66c48889c10ff6 0x35c0c886d1112a 0x16ac4ac8a9b116e) (w 0x24444d18b1311ae 0x2ddc44a8b2b0336 0x1bae37586e1137a 0x5a4396812513dd)) (q (w 0x3154025821918b2 0xb540308b4919ae 0x2cae1d48d509627 0x66c48880d71405) (w 0xadc58981429407 0x23d44f887010dfe 0x2cac3b587730ee2 0x26d445b8dd113ea))) (q (q (w 0x17b429e853911ae 0x25ec19c892b0b6e 0x13fc2ae83230d26 0x263c4b4886909de) (w 0x280c291819b1222 0x1b4437586db137e 0x1b9c4ac86e1137a 0x235c15b8b128abb)) (q (w 0x26d419c892b0b6e 0x143c58183230d26 0x24444c7896910d2 0x24aa434c9590336) (w 0x1af44d183e10ff6 0x25ec25c855f0a82 0x1f6c37f814310d2 0x1dcc3b889f10e02)))))) (q (q (q (q (q (w 0x148c0cd89110ed6 0x22dc0c8855d1406 0x374459588f50a7a 0x26f437589c10a72) (w 0x26fc37389590dc2 0x26d22aec6d10db6 0x77c0f688d71c8e 0x23d42ae82e903a2)) (q (w 0x244429c8dd11656 0x1b6c4df8a030336 0x256437089bd0dd6 0xf7c4a1455d8dce) (w 0x180447a86bb06da 0x1aa46c28dd11656 0x26fc4e0855d06c6 0x1b9c36d86d112b2))) (q (q (w 0x2e3a2aec19b1222 0x1574484455f87be 0x7b430a8ba48abb 0x2a92375c677140a) (w 0x26d22aecb2f0aba 0x403283d10b4e 0x24ac44a819b1222 0x235c57a89431b6a)) (q (w 0xc8c297843f0672 0x284221fc55d135a 0x22dc1d480d7196a 0x1b040288a9b0d56) (w 0x268c07d843f12f6 0x1a4c19c85b711ae 0x142c44a819b1222 0x14bc6da83231256)))) (q (q (q (w 0x23d221fc55d135a 0x24440ef830d0c4e 0x33fc17445a78336 0x1f6e44a819b1222) (w 0x1f6c0668dbb0bed 0x14bc353897b0b4e 0x8fc65480010a16 0x25642d586d31552)) (q (w 0x26b40cd8911087e 0x10fe34688950aba 0xbac2d3cc8709cd 0x150416a80fb0d82) (w 0x15c42b5892b08b6 0x19d403081b30646 0x268c270843f137e 0x22dc298850b0d26))) (q (q (w 0x3342ae89ad01ae 0xd9c44a819b1222 0x132a1b3c43f137e 0x273c2b885450102) (w 0x9b45ce86070556 0x3c1451887ef08ce 0x3ad447a858b0852 0xd9c0e881df061a)) (q (w 0x142c270886b0d26 0x26b406b88b70a62 0x66c48880cd0aba 0x10fc2ad430d912a) (w 0x1b045ae436792b2 0x25ec02888951346 0x279c3b98737112a 0xc341b383231256))))) (q (q (q (q (w 0x244421f89bf0cea 0x1b1426f430d8336 0xc34346855d135a 0xc8c0cd843f137e) (w 0x66c488865906ce 0xc3621f855d135a 0x1a342d5833912b1 0xc3618688d7112a)) (q (w 0xd9e2ae8a891359 0x2bd221fc6d5137d 0x26b436a89bf0a5e 0x119e18689bd0aba) (w 0x45098b750d1d 0x15744d680610d96 0x244418689bd0ce2 0x32644e888150336))) (q (q (w 0x14bc35583ab116e 0x26f444a855d135a 0x250c0cd8911061a 0xc344de843f08ce) (w 0xc3437189bc88cf 0x26b2186c46712b2 0x276c2fb855d1c22 0x1b4c19e8ca90002)) (q (w 0x15744d6830d137a 0x375a233c55b0dc6 0x28e41ad44df81c6 0x1f9450445458d7a) (w 0x156e30d86750dfa 0x16ae186846715b9 0x16362c5858d14d1 0x26b22d5c5ab119d)))) (q (q (q (w 0x26fa32cc55d1c36 0x1f8232cc6590b56 0x1b2c000897b09ee 0x14bc6da89c90c2a) (w 0x7b42ae89ad087e 0x268c0cd8911136a 0x119c4ac8a4d0cb2 0xd9c4df419b861a)) (q (w 0x25640cd88f50b56 0x356c489419b88ce 0x2cb4430430d8cea 0x16d4435436793e2) (w 0xf643698a4e887f 0x21dc0038003062a 0x2dac01e803f1c1a 0x212404f809d012e))) (q (q (w 0xc5636c8872807b 0x2e62233c6dd10e5 0x1b0c2aec7cf07c2 0x119c428832310de) (w 0x2124003800310e6 0x1c001855c8b57 0xc20188490d96 0xc8c437455d800e)) (q (w 0x293a32cc8490aba 0xc32c86c18dce 0x187c3da4659800e 0x364c4338e130fb7) (w 0x43538857057e 0xc9c527883d0da6 0xc742978323108a 0xca4764865910ca))))))) (q (q (q (q (q (q (w 0x1c001855d10de 0xf62d5803d1092 0x201a2aec5390f69 0xf4429885b00a2) (w 0x196602887808b57 0x1e060af80890f69 0x45224bc4970995 0xb241a247ef8282)) (q (w 0x38ec08947fb881a 0xc642d80310222 0x35f23c0c39b0f01 0x1b0c43948078722) (w 0x128c4038d3510ee 0x21441c8815f011a 0x9dc04b80030dc6 0x552403c09f000e))) (q (q (w 0x21cc1d586ad1c6e 0x27404b80030daa 0x1c0018403100e 0x21441d38afc82ab) (w 0x2740aa87810dc6 0x55c1cf813282ab 0x21cc143808d02be 0xc0aa84770daa)) (q (w 0x100a0aac09d012e 0xa1e00380030366 0x218459680e11069 0x19c459e876b13e2) (w 0xec452788450782 0xa1c0aa80cd0756 0x1c0018a4b05ba 0x3840aa4403807a)))) (q (q (q (w 0x3ec0184781850e 0xd9c4308bb1079a 0x1cdc3c08ec918a6 0x279c3b5877313e2) (w 0x1b6442883a3108a 0xb7420188730cda 0x19fc00380031496 0x3342aa8135007a)) (q (w 0xc61b1828702aa 0xe441cf8315149d 0x28bc00380030062 0x5560ef8ad48063) (w 0xc4143c6d510e5 0x2a6c42840318a62 0x203436b86e510e6 0xc600380030062))) (q (q (w 0x3b942778a451761 0x1ed4708849510ce 0xea442086a70c12 0xc00386ab06c6) (w 0x292442286e110ca 0xc562ae86e310a2 0xd9e370852f10c9 0x3b4c50244038d4e)) (q (w 0x219c3c0c3830abb 0x100c311861f1082 0x1b2c3e786790336 0x2144524884505aa) (w 0xfc18a83670dc6 0xc43ee803d0082 0xc61438003000e 0x21144fa8aa90551))))) (q (q (q (q (w 0x20d43f983350eea 0x21bc01e8d4b0b7a 0x1c0018a4f0062 0xaa66a58860850f) (w 0x108c2c843159d92 0x2b34197884486cf 0x2efc5b58db910e6 0x21bc04f809d012e)) (q (w 0x29cc3f9877f0062 0xf410e8d110fd6 0x21dc1b388670807 0x10401f85b10336) (w 0xd9e04f84770c92 0x108e018833b10dd 0x66c1b38857062a 0x10401f80070b62))) (q (q (w 0x27c23b8649007a 0x17b41548856862b 0x21bc01e840310ce 0x20d21b3c8770062) (w 0xc443783670676 0xfc3248315087e 0xc5623b809f0082 0x35c6bc81b30fb9)) (q (w 0x290c4338475019a 0x352c27c80fb10d6 0xf4003800310c2 0x21bc197884500a2) (w 0x2bdc25043678062 0x101420384010266 0x35c3ee86bd07be 0x154407d8475019a)))) (q (q (q (w 0x25c433820f10c2 0x14411f803d013a 0xc4437832f108a 0xc541b3880d09fe) (w 0x66a04ec0070006 0xf404e8a430552 0x36fa04ec03110de 0xf46a5886b0082)) (q (w 0xaa61ef86bc841f 0xc44378691041d 0x2faa04ec861013a 0x27941978647004a) (w 0x1ac423b82fd013e 0xf4018886f062a 0x20d204ec09d10ae 0x293a04ec09d0846))) (q (q (w 0x1c001809d08ce 0x27e29c86a6813b 0x1b9c406409d813a 0xc419c886e841f) (w 0xcf402b8ec8862b 0xd9e52786d30f9e 0x21bc0038003062a 0x27604e883d0062)) (q (w 0x1f3a203c3151079 0xc01886d300ae 0xcf4437443f800e 0x108c36044678062) (w 0x20d40038003101a 0x10401f8e268847 0x101a250c03110de 0xf4250819b1a96)))))) (q (q (q (q (q (w 0x203436d8872880f 0x1b02250c0070006 0x16aa2d8c0070006 0x1d6442289f10e6e) (w 0xadc5e0832f0ea2 0x13fc018886f00a2 0x101c433803d01f6 0x20f2203c8410b62)) (q (w 0x128431584070672 0xc443788610b62 0x1c001880d013a 0x143c23244078846) (w 0x10401d840710ae 0x125424d803110de 0x14542324407813a 0xc443780410076))) (q (q (w 0x101c04e84950936 0x3ec27c8bf88847 0x1384066811b1d92 0x27424d849f000e) (w 0x1a2c0c1842310ae 0x159c4308541007a 0x27424a849f0ae2 0xc4437850b080e)) (q (w 0x166c2fc409d880e 0x108e2cd89c8880f 0x66a250c5ad0335 0x16bc0cd45ab8b66) (w 0x16be2da819a8b5b 0x8f22d8c59b0c8d 0x178c0cd423d8b36 0x16d62f3819a8b67)))) (q (q (q (w 0x66a2dec5eb0335 0x17940cd45e38bd2 0x17862f0819a8bcb 0x66a2f3c59b0bed) (w 0x19040cd42318462 0x17ae322819a8bd3 0x66a2d4c5a90335 0x8b40cd4235846a)) (q (w 0x8de11b819a845b 0x66a119c2330335 0x20440cd45f79486 0x190656f819a8bf3) (w 0x66a322cad70335 0x2ed40cd4647977a 0x1b06613819a8c93 0x66a403cbf70335))) (q (q (w 0x27940cd48119856 0x20f6667819a906b 0x66a420cbf50335 0x340c0cd47b38f66) (w 0x212669d819a908b 0x66a428c59b1b1d 0x370c0cd485397da 0x216e676819a90af)) (q (w 0x66a041c0830335 0x166c6504861951e 0x19e633c819a90cb 0x66a433cb8b0335) (w 0xf9c0cd486996a6 0x21ae640819a87cf 0x66a0e6c59b0399 0x394c0cd48739c8a))))) (q (q (q (q (w 0x225669f819a90ef 0x66a45bcb1d0335 0x36b40cd48cf9a5a 0x23d62cd8eaa91af) (w 0x3002484c59b1d3d 0x3afc0cd49118b36 0x250e2cd8bc29257 0x66a388c59b0e21)) (q (w 0x166c11d44d189a2 0x256657d819a8477 0x66a4b4cdd30335 0x283c0cd497b99de) (w 0xa9e2cd82a68337 0x1ed22cdc03110dd 0xfc14387b58cf2 0x1b4c3e787f50082))) (q (q (w 0x1c0018a4f013a 0x2743ed89da850f 0x293c14387d51d4a 0x202a143c0070006) (w 0xa1c3de86dd0002 0x1c52786d30f92 0xcbc01242878006 0xf417e80310d62)) (q (w 0x2982012c59b050e 0x1fac53989fd065e 0x166c20186810c12 0x100e01e80070006) (w 0xa1c19d804100c9 0x100c41a47db8b36 0x943e787db0faa 0xa1c00180070f92)))) (q (q (q (w 0x14c43ee40258b36 0x11d406680d709c2 0x29843fa80fb09f2 0x2743ea842f065e) (w 0x943de8051007a 0xa1c19d88030f92 0x100e00380030b36 0x1fd23edc2b716cd)) (q (w 0x1ef420189691a96 0x200c3e4803d004a 0xc2cd82870676 0xd9c18a8025800e) (w 0x1c0018025047e 0x166c285859b0062 0xc631b85ae804b 0x1c0018025041d))) (q (q (w 0x200c6a587b4841f 0x10401f87cf0676 0x1f242cd809d007a 0xc1078a4f0fea) (w 0x9440686d1000e 0x2b6a01fc0070006 0x79c2328e4f082a 0x214426685730cee)) (q (w 0xec41a8b030faa 0x27401e80970082 0xfc3de850f0f92 0xcec19a8a61149e) (w 0xc003859b004a 0x79c2c4830a850f 0xcbc53082d50cee 0x119420a820f149e)))))))) (q (q (q (q (q (q (w 0x8742b985bf099a 0x19407d87d5106a 0x10401d82871006 0x1f24012809d012e) (w 0x143c01e87f50d16 0x1c001803f0f7a 0x10fc40140258b36 0x1c0018a4f08ce)) (q (w 0x92001c025047e 0x24001c003062a 0x261c389e6800f 0x10ac145402581ae) (w 0x77c2ef8d3c8077 0x208201ec36d05ae 0xe0c6e0403f86da 0x25e21a8c3e8083))) (q (q (w 0x2da04ec5e10b29 0x13dc57c40b786e6 0xa1e7688a70841f 0xfa2053c003014d) (w 0xc52e428b8006 0xd9e0018a94862b 0x3021f4c0031569 0xc41840c18006)) (q (w 0xb1600182c48807 0x31ea21fc0031609 0xc5b744678006 0x28e00180a2899b) (w 0x28fa2c4c0031a41 0xc43b459b8006 0x1ef60018dda8f6b 0x2b8a3e4c00319f1)))) (q (q (q (w 0xc50b47d58006 0xf7600183dc8fbb 0xa420cdc0030335 0xc2fa42918006) (w 0xe001814a8beb 0x16120a5c1af07b9 0x9ec31741af93d6 0x9ac033817a87bb)) (q (w 0xa640588dbc82f7 0x2e0c0b58ae51b56 0x87416a80610616 0x9ae07a81128163) (w 0x392429c85051651 0x3a044d5462f84f6 0x20d43178b031dc2 0x144c1bd8d251362))) (q (q (w 0xca4493833b12aa 0xcd4486833d11a6 0x35640e88a268feb 0x189c3bd86a70dfe) (w 0xb542f3821d15da 0x1d74131834c9007 0x61c3788717024a 0x182c53d82150326)) (q (w 0x27a43c8849d0ede 0x12402789f102ea 0x30443b5877113ae 0x26ac33b8db303ce) (w 0x261c15f88030bee 0xcf4469886312ce 0xb5428986930b6e 0x2904173827b124e))))) (q (q (q (q (w 0x2554030862f1dc2 0x1fd44bb83290676 0x35620c3cde11166 0xd3610e8aed1476) (w 0x29ec0b381390339 0xd443b7881f04fe 0x27c40ba87670f22 0x1dc44eb804f0cce)) (q (w 0x36cc60886150ed6 0x20d42fb89771356 0x261c1738ee1069a 0x249c16a806110c6) (w 0x4e61bc81df0566 0xffc10c816100b1 0x316c6648be10c16 0x27a43c8849d103e))) (q (q (w 0x275c4f886ff0ece 0x281430a876b0ee2 0xd342fb89ab0cee 0xacc16a8863130e) (w 0x9fa02cc37903be 0x27a43a18cc9015a 0x281430a87710ece 0xde40ef82b30cee)) (q (w 0x274450d8e14815b 0x35643a887530fd2 0x2b44d585e1043a 0xf241e386bb0c6e) (w 0x218c4c38059077e 0x77c16a86930b6e 0x4e41a58aaf1166 0x249c2db818711e2)))) (q (q (q (w 0xca44aa869311a6 0x42419d8513067a 0x34bc4d540599366 0x25dc28788351606) (w 0x1dc437f89e90de6 0x2b606b81df0082 0x2244346895500aa 0x23c455788b300b2)) (q (w 0x151209cc9b31c62 0x2abc09c83df0726 0x18045f541399366 0x1aa43558df302cf) (w 0x1045168976830f 0x234c75e81df056e 0x2a6c45980d70672 0x2f244bb419d9122))) (q (q (w 0x18dc5d4862f906a 0xce446947f58d76 0x224449387f51007 0x208615b8ad08feb) (w 0x1fa437f83230fe9 0x7b4502876b0ee2 0x100416b819d1356 0x1c920c3c36d030e)) (q (w 0x384c05688b30a7a 0xacc4bb8d931356 0x3af478889aa815b 0x255402a80ad106a) (w 0x224434688f1030e 0x26c402c813905ce 0x2ac03d40559366 0xffc1268c550436)))))) (q (q (w 0x2ffc6918d590292 0x1e4429183a912aa 0x1a9c35487010dfe 0x184c3b9877113ae) (w 0x361c0f382ed0c12 0x17cc4d588d30cee 0x20d43498b030b6e 0xb5c43189870a1e)) (w 0x16444880d704f6 0xb9c6f088b306de 0x7b8272 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139103322054782),(1,7121285480700766822549),(3,1327236),(4,93091900318792670742028308),(6,23576857594766550171230217),(8,10920940892388331929605),(10,12080586871),(18,93091900318792670742028313),(19,4462635249165772413813401645719700),(20,125357748953229),(24,108862792130662),(29,8707800064223880511621),(30,36572699533718812222627865),(31,36573732614440633812492313),(32,11363433064927097757716),(35,287228385538451353318900080665),(41,9740205143287027277828),(42,75263897187044101467144245),(43,1148483880039546905),(44,76473745578064440283889717),(48,974901),(50,9187509983536232071320),(51,102815948365981),(52,900812294115631236),(53,900812294652502148),(54,900812294652559497),(61,626472923775720093428275216437),(63,77076031605454366693408922),(65,130853226463334),(67,1148557005751247021),(69,108312365498509),(74,14942214005766452543494),(75,7261909810680061145029287881261091),(78,1121522214451314790),(79,16980476109),(81,106114751733918),(82,16980025501),(83,11678236816),(88,231996578817230496323125107838576020989261883807678468),(90,126940162754778232313184264),(91,28683385836118142332270315980964047803659843584004),(94,2353026927207922285613233324851212),(96,12819243169),(98,138555109671036),(101,15975105562108967944211),(110,163418362088262686699541282820),(111,9297888682611179692156),(129,10604445847),(130,12215058583),(131,12215107735),(140,11363716799950764580883),(142,105564190449728),(156,76473745578083131981561909),(157,7707625171273973735461717765480469),(165,4807512974381951388001302459089029),(168,1031448023216136340),(170,299612924825269208975067684905),(179,140203639267552),(182,11437409201753074081823),(184,126940679326662691903455254),(186,3383611),(188,10403119255),(189,103366643785891),(197,4353868498390145507336),(201,119686534126683053747314694),(202,837725059920863261),(204,84628386437731242943365137),(205,1044961021121601638),(206,5132066193082704920196393879380013),(207,1947304459941199242945950717706246),(213,138555109138552),(215,11400574283493642108964),(221,138550545227828),(224,10920940892388331905032),(226,10847144907794861588519),(227,124825206662251983023669283),(230,57430913249740347497693287),(233,15237474508084322050083),(238,266401423486225225108204649759219688554130244410408966),(240,10920940890739064381445),(258,125906229436460),(262,1026919682631073957),(263,113643491687329514750926921),(264,869298094726373530),(273,1338772745269375909803418336673796),(274,10847144907794660253730),(275,10847144912193109418018),(276,11437373172956055117849),(277,139654890193016),(278,92919941062758),(279,9335174023512826839104),(280,100616656707686),(281,96218475946086),(282,100616522457190),(283,100617059360870),(284,819750800968704162),(285,77075920906967278381351015),(286,819750800968704103),(295,1135043460841013357),(297,12885942397),(300,345766600224705865125995893882824367997060),(309,84628054391807927929430024),(312,1058452027922145455),(313,76472712416232191306178581),(314,15384850284146908626963),(320,9924807708507631837218),(322,58032239699579345414987801),(323,9408848406516902363323),(324,886442144159622435785209733161),(325,842273747243344016),(328,584378730055891841214181515404),(336,139654017663153),(337,100067035119783),(339,16040419431),(340,140202632290491),(346,89464347776934416151093256),(354,7121285482900595490973),(355,139654889734270),(358,37782732347130148368490516),(359,93091568025197764837482537),(360,477902286077347973616089956496),(361,58035339221018021035573392),(364,14647012061241271173124),(367,11437512780695071825939),(371,16711630906),(372,1387141674136010772),(375,475414917993410568711016128553),(386,1396149973036613654),(390,1135043457619828853),(391,2109625644049131916409294293352470),(394,140200686117008),(417,8458074324795401645828788655194148),(422,31132238211059700312907812),(426,732918538042295384257480433689),(427,11400551756698472751126),(431,1139539363350675629),(434,125356406153333),(435,140200551866512),(436,26296534919090384597655577),(437,240186966203243294590826127368),(448,1026875694313054231),(475,10920940888539839733768),(478,1785032802502925514603269586100244),(485,3813588059175486950821526881412918122066788356),(489,118479416146543790589607942),(490,105564659392553),(494,138554371768365),(499,842273747377504358),(500,140200551833744),(513,7121285481251126616208),(515,1117020814115668071),(521,250093812170447533423001124868),(526,1459208065542299652),(527,1459221259950268420),(529,125352446599271),(538,179226167279687),(539,179227241021511),(540,179227241136199),(541,1638599),(542,128106528039079),(543,106114751766686),(548,93094151118840774288384036),(556,130855911088294),(559,37782732347132897147633705),(561,767591737482535795898532020249),(563,15369347237),(564,13134644785966536532036),(569,14942340130748496445506),(570,2048741264040418498981349084528648),(572,1139547057784029212),(573,1117018613817319544),(579,138551351017593),(580,7221280614359363798183568682098724),(581,13134550210374026240036),(583,130567973429475023482552332),(585,139102248345788),(587,114912388055181),(590,1396149973036736550),(592,130857454583910),(594,139101979648157),(599,129757741424773),(600,252563344060155608334577418256),(601,819750800968704165),(602,8052879218775196961843489800429574),(605,31435650307131915578294289),(607,12396644407632368042000),(612,123159329734856),(613,114912656949392),(614,106114550341789),(615,16980476121),(616,136904567201894),(620,1967574488935790530401647559155737),(623,990910679035879557),(642,9335119977567713230892),(654,74961665948353913049776276),(655,103367511427536988922372166),(656,15237560095721850101786),(661,262472305979671133941301526556),(666,9298154421375527026716),(671,9298023787845046935576),(673,2048704128861886609078791503609881),(674,1148522371202113692),(675,3813600311999395485091287276343471735079829510),(676,8032096675049588280127517135863814),(677,837755300986986549),(678,12913288357932669026334),(680,15034212510),(681,17047478430),(683,465543332571803222146343073465450558046224),(684,13171506741769000239126),(685,2535558722513401578514652368019492),(686,3800484175735438065709),(687,1148548212879532219),(692,136352327770232),(706,13134568226422339960868),(708,12148031637),(710,139104127623397),(716,17047478433),(717,125906699329684),(722,103669447779559916049842198),(723,11400619313991485415446),(724,131407277252710),(725,127556637737062),(726,130857454321766),(727,130855172620390),(728,131407344418919),(729,128108474212454),(730,136904835670118),(734,128106594902118),(752,136904835899494),(753,136904835407974),(754,128108473950310),(755,1049464070926041191),(756,140203773485158),(757,140203772993638),(762,66498041364285305107202188),(763,136904567357542),(764,77078356111405726387478630),(767,15495746963707577983021),(773,13134604256868827963428),(774,32644797613773472336879657),(780,90672277539926908315402269),(782,8117414164280642871429),(790,6247608613620005626209659653488665),(791,6004209804524068031445862667550745),(794,11363649243207575085076),(796,13208400240362920927302),(799,12618104419557713666070),(800,125907571605606),(802,1062975417483550822),(803,1148547113166618726),(804,1148547663123529830),(809,125905692557461),(811,139104060022941),(812,732891939128613175295111102489),(815,777520038636113977860575043625),(819,37178453918299658996064292),(821,2474746160557239868493734651248662),(828,1148547110884655206),(832,13208440770560342286377),(833,94905178115550792137392154),(864,732932442902969873816969617444),(867,105564391579688),(868,123615100264523036400721926),(879,138548934615068),(884,14351864145614343290884),(885,107605761608481292243345453),(886,14499438098204019703812),(887,113945612425733335698423846),(888,14647012050793696116740),(889,10920801290145732263961),(890,14610172612439680614406),(891,15089733908562725355524),(892,15089787958356128956422),(893,15385134061507276718130),(894,765084727195193116863389728804),(895,3481897),(896,3514653),(897,3547417),(898,15237542081323072151574),(899,15237560108917600305202),(901,3252489),(902,3318025),(903,15705284765),(904,5030602140398166530661763015770157),(906,14351918195407746891782),(907,14462598659850004201478),(908,15384809751750262292499),(909,14794640053176776130566),(910,15827531609519291531283),(911,140204712616117),(912,15532383704339938705427),(913,15237235799160585879571),(914,139103590645964),(915,15938536383718563266610),(916,3481929),(917,3481959),(918,2555776748051376657561661292544006),(921,3449113),(923,3514649),(924,15705120965),(927,16980344941),(928,3547421),(929,3481969),(930,1139536612960870563),(932,3514697),(934,3252519),(938,3449129),(939,2531625),(941,3547433),(942,3219755),(945,3416365),(947,3481901),(948,3547437),(950,10604470301),(951,11437512782895236112425),(954,3547445),(955,2547993),(959,3547447),(960,3800484171886946000925),(961,3416379),(965,11363757328498919055396),(969,3547457),(970,105561103065152),(972,14499618272979467206722),(973,3252549),(974,2068993968221652408009572623859716),(977,3252551),(980,563003833450930196),(981,3449161),(982,1135037413930541228),(983,13355991172),(985,140200685985894),(986,125907571744870),(987,14610298737421724516418),(988,125907840114851),(989,138548666179608),(990,972881985667440797),(992,2761029),(993,3383639),(996,13221798050),(999,139648849444990),(1000,16980385901),(1001,14462814860124271362078),(1002,7121285480700766822554),(1004,240188780772654427937049911321),(1005,37782769249625495042367529),(1006,15369412773),(1008,299614134341569300789794873380),(1009,3449189),(1010,309517654655852345188011106340),(1012,3383655),(1014,3449191),(1015,693274532771876569179268227080),(1019,14462814868371346866222),(1020,311984466277949303550063656966),(1021,5030515483991691649145729809907864),(1024,1396207697866973237),(1025,1121519465470361640),(1027,1121526064956604518),(1028,11400632837986386247768),(1029,138549337817212),(1030,123156175028320),(1031,31132238197548901095252000),(1032,1062975419899781222),(1035,299612925305010656780795355165),(1039,1396149973036736534),(1040,89464348029142592957784072),(1042,3416445),(1043,8412471988114417819676),(1045,14610253696477514235920),(1047,3383679),(1050,16711753830),(1052,1026913082406707240),(1054,855784545454309478),(1056,1144042963783434342),(1058,1031417234541813862),(1060,1031433177661751398),(1061,119988322805682997972582406),(1062,9335119966570180608040),(1064,125355600715879),(1065,1121527162589200486),(1067,1121524407165583400),(1069,139103590490214),(1070,124826092412252982304612402),(1072,1044943977483362406),(1074,864791192000061504),(1075,140203504681062),(1076,9408902456309097799782),(1077,8560181062994285076582),(1081,1121505170209136742),(1082,105565196886068),(1094,32644797613767974376046633),(1098,1031433178601300070),(1111,128656551936028),(1115,136903694819430),(1127,1071984266005733478),(1131,136903694557286),(1142,128656552067116),(1146,55011880640527521374502937),(1156,67707225415760481077239833),(1160,131407545745511),(1169,3456776132010745013923110694575492904293367812),(1173,1031434828942581862),(1178,124828453883730841331204163),(1179,11363649242107258019859),(1181,22972247214591635689095172),(1182,9297969753445880012840),(1185,1148522371202113639),(1186,12483231802),(1192,1135035763789889564),(1196,1062975417483559014),(1209,614074478963672038512452149273),(1213,77077691861960046429880422),(1218,1139516821349032106),(1220,1134996177076527228),(1222,8376885248029760738274355913719843),(1224,1139516821349032090),(1226,10920940906132227276817),(1228,1139541004564217900),(1230,855787295844008087),(1253,123155503849561),(1254,13208337187768711438383),(1256,3416373),(1257,3088693),(1258,1387177408666705940),(1259,3449141),(1260,139104060186805),(1261,16980476129),(1262,2150158270771006118228631549427716),(1263,864796144299327633),(1264,206718655995932),(1265,77076068507949713904205980),(1267,11363716799950899027988),(1268,3481957),(1269,2924853),(1270,1116981778298609784),(1271,1582191373794258791636246970105860),(1272,3383607),(1273,215421214094099937019488895001),(1274,11363649245956488470569),(1275,2941285),(1276,3088695),(1277,13872496543862459277337),(1278,13134568225872584024105),(1279,2535603292888878115688804153466900),(1280,93091568209848098338783273),(1282,11363649245956354228269),(1283,11363757354887399489581),(1284,93091568025196665124528169),(1285,886458763938104537794700689430),(1286,99517413482653),(1289,109961364316249),(1290,15975402818378152689684),(1292,886400735498763035597200613417),(1293,108203177889075699699343401),(1294,1139547061073256568),(1295,139104060145821),(1296,1139536612423999645),(1297,2454463750953957205017653802631204),(1298,1031443075413909657),(1299,129757741818020),(1300,1121526064956645539),(1301,1004407183059009692),(1302,11400416626716331769881),(1303,16980082845),(1304,15705350341),(1305,127558718529700),(1306,2150158270771006118235229424582662),(1307,2352977409606424670882183180894228),(1308,14966554779),(1309,2548009),(1310,10957897434779428896790),(1315,990910678432129177),(1316,139102986444981),(1319,105563988983872),(1320,129757943210185),(1321,92919001186368),(1322,92919000727604),(1323,15938518356124035113030),(1324,125907571646628),(1325,84628054247696038992486420),(1327,15348236069760230293592),(1329,136349642924056),(1330,84628054184644544429211665),(1331,136350314561656),(1333,139104060186797),(1334,139103590424749),(1335,1135009364772757533),(1337,3416421),(1338,2109620692288900978903601092263956),(1339,140203706032311),(1340,11363716797201985601556),(1342,3088681),(1343,16712007881),(1344,16980222149),(1345,13134644787616005259300),(1346,846776247359135892),(1347,139102986444973),(1349,85841887288559785981747220),(1350,1135012670756855861),(1352,905319193217540233),(1353,16711753897),(1355,1139536614571597997),(1356,113643491687321268010688537),(1357,16980123805),(1358,11363757363134139375652),(1359,91270472294443),(1360,90170892574759),(1361,139102986346653),(1363,1031445275444060308),(1364,1139534405145436213),(1365,16644571261),(1366,139103321940125),(1367,16980074653),(1368,869298094726373546),(1369,93469495549991),(1371,1144053406190903422),(1372,16980484269),(1373,1396170314471628838),(1374,846779546565206189),(1375,1396185707433091094),(1376,9150611980239077974053),(1377,13171497719174300844068),(1378,881488572200419183259267137589),(1379,94905362591999278646181930),(1380,139650862653504),(1381,9372080991117005791285),(1382,13134644787066249322537),(1383,13134626775416653520932),(1384,89464348029142593159110664),(1385,127558718136453),(1386,36573843362459620236214308),(1388,138548935073820),(1392,89464311009554755215458312),(1394,89464311135655545251635236),(1395,217899512208696292325005139988),(1396,113643491624268672593748021),(1397,1143983578275848215),(1399,99135496273106796059893768),(1400,11363716799401008930857),(1401,1121501867177214016),(1402,139102986444987),(1403,71334187369106840803901597),(1404,113643491687329514750935113),(1407,1139540462862344365),(1408,84628054328766330044620820),(1409,136904567357641),(1411,15237474524030059487254),(1412,2924841),(1413,2109588490735310581555671108599816),(1414,11990680904179520684036),(1415,1582191373794443236556237485244420),(1416,1008916277895307353),(1418,257522660409556646080314417160),(1419,125907840041101),(1420,11474419814281224454232),(1421,71334187369105191335133341),(1423,14966800539),(1424,287233222680575848485231108116),(1425,13208440770560342548553),(1426,217895582757038166813528195080),(1427,16783288447400322568032357254172934152),(1428,139104060137645),(1429,139103993077933),(1430,11437373172956055093273),(1432,11363757329598632009764),(1433,1031434828875374745),(1434,11363716822491155832877),(1435,1143983582705623129),(1436,1143983582705557529),(1437,11437512780696078565398),(1439,2352977409606350870395089460559880),(1440,287234733911821991750637264932),(1441,70729171052472615723876506),(1442,100615380787239),(1443,6572263317709879471558744112275506),(1444,10920927384338698674184),(1445,564558693253372435023222276133),(1446,7121298999197169983646),(1447,9372081002112122069045),(1448,103367511472574634463518793),(1450,127558718169252),(1451,92369782481033),(1452,2352908083452993533514966081126408),(1453,2393581853172072248880866102132744),(1454,84628054391824420939399176),(1455,9187451440589568508040),(1456,11363757331797655191572),(1457,842268249215500451),(1458,17047224445),(1459,309516445692932055387276156969),(1460,140202632241335),(1462,3088727),(1464,1026913077574344741),(1465,2535588435190407518493646237638692),(1468,2353017021571877128771592339619860),(1469,36573732681995178113146921),(1470,869299194305052705),(1471,9408708775136103604384),(1472,1026922973514604573),(1473,11437445230550093045801),(1474,1026915276597567525),(1475,7969714099905477402633),(1480,138551350992960),(1481,8412471985915394564120),(1482,1058450378654703789),(1483,1058450378587480221),(1485,9298190436981158461564),(1486,1058441031329284259),(1487,105565331054656),(1488,11437733491712570310678),(1489,113643491687329513744179241),(1491,10957910980217357008984),(1492,13208364209366676987945),(1493,93091568002678666652000276),(1495,35061136435335603819823124),(1497,1135033012326801532),(1500,12215083159),(1501,415961757322706005379592093700),(1503,1396185707433091110),(1504,89464237222574612355031048),(1506,1058473471150235812),(1507,138555109671032),(1508,10920801279150615986201),(1509,1582191373794258791633498526580740),(1510,864726316518416407),(1512,17114316895),(1513,12101501001654193168409),(1514,9298280537558256238664),(1515,2109625633168246083508376011325476),(1516,267426182052018772385477271593),(1517,2150098839976533167854894152990724),(1518,2089306090804246212804507454439432),(1519,2695465),(1520,742796666782169733297973993489),(1521,89464347758918368374235141),(1522,1333121018059104294),(1523,10920801280799883427865),(1524,1144053409278304382),(1525,17114710240),(1527,31133566412665653045903401),(1528,138553766879285),(1529,51343216404662640004009029381694586886),(1533,12483272762),(1534,128656552149046),(1535,1008892082800304153),(1538,128656552132660),(1539,1139541013222031412),(1540,13909376508015984435222),(1541,37782658375505168960921608),(1542,2941237),(1543,2150158270771006118236879430336518),(1545,1261056275853246471),(1546,113643491687329514818117657),(1547,128656552230976),(1548,1121502421630500908),(1549,1121490869510651948),(1550,224496517633718386492145986908729745885438107503951876),(1551,777463219122592087540249108499),(1552,12618577314011329257494),(1553,93701159931524692765384726),(1554,17113669695),(1556,1139514622123278364),(1558,9372067513853228417064),(1562,128656552034344),(1563,15237560108917600051250),(1564,89464347885024655834292229),(1565,1139514621720625180),(1566,1139514621720789020),(1568,13208400238713586335751),(1569,89464347903035205851840537),(1570,107598678076773038303813667),(1571,17114710079),(1572,819754096349077556),(1574,1139541009933639732),(1575,12396644407632099581968),(1576,138554170245244),(1577,11437512782895235981337),(1578,89464348029139843910148101),(1579,93696104730988573316472873),(1580,421969742677092898114105378711087295365124),(1581,89464347821974261319671843),(1582,15237542078024470020118),(1583,84628386437721347741392904),(1584,11437445232199628939305),(1585,1135012671696379957),(1586,534975058430475924070153993122502391513094),(1589,386269332112014665571836854288),(1590,36573843362459620370456612),(1591,864757654881828889),(1592,107598678076774687773073476),(1593,107598678072269438676475945),(1594,119686534117683002794442758),(1595,9187527986383426224180),(1596,8265010643660253265948),(1598,12618577314011329257542),(1599,15238014972478085587014),(1601,138555109081185),(1602,13134644787066249257001),(1604,2231322579063310946032723608133657),(1605,7261870238004513334668136271986729),(1606,140203504681135),(1607,13245293721362440577094),(1608,11474406290286323621910),(1609,36573474423075646063558681),(1610,4280108551391263694889),(1611,1764762774112797123438590556241924),(1612,11363739317399145652249),(1613,15938473325626191806500),(1614,272378244514438206082985115689),(1615,84628054391824421409202196),(1617,869299194237894814),(1618,267426182052032287033119842345),(1620,16712007905),(1621,16980476101),(1622,139103993372892),(1623,84931392723451539549249609),(1624,8264983613270490382432),(1625,2048741269480400219812491260272662),(1627,1022615545308111231649531183145),(1628,1044961021121700003),(1629,84628386433217747979804692),(1630,10367601642565148393494),(1631,2393542227302386202213211216969736),(1632,38387195243426663872405526),(1633,1072082673599152034199323746312),(1634,16712007833),(1635,84628386370166254490329113),(1636,90673421260580225223573545),(1637,89464347812967062064930824),(1638,103366240927781),(1640,125907571744937),(1641,777463219196379063835288641562),(1642,99135717634043377827258376),(1643,10920927384338698674214),(1644,869296994005762100),(1645,7221300425027028199148617258672164),(1646,1067482317055287450),(1647,15906676909),(1648,855784545655701656),(1649,107598382910851808959569961),(1650,105015105847459),(1651,7221300425026880611667086758289444),(1653,1139529466135158937),(1656,257522661258232984156594552854),(1657,139104060088493),(1658,31435871731112846156939289),(1659,17047486585),(1661,136352327540800),(1662,126035128867282860168880164),(1664,93091568025196665124397081),(1666,1135012663307706397),(1667,108203214755541697383751721),(1668,8412580083309285474341),(1669,139654889996384),(1670,59156893081821415007425472583042367508),(1671,15237474523479364001817),(1672,1612358492500041766),(1673,13134604257418516668452),(1674,1603350193733672996),(1676,15237474524030059462678),(1677,138549740183592),(1678,1135006073687089211),(1679,9408681751338913300631),(1681,1008898681950707761),(1682,15033958525),(1683,140203705983159),(1684,33249445000048515221987369),(1685,2150185509078721673959301611405318),(1687,1603338098971156525),(1688,1139516820677828660),(1691,138551351042112),(1692,139103993372860),(1694,299612924271866886763781062681),(1696,1117018613012013176),(1697,136903761068118),(1698,114912388489360),(1699,139653681873022),(1700,31133049917325893372657684),(1701,3800421132487614603289),(1702,89464311009554755215458309),(1705,1058449279075852442),(1706,138551350796352),(1707,2474746160557424394467522000601129),(1709,138550545686645),(1710,628940037776913478527738871934),(1711,136355146989688),(1712,15975348768584749072392),(1713,1022615245954447485431978565673),(1714,17114579007),(1715,1042421682784182024677563334681),(1716,255046175757377596626382954532),(1717,9335101965919057543316),(1719,1067482317055295675),(1720,56826413392396192471875724),(1722,84628386437713650757320721),(1723,1031427680908894356),(1725,13208332683066686709801),(1726,1148524020469555370),(1727,13909173820740830789657),(1728,1265544484197007380),(1729,16980484325),(1730,16980222140),(1731,32644797613770723155132457),(1732,125357748199465),(1733,1607818055877165076),(1736,11363716799950899028004),(1737,250085953230197253612597747737),(1739,810740296265924657),(1740,3800484178484351377453),(1741,756693258285949060),(1742,126035017979635242799349786),(1744,792301272474878621167380504589),(1745,136352327729249),(1746,12618104422856315822087),(1747,16980418780),(1748,2454463750953809558983277610770457),(1749,89464348029142592689324040),(1751,1603346895064113193),(1752,107598678076771388835045412),(1753,11363649248705535975465),(1755,89464347794952113531158536),(1756,139104060186811),(1762,1121519458960539702),(1763,1139547060871864440),(1764,120960775135253),(1765,1144053409479237758),(1767,1135012669683114037),(1768,1917132),(1774,1026915284315185189),(1775,507612242114560930430376452229),(1776,16979959965),(1777,15237582618665305841686),(1778,107603769666379853054386229),(1780,89464237222583958740738073),(1781,1139539363417817152),(1782,1139541013222129728),(1783,1139541009127276584),(1785,16980459741),(1786,16980476138),(1787,11363487112520941248532),(1788,1062977070777999577),(1789,990910678767476869),(1790,129757741613093),(1791,990910678767403141),(1792,31133049917338538226163732),(1793,125357748330601),(1795,1117023015084687404),(1796,138555109081153),(1797,1139547060871594104),(1798,1148520721598955670),(1799,812120101274010199155186147398),(1801,16980418765),(1803,1139514622123343916),(1805,16980418785),(1806,66498041242679868830941324),(1807,1139539913710534820),(1809,16980459708),(1810,10957897456222456176662),(1812,1139541010738946112),(1813,8449581673792694198408),(1815,864780199165861952),(1817,11363649245956354187284),(1818,124828675262674120730927126),(1820,9150616488240846372984),(1822,11437553339481406758953),(1823,138555109056565),(1824,136905037226185),(1829,1630311),(1830,1582208708279871308746537518120969),(1831,10920936398135492943908),(1832,139650862661729),(1834,1139531665762648237),(1835,89464311009550906924777497),(1836,90675745743992145096056868),(1837,89464975092337560468619289),(1838,102262634897459),(1839,107598678076772488548032553),(1840,299616552082469500668319440916),(1841,124826092412252981700288531),(1842,164713448857928919711826546411868415795206),(1843,13134604257418583777347),(1844,774649375430483991),(1845,7261870196598804012851694345314342),(1846,842272647731642501),(1847,54405462240730509887217689),(1848,1139513522141954092),(1849,1139541010067857462),(1850,9335119983066949713964),(1851,69956870547573856363903789071744663572),(1852,136900539482136),(1855,136904567357609),(1857,990910678767444101),(1859,564561111473924030507882152068),(1861,846786653429897548216701984777),(1862,123151275597849),(1863,8412706208290255831181),(1864,564567156804106473091441598612),(1866,1134975279509479447),(1868,124825391300854247319855129),(1869,109962437927015),(1872,123158724812825),(1873,1116992224263053432),(1876,84628386433217749590450201),(1878,1139540463667945689),(1879,93393319990873888777494553),(1880,564555667728567452137953665049),(1881,623959258898582184253152534553),(1882,136904567234724),(1885,255035295314320597772304359449),(1886,16711983305),(1890,1116958681976741911),(1891,421969743184182849975524084990973204103172),(1893,94905362591999278646140963),(1894,136352327770176),(1895,2352977417766858429740411802296340),(1898,15495760477255641989168),(1899,16040960204),(1900,139104261603516),(1901,13171547282412923445321),(1902,732894054970293563059209576484),(1903,1076490616761122868),(1906,36573990994974398701019181),(1907,139103792046285),(1908,139102986543277),(1910,136904768487549),(1912,130306155282576),(1913,102266795630643),(1914,886454532660837893746031140900),(1916,13208945173718607781929),(1917,125907236135076),(1918,20106967047813607907317115926545317913),(1919,810733699196231725),(1920,124826203092717423957598258),(1921,4848048047966142291586137914269721),(1922,1031445275443699845),(1923,129661648049189520411271190),(1924,89464347812967062064930854),(1925,1067479018654507072),(1928,463926290916220973),(1930,11363649245956488470573),(1931,63173901247271939285139638),(1932,4649119985813453864985),(1935,1139541010738053164)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2472568 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25dc0288e8d164d 0x3a846578116815b 0x1440308977133e 0x10ec323418792ee) (w 0x1a9c6f981870bc2 0x2ffc05689ab0c4e 0x3784459836f01ae 0x2cac71140ad8a82)) (q (w 0x3a3408b41878752 0x348c1ff87910e66 0x8fc02886bd077e 0x255402b8bff015a) (w 0xdbc03d8977030e 0x1546f088b301ae 0x164448813905ce 0x1564d8868d1366))) (q (q (w 0x1dc437f82b70499 0x77c02080510b96 0x35c4aa833911a6 0x175c41040598da6) (w 0x7b417487710dfe 0x17dc2f08df880f7 0x14403d89ab0c3e 0x35c02c833911a6)) (q (w 0x22cc1c1833b1122 0x255459588f11536 0x325202cc9770da6 0x187c72040ad8cee) (w 0x26ac0568802822f 0x20d41918927022e 0x1b4c4aa8b2b11e2 0x191e19c89548273)))) (q (q (q (w 0x14403d47338da6 0x234c19d889101ae 0x1a9c30f89ab0e66 0xe0c09c897700b2) (w 0x2cac54d88f11166 0x2f0202cc6d312aa 0x1dc437f807b856e 0x14433b8139966a)) (q (w 0x20d419d89771122 0x2a1c4788af505ce 0x1b4c4aa80591be6 0x1ccc39f8d868e67) (w 0x2a1c478836d05ae 0x1646f98af505ce 0x255440186d312aa 0x672399c9ab0da6))) (q (q (w 0x2a1c47887330676 0x1b4c4aa80591be6 0xbc202ac9b100aa 0x1d5c727405986de) (w 0x77c1bc82cf033b 0x146e28d88b68e67 0x200239fc3790dd5 0xadc78447f5877e)) (q (w 0x200e6bd8ae49003 0x38ca410c6091b71 0xa941fa48318706 0x21de55788b290df) (w 0x274440a89cb0d1d 0x263e37189ae92d3 0xdbc17549a380aa 0x2cac4aa49ad85ae))))) (q (q (q (q (w 0x37cc1d4835e936b 0x268c4d88955136a 0x26d62888a2486bf 0x2da4dec33712a9) (w 0x219c67b49bf9d96 0x27262f48bea9383 0xd8c1c18a2f1165 0x16143f38775140a)) (q (w 0xb540f685cd0c2a 0x24fc1c18876939f 0x274443bcaf11412 0x87440086710ea6) (w 0x1544d789b10b92 0x279616a835f11e2 0x1b2c4d983df1381 0x27061c986ab1be6))) (q (q (w 0x384c406820d039d 0x59c6f98dd109be 0x23c4304827d04b6 0x1a9c4e48df282cf) (w 0x84c4d984ef02ce 0xadc40086cb0d1e 0x1bfc0ef82e50bb6 0x24fc1b687710ece)) (q (w 0x234c4e888151382 0x23c403089af0ce2 0x26f446989e512aa 0x26c402a89a306be) (w 0x19c449382d510ee 0x268c4de88d3135e 0xd7c47889b100aa 0x1aac6b78df282cf)))) (q (q (q (w 0x24fc1c983d91b72 0xc844aa44df95e2 0x137a0b3c9a302ce 0x19c403085db12d2) (w 0x255226fc9af12aa 0x23c426f88d3063e 0x3b9c2fc8dd089bf 0x16dc2e085cd1356)) (q (w 0x274440a89cb0d1e 0x22cc1c180d713ce 0x224433880611536 0x249c4d7895519ee) (w 0xadc6bf868e90ef 0x20442db89771622 0x224421486250b22 0x14740668e609023))) (q (q (w 0x267a28ec6711622 0x259c28e84411cca 0xb544d7889110c6 0x147420a89ce8a3b) (w 0x37cc6e888111356 0x249c4d7867100c2 0x204643b88d303be 0xe0c63684fb133d)) (q (w 0x105428e853d1166 0x26bc44885d5139e 0x147647888d303be 0x2c445f38a7d1745) (w 0x29424b4c89112ee 0x187c4b489bd8b66 0x204415b851d1356 0x21dc46981df13ca)))))) (q (q (q (q (q (w 0x26c40b384df124e 0x1544d7867100c2 0x1561af88f11346 0x1aac29c85050d51) (w 0x2fac4d94167875e 0x1aac6f986010d96 0x1b8c4aa83a50d52 0xd7e4d88055121a)) (q (w 0x24341af832f135d 0x9ec0b344df80aa 0x59e4d88055121a 0x2432282c23f00ad) (w 0xd7c4d78055066a 0x27cc18e89268a3b 0x2ffc4cf871f05ce 0x23c41bf85051a46))) (q (q (w 0x29445989b302ce 0x1b4c4d7851d1122 0x26c402a890d06be 0x1b7402ac4df12aa) (w 0x26ca0b3c32f12aa 0xd7e34686d30a0a 0x178426fc7dd1465 0x1fcc3ad8e4e8a3b)) (q (w 0xbc637e82f08e3f 0x10fc141812f0be9 0x1b544d74283858a 0xd7c19e88908beb) (w 0x21de36a80549023 0x17d402a833b1a49 0xd7c323496980aa 0x22440ef88d306bf)))) (q (q (q (w 0x2f9c75e89769347 0x1bfc1af88d3056e 0xb544d1878b0ee2 0x191a1afc89100aa) (w 0x26cc31788d300ae 0x1bfc4f48d130d8a 0x26ac0f68a070ee2 0x224443b89af06be)) (q (w 0x23c433a861712d2 0x16aa1afc2d500aa 0x392c599462f9742 0x23c61918d248c8f) (w 0x21dc4d7892700aa 0x23c44d7435f86be 0x3c0243bc05510ee 0x59c2fa48f185ba))) (q (q (w 0xd7e02a835f121a 0x11fc20e87c1097d 0x9bc3108292897f 0x1f06658835e8527) (w 0x250a408c811131d 0xce42fa496987d6 0x17d602a881112aa 0xb0e16582c3014d)) (q (w 0xa32165c7e505e1 0x3352178c38f058a 0xf7c4a1481189f2 0x68c5a684cc92ab) (w 0xd7c3e081a38c3a 0x263e0758e6c8f83 0x44c0b280d7033d 0xb0464b811509ce))))) (q (q (q (q (w 0x14420c8be70562 0x338c6228d4309de 0x1bfc4f484e112ee 0x148c41a87c30e6e) (w 0x361c3b587730ee2 0xdc416b8a9d0d46 0x1b744c3896710c6 0x184692833b1122)) (q (w 0x26bc0b3890d0cea 0x174402a86110daa 0x1af20b2c5f511a6 0xa1e49f83df050e) (w 0x1a7c6858d2502ca 0xa1a4d1c05503a2 0x342c4168775153a 0x243433a8d250d3e))) (q (q (w 0x15436a89af02ce 0x1a863508666850f 0x174435082871345 0x74430885f511a6) (w 0x1b544d78167121a 0x2a7449f49a380aa 0x72c3f38d7d0eea 0x268c20a87c919c6)) (q (w 0x19d434f8d0b1a4a 0x174430881d1121a 0x1b544d7816711a6 0x5920e5c5f500aa) (w 0x27a44148ce3082a 0x24fc5b0877113ae 0x72c63c838f01ae 0x9ec30885d10d42)))) (q (q (q (w 0x24342fa88d306be 0x26bc19d889102ce 0x74402a8d250daa 0x1784191886a8397) (w 0x81c0fb880c9347 0x72e1af81cb1356 0x17d446983231211 0x1b544d7833b1122)) (q (w 0x3af4406c0551a4a 0x242602a86d5135e 0x2424268c4d10139 0x72c02a86d5135e) (w 0x2a743fc8be68397 0x1dd43ad8cc30452 0x19d43ef87e713e2 0x1c3a484c2d500a2))) (q (q (w 0x24fc1ef87c110ce 0x338c20a828702ca 0x35c4598c791212 0x261c43180fb08ea) (w 0x1a84362835f04f6 0x26ac0f385d10c22 0x1440b3890d0396 0x267c2fa88d312ee)) (q (w 0xcec44888351d42 0x1a7c68586d5135e 0x1b746e280551a4a 0x59602a86d5135e) (w 0x24fc493838f12d1 0x1dd43ad8a9d1006 0x2b343ef87e70fd2 0x72c4d581e702ca))))))) (q (q (q (q (q (q (w 0x34942fa88d306be 0x243433a869f1a16 0x15436a89af02ce 0x2c3c750847482cb) (w 0x311410c82c10832 0x27a46d58be719c6 0x79c31a87710dfe 0x19d44c389670c22)) (q (w 0x21dc4938165019a 0x1442ee8167121a 0x22442fa88d312ee 0x349436a89af0676) (w 0x10ec4d141cb80aa 0x26ac2fb84dd013a 0x34942fa88350396 0x59402a86d5135e))) (q (q (w 0x26aa143c80d0397 0x72c1438ebd059a 0x5940668877124e 0x1b544d78167121a) (w 0x1562fa88d300aa 0x10ea0b2c00501d9 0x188c4344167906a 0x12a4256859c8397)) (q (w 0xb362728982850f 0x2be21afc4f716a1 0x44cb44dd8a06 0x1b54365897100aa) (w 0x19c403084dd182a 0xcdc44545f58b82 0xa1c3f488130bea 0x24e2350c0610b82)))) (q (q (q (w 0xadc57886551042 0x1b544cb8a6d11d6 0x12b425386a1119a 0x1ff43f987750ce2) (w 0x1842e082870fd2 0x1c3e371894e8d43 0x194457246a18d42 0x233449081e71a52)) (q (w 0x1b8c4a783370642 0x12b425485f51116 0x1fa440987f30eb6 0x1a844c585bb050e) (w 0xe0c50246a180c2 0x200e3ab88008f83 0x1b544758a6d132d 0x1fcc3ad8801101b))) (q (q (w 0xcdc466821d0b46 0x12a403083211242 0x1a842b9898b095a 0x1b544cb48218b82) (w 0x21a64c58a6d10c7 0x265c49c8aad1159 0x21de1c2836d0706 0x2d1c4b88a13089d)) (q (w 0x1b24456879f02a2 0x21dc4f380cd01ae 0x2164253886911d6 0x19a4338896308da) (w 0x1a842b9898b0af6 0x206c3a4881d0eea 0x12a4410888b0bea 0x7ac11141518b82))))) (q (q (q (q (w 0x21dc50482eb0232 0x19c44b1809310b2 0x1dd42d18151101a 0x17d4409881d0fd2) (w 0x12a403088211116 0x262c2bd8669095a 0x1c3c2e086a10ae6 0xd7c5b6820e82a3)) (q (w 0x54437080548447 0x12ac25482cc82a3 0x323c14342cd8f86 0x16dc4c585731306) (w 0x12ac2548ca91c36 0xd7e0a8899300c2 0x129c02885cb16b5 0x1522fac4ab0952))) (q (q (w 0x1a864cb835f0da2 0x222c02b8339129d 0x264c4cd88cd067a 0x1b9c4a7470f82a2) (w 0x1842fa888b0676 0xd7c02a81511326 0x194457289208beb 0x34a40f3875b0646)) (q (w 0x1b9c4c58a57129e 0x17d44b8850f1606 0x12ac25684a900c2 0xd7c02a81511326) (w 0x265c350870f1306 0x17d638f8ba886bf 0xd7c02a84f51305 0x262c3e88d288d43)))) (q (q (q (w 0x12a42f985ed119a 0x1a4c0a88993095a 0x264c4cb888b0d42 0x1a861af84ef02a2) (w 0x24e44d686571159 0x1fcc47587751652 0x79c14386090c2a 0x262c33b85731a52)) (q (w 0x233434985b70bda 0x12a403086a1067a 0x5444c98997095a 0x260a143c35f09de) (w 0x25c41af805509e2 0x386c4c54657850e 0xcec4a78aa913ea 0x8742d187f30eea))) (q (q (w 0x5444c983291242 0x16dc2548061095a 0x233232bc657132e 0x5444c98657067a) (w 0x13bc0a889930d26 0x13e44c1465786be 0x25c432b888b0d43 0x253a143c35f050e)) (q (w 0x195e143835f8dba 0x1dfc18580fb1305 0x233410e85a30fe6 0x12a434985b70672) (w 0x1c3e1918921095a 0x1c7e10e85a509d9 0xc8c49082d50e1d 0x5444c980610cae)))))) (q (q (q (q (q (w 0x142c4c946579116 0x15232bc65702a2 0x1694275470f8db6 0x12ac25684a901f6) (w 0xa1c32b870e8b4b 0x27d46068ba88caf 0x1f4637380548e1f 0x264c36e833b129d)) (q (w 0x54632b828702a2 0x253c36980571335 0x222c11f868d0672 0x1d0c32a4287867a) (w 0x276c17586090ee2 0xafc25684a71552 0x251232bc287119a 0x195c3e8480d955e))) (q (q (w 0x17dc4c5867703ce 0x146c4b885dd0a26 0xb5414388cd02a2 0xcec4a783291242) (w 0x195c36e89968caf 0x15232bc33b129e 0x54441a45158a2a 0x175c586841e9043)) (q (w 0x115406880d9042a 0x1ca4089830b08a2 0x1f2c3e387030efe 0x18427c80fb09d6) (w 0x216425584a9094e 0x248416a896308da 0x2334410897100a2 0x260c32b888b050e)))) (q (q (q (w 0x37a44c544518646 0x1a8422a48218bc2 0x25c2253c4a9094e 0x1f42350c8350bba) (w 0x2084228894f1952 0x1a8425387b10eb6 0x253c41a897100a2 0x233432b888b08a2)) (q (w 0x260a143c151050e 0x1146143899309ee 0x18434782cd1025 0x114414389930ce2) (w 0xb3614389930bbe 0x114614386e11325 0x129e14386e31325 0x13dc19b8da91115))) (q (q (w 0x22b41c989391306 0x265c54d852f0d56 0x233433880610daa 0x17642288055059a) (w 0x129c4a782871326 0x66e2de819a859b 0x1b8402a86cb0001 0xb344b882871326)) (q (w 0x114628480548003 0x1520d9c1b300a9 0x146402a44a78a16 0x142e29780548a13) (w 0x152286c50d00a9 0x6c402a45198a6e 0x6b60d680548363 0x152297c53100a9))))) (q (q (q (q (w 0x14cc02a44c18982 0x14b629680548a63 0x152299c54f00a9 0x158c02a45378ac2) (w 0x131e26380548a9f 0x1522b0c56500a9 0x145c02a44c5898a 0x6de0db80548a2f)) (q (w 0x1520d4c1a900a9 0x69402a41a7834e 0x6e60dc8054834b 0x1520dac1b500a9) (w 0x159c02a45638ae2 0x159e2b580548acb 0x1522b5c56d00a9 0x15542a840558ade))) (q (q (w 0x13262aa84c88aa3 0xc320dec5550379 0x1444741430d8d3e 0x15b61bc8f148aab) (w 0x2a722b7c6771669 0xfac03f45718cea 0x66627f819880ff 0x341a32bc5dd1329)) (q (w 0x1a1c10746a18b8a 0x1f463438b50841f 0xd0a410c6151dc9 0x76c4c643438ce6) (w 0x19662e5865883b7 0x339a111c6870445 0x77c2ad48598cee 0x21a63448d568ab7)))) (q (q (q (w 0x26fa43bc6891d8d 0x6dc2b1489186e6 0x142c35548ad8a2e 0x22ca469c3a51167) (w 0x241c1d289098dc2 0xcbc4c9490d8002 0x60008907121a 0x253c37188351325)) (q (w 0x234c4a740018002 0x241c36786cd124f 0x1b3e0008971059a 0x253a49fc6d1094d) (w 0x1b3c4c986d3065e 0x44b882cd120e 0x222c3ec8c6a8d9f 0x12a419a850b0a7a))) (q (q (w 0x24c048808f0956 0x241c238846f08da 0xccc4668523059a 0x25c416689070d56) (w 0x24244c947d98002 0x1b9c25347d98fb2 0x24841e0854292c7 0x129c2fb831d1316)) (q (w 0x264c28288cd0dce 0xebc47586cf1336 0x31ac0c783991272 0x244236846f0762) (w 0x253c238808f0126 0xb3448387d9074a 0x253c371800112e2 0xb3448387d9074a)))))))) (q (q (q (q (q (q (q (w 0x264a047c00112e2 0xe944a786e3066a 0x25c416689070fb2 0x6047888b0002) (w 0x222c07d871f00ad 0x24610e85a4811f 0xc7419a808f1241 0x1b8c4c986d31336)) (q (w 0x241c25584ad0952 0x249c000868702a2 0x260c0008151120e 0x2434372894e811f) (w 0xcd44834093811e 0x24c4c9800102a2 0x248404888cc859b 0x222c27a831d0666))) (q (q (w 0x1a1c0a88907059a 0x264c04780011306 0x30c2b240018126 0x1b544c9408f8ace) (w 0x2460008997050e 0x244483832f06bd 0x218a048c001132e 0x2444c940018002)) (q (w 0x14b42b140018002 0x24e39c846a8123 0x257a061ce4b00c9 0xf443bf87eb1916) (w 0x219443487270df6 0x54648d82dd0ae6 0x1682143c4c708c9 0x102166c6690602)))) (q (q (q (w 0xc0615b81df145a 0xd7e15b8a2d05d1 0x246a236c13501d9 0x158a237c3290676) (w 0x8745eb44718816 0x232a254c2dd07a2 0x458744ab8bb2 0x169600087f8895b)) (q (w 0x1eda367c0010de9 0x45e546f58002 0x1ede0008bf28e3f 0x25238ac0010e29) (w 0x438b40958002 0x1c6e000871a8e2f 0x1e6237cc0010df1 0x423947998002))) (q (q (w 0x1f660008c1c88e7 0x28d2295c0010a55 0x41e947f98002 0x218e0008c5887a7) (w 0x31d20cfc001033d 0x464b48698002 0x1cb6000872c9117 0x34aa466c00113dd)) (q (w 0x40c948eb8002 0x104e00084128327 0x3932006c0010019 0x443b49078002) (w 0x243600089dc90ef 0x248a05bc001016d 0x460749218002 0x12c600084b09247))))) (q (q (q (q (w 0x2c20eec00103b9 0x444840b18002 0x8bc3488eac8003 0x67e057819e9123) (w 0x1a4a448cded1121 0x142c3924927894e 0x145458147259c26 0x253e37387249273)) (q (w 0x187c6a349679122 0x142c35389698c4a 0x1a9c373850a92e3 0x260e2968bfc92ef) (w 0x1bd620e879b0de9 0x2f4a4c3c6d3118d 0xc024c5cbe717be 0xadc4c5430181ae))) (q (q (w 0x5ec003498d83be 0x13dc4d44993931e 0x19d41c38ece932b 0x6760ce8d90932f) (w 0xf143ec812d06a1 0x4c12e800d0156 0x9f413f8ce30912 0x1bfc3b389e915a2)) (q (w 0xb5c3b5877102ea 0x4e0f386671b66 0x36aa055c69713fd 0x4b616a8061147a) (w 0x6a60d481b9014d 0xfcc1e2c5330d79 0x266e21d84a08fb3 0x243609281291219)))) (q (q (q (w 0x2f620bec17d0aa1 0x14c4353499f8782 0x26be0d880a69357 0x1a9a4d8c1ed18d9) (w 0x6c17449b38a16 0x1b6c253401b803a 0x26fe29788bc803b 0xccc4af86e31389)) (q (w 0x211432049c18656 0x27266e588fa908b 0x1baa4e5cbe90d55 0x12c1db46eb8b9a) (w 0x273e0308b3a876f 0x1a3a4edc1e917c5 0x2cac4e549dd9672 0xce446e49cb92be))) (q (q (w 0x27be55b89c693cb 0x24c415b888d122d 0x20d44dd8323065e 0x27bc47d89e51d7a) (w 0x27be4e386a90c12 0x17b42da855d1375 0x26a465d893093e7 0x27cc34983230a2a)) (q (w 0x77c17487730e6e 0x245c47d82d701ae 0xe941d48949117a 0x27bc1b183930756) (w 0x351a4f2c9e5138e 0x68c3e7453b8a76 0xe3c6ae84cd07b6 0x29a0d1c53b00ce)))))) (q (q (q (q (q (w 0x9a424a83db818e 0xac6ef801f052a 0x2240ad812f0f9e 0x68c0018d4700ce) (w 0xe1c7853b0506 0xe3c148802b0295 0x1f3c137808505e2 0x1f520a5c0670006)) (q (w 0x358c3ef414f829e 0x214c3de8acd077e 0x12cc06384c90a1e 0x1b844e282710806) (w 0x8430082c50a5e 0x18844dd8623138e 0x2ac40fd88dd0522 0xbc41018917071e))) (q (q (w 0x11dc3e7826f010a 0x52c0a780670006 0x52e37e89f48007 0x9220a7cc5f1199) (w 0x3540868185119a 0x25a086c147028a 0x3dc36784ad0f46 0x36453c409781f6)) (q (w 0xc45e414583ca 0xdc41c38acb1292 0x2bc39640038d3e 0x1cdc52d8113146e) (w 0xa7406b89e70ee6 0x2c2432c40af8606 0x15920a3c1e3190a 0x129c28585630b32)))) (q (q (q (w 0x2642a9808e8347 0x68c35384950996 0x271c22084a70a16 0x274453988588347) (w 0x4440cf811284e3 0x13c15e8ad0833f 0xe641d289328507 0xa5654d889c8523)) (q (w 0x1c1215ec49f1ba1 0x3fc27342c581f6 0x100e42586ce85e3 0x64a1ccc3991165) (w 0x16c08f41938de2 0x109c003405b81c6 0x2bdc05f82d2884f 0x3744314803b1636))) (q (q (w 0x10b4042802f0526 0x177c56a403b8736 0x131c2b1429383be 0x127e26380a685a7) (w 0x29a259c27b0769 0x29620d3c1b5034e 0x2f4427344c983e6 0x14ee28586ae899b)) (q (w 0x13bc2288e030fc1 0x20e30080828aa7 0x3b602e806301d9 0x2fc08f8321020d) (w 0x16662708d450132 0x1abe37086d11389 0x1b2c382c6d5138d 0x2c82115c22b0e5b))))) (q (q (q (q (w 0x34444d047a386da 0x3b2c05b47d59352 0x214e0928718816f 0x19aa02cc2d700b1) (w 0xb5c3d1466b8d3a 0x216634686ae8f47 0x1a4f7cde5122d 0x19941a849f3839e)) (q (w 0x48c3fc49ff8cd2 0x1e643e94a038252 0x281e37189128fa7 0x7d610181f5000d) (w 0x22ea507c43b0b5d 0xc9446c4a119876 0x1e8e33b87a2942f 0x289636980571389))) (q (q (w 0x256a516c31f11b1 0x285c44b8a2d144a 0x289619588d8942f 0x1c405bc2dd016d) (w 0x14bc2b34a2d80e6 0x142a51ac1ad0a1a 0x145445b4a378aa2 0x35c194887c947b)) (q (w 0x23845c288f705d2 0x239251fc8f313ea 0x227c47183ab0c1a 0x1f9c3ba8a3f1852) (w 0x23cc304836313fa 0x20d437988e89483 0x33aa521c8e510fa 0x175c67184150a26)))) (q (q (q (w 0x27a4521851b11d2 0x23946d987710dfe 0x30a444f88e30756 0x2e1447988f70c12) (w 0x31f42b34a459482 0x2b443738445089a 0x1384477811b07aa 0x175c67184150a26)) (q (w 0x2394521851b11d2 0x2e1447980610c12 0x1edc477451b91ee 0x1ede3498c1b09de) (w 0x1dc44f4883f158a 0x1eda521c87d07f2 0x13e408947b7907e 0xb04477888b1497))) (q (q (w 0x10645f38249052e 0x16d462288e900a2 0x35c52187b70b6e 0xe4c471833b10fa) (w 0x1bfc4f4851b07f2 0x1dcc3b887c30e6e 0x29045228a3f0ed6 0x18241b188e7170a)) (q (w 0x23cc33b88f70d4a 0x1b4c28288fa852f 0xcf4472887d0a37 0x22fc3dbc8f70672) (w 0xcec4724a3f852e 0x290e19e88f69483 0x2902522ccc511ed 0x290643e88f70dba))))))) (q (q (q (q (q (q (w 0xa5a526c33b11ed 0x22fc4d988b30b1a 0x237c3738a451486 0x23e452688e5066a) (w 0x163643e88f71482 0x1ae4520c17f0aa1 0x291636e88e49487 0x23cc522896711f1)) (q (w 0xf541b44a4d91ee 0x30ec47188e111de 0xa5c46f8e17063a 0x146c45f88b31366) (w 0x15f447b88e50b1a 0x291447c451b949a 0x129c2fb451b8a36 0x23da526cd4b148b))) (q (q (w 0x26470e4a518d26 0x158c2708d450172 0x35c44f81b30a5e 0x3ec27c8475019a) (w 0x110446f88f311de 0x23ba52bc8bf00a2 0x22fc2c68a57149a 0xc8c470832f0672)) (q (w 0x1f7a52bc8f70a36 0x15cc56688fb196e 0x17b42da88f30d8a 0x29442db8a5711d2) (w 0x237c16a8339117e 0x146c19188e1065e 0x294647b84a711ee 0x23e44598a3f1365)))) (q (q (q (w 0xcbc46f857d14a2 0x23ba51fc8f70a36 0x39d252bc8e919ea 0x17b452b4a5b8c3e) (w 0x22fc10e8a3f11e6 0x163434985b70672 0x146c47b832311c2 0x23e251fc8f7094e)) (q (w 0x22ca52bca511366 0x17dc19788df052e 0x23e451f87b7117e 0x295c47b851b14a2) (w 0x1aa214bc8f7094e 0x1ede1d5851b94b6 0x100a51fc32311ed 0x2b841db8e570532))) (q (q (w 0x3cc4f886ff1706 0x32fc397873501ee 0x87402884ff198e 0x16dc2f685e111d2) (w 0xa5c47b88e7107e 0xb542c680d700c2 0x7941db84ac8807 0x32fc72b829903aa)) (q (w 0x172c10e8b8315c2 0x13fc02882d500c2 0x105443585948533 0x12e457784570862) (w 0x1bfc39482990bba 0x331c397873513e2 0x239c474805109fe 0x100c2c680d7052e))))) (q (q (q (q (w 0x227c75e88bf11c2 0xa6651f88f70f6e 0xa6446f83a50a35 0x23da14cc8f70672) (w 0x3aa447744038672 0x22fc31a87730e6e 0x23cc14b80d70806 0x227a14cc58d0532)) (q (w 0x23dc60c82991536 0x237c19788f68533 0x1b9c14b42998532 0xa5a14cc29911ca) (w 0xa5e14c88f90db6 0x273a14cc5e10b21 0x1c7c23a4403843a 0x344228dc8cd01a2))) (q (q (w 0x163610e8acd13ee 0x21044358601100d 0x34446645cb8942 0x262c53c82490582) (w 0x5143ad80510bba 0x1ede5e987b10eea 0x20fe75a82f50b35 0x2abc420c6d511f1)) (q (w 0x296c4d948f7852e 0x27de70988ec9317 0x40c0bc80a11685 0xa5c37188e4947f) (w 0x154c18f8ddc94a3 0x182424a836308e2 0x384c4d988b311e6 0x1b8436a852d11f2)))) (q (q (q (w 0x26ca2a9ca51052e 0xa5c53b86010dc2 0xa5c476884114a2 0x296c35345538aa6) (w 0x296e365829694af 0x29422a9c55311f6 0x154e2a988df062e 0x310a361c6c311f5)) (q (w 0x172450c4a518bbe 0x641244a198cfe 0xa74112400f801e 0x3ec5968d0f139e) (w 0x23ba112c9f105aa 0x88a14ec29709ee 0x9442fd42238a82 0x23b430085af0942))) (q (q (w 0x94614b868d1502 0x1432477c6e3052d 0x94252ec4e10dc2 0x297420a85810ae6) (w 0x1dd453989e7019a 0x1824347881d102a 0x239452486a711be 0x19bc355836311de)) (q (w 0x154c470867f0afa 0x1764220843b053a 0x295c4794251852e 0x16642b1425184a2) (w 0x295e31985968b33 0x22fa3a6c74d0d9d 0xc541684a5d8656 0xa5c54d884085a3)))))) (q (q (q (q (q (w 0x181630285ae94c3 0x108417d88f7004d 0x1144074852f09c2 0xc22013c8df0366) (w 0x17e44fb48f78792 0x177c2e388f3117e 0x23bc47282970ba6 0x1b8414b45f991f6)) (q (w 0x21f4128850b13ef 0x20743ba89e701ae 0x2a6c44f85f90d1e 0x19c447788e50cfe) (w 0x296c2a988e1052e 0xa5a128c8e9053a 0x9442fcc8f90daa 0xa5c370898a84a3))) (q (q (w 0x127a4c5c2971082 0x6a42b385630a66 0x13840768464893f 0x323431887390982) (w 0xf8c6c388bf1c96 0x26cc304849f0f66 0x2a6c37084510a16 0x9444c588f30bf2)) (q (w 0xb9416a8a5b11f6 0x23942a988e1052e 0x154435f40ed91de 0xb42128c0a107c6) (w 0x1afc2a8809902ee 0x5de12883a50656 0x180445985510d71 0xe944ec8d8511da)))) (q (q (q (w 0x5dc47788e507ca 0x22cc6c288ed0c02 0x23bc47283a513b2 0xa5c469884082ef) (w 0x3b446f88ef11ca 0x14bc2b140ed93ee 0xdc4013889e84a3 0xd8c47788e506ee)) (q (w 0x1b3445942d181da 0xd8c14b817711f6 0x157c471417781da 0x361444f836f11da) (w 0x1b3447d86a91536 0x23bc47282971166 0x5dc46f80ed06c6 0x1aec1f2855082ef))) (q (q (w 0x9c2a2455f8d72 0xf7c076836305ca 0x5dc47c82d111c6 0x227a013c8ef11ca) (w 0x9c46f838714c2 0x23e407688ef11ca 0x23e414b86c302ee 0x5dc47c86d702ee)) (q (w 0x1c7c5284027852e 0x4fc17d811503a2 0x1441b180cd01aa 0x5dc734811282ef) (w 0x20743ad870300a2 0x21f4336867f1746 0x237c47788e5065a 0x9c474829d070e))))) (q (q (q (q (w 0xa5c2a988e101da 0x39a4532417791ce 0x2e8c40e870302ee 0xa742a988e10cfe) (w 0xa5c336802711d2 0xe1c46f832d10fa 0x297447788e501da 0x23bc472838711be)) (q (w 0x242447c402781da 0xa5c0768363004e 0x23bc4728a61113e 0x3b60f68584804f) (w 0x15ba0bbca171259 0x173c0f68615035e 0x33ac117841512ae 0x273a0d7ccfb0a26))) (q (q (w 0x3ec2d582978426 0xc9c48d89530876 0x1dac46389f10bc6 0x11042ae856f05de) (w 0x255a14ec88505ae 0x240414e82d19122 0x24cc1b181af19f6 0xeac1d88901073e)) (q (w 0xa767458452835f 0x2d1c70f847d182d 0x246a23ec957082a 0xa742198895044a) (w 0x1d2c4a9843b08fa 0x46436486ed0f3e 0x1f0c3ba874905da 0x206c0e881d903d6)))) (q (q (q (w 0x1a3c56a8813103a 0xfc46389570bb2 0x256c2818671007a 0x252c42783630882) (w 0x1841cf893305ae 0xf61d583b11202 0x1dc446386ff06a9 0x255c2ae856f11ae)) (q (w 0xd8c01e84a7045e 0x24041cf893305ae 0x28bc0d783ab0762 0x1854076403d804e) (w 0x1764347403f8b9e 0x8bc4ad867109ee 0x27a440a803f12ae 0x466030877113a2))) (q (q (w 0x204c06e80c9160d 0x231c34780190c8a 0x17640df82ed05d6 0x187c33884f70526) (w 0x3c14518895b000e 0x4642b78957045e 0xb5c4a5884f026a 0x138420a895300c2)) (q (w 0x2214286853d01c2 0x24cc48081af007a 0xd8c1cf83b10756 0x195200cc027145e) (w 0xc201ec6370896 0xf436040c98876 0x34bc2fd8b4901da 0x78c22082b70c2a))))))))) (q (q (q (q (q (q (q (q (w 0x2054539881d0eb6 0x22ca01ec8190e86 0x2a8c48040dd8da2 0x20d208cc53d1536) (w 0xe7c49982d70aba 0x22444ab8a2f06c6 0x640138a9b129a 0x2a6c4ad41198232)) (q (w 0x173407641198232 0x6fe6f68956835f 0x3844428c6f1041 0xeac1d8890106c6) (w 0x1f9c3ba856e83b3 0x7642708415035e 0x24041cf89330a7a 0x182422883ab0762))) (q (q (w 0x26cc0df86e11366 0xeac4a686e10756 0x9c00c8119145e 0x1dd45398d0c8233) (w 0x8d430281ce837f 0x10b4003843b080e 0x164c2cb8a31084a 0x1f7448041d98fba)) (q (w 0x16440e885b718da 0x26cc27e8cab0b2e 0x2a9a0f5c94d06c6 0x31b427784f30a16) (w 0x16dc0e8811d1202 0x16442cb89530fba 0x8966f68363084a 0x7ae1128ded03d5)))) (q (q (q (w 0x26ba112c1a70ac5 0x40436741a5834a 0x2cc08a429d8de2 0x251a059c04d08aa) (w 0x26ea22ac38f0752 0x35c418447d93de 0x13f664c8b8089e7 0x1aa42a2c3a9004d)) (q (w 0x9a2a9c6090c2a 0x17e61b183a90aba 0x308a302cc770d25 0xedc4ed8637012e) (w 0x1fac3a98ba9139a 0x171410e86890ef2 0x1fac34089170ae6 0x1bea04bc9031086))) (q (q (w 0x245a336c69705ba 0x25141c789550d8a 0x21fc34680970cda 0x9c2b986890676) (w 0xc8c47e8673192a 0x25e19c88c10c0a 0x2cac360cd851809 0x2f944a280271c2e)) (q (w 0x1fcc3bf875b1c7a 0x1a0610e868d0d02 0x32543a8865d196d 0x34c401386c397ca) (w 0x25c48a8681122e 0xc8c47e821d0ae6 0xce446086050b8a 0x25c581890e812f))))) (q (q (q (q (w 0x141473c4097920a 0x25c43a46058d1a 0x1b2659480268d03 0x39c237dc6090c2a) (w 0x1e7e35d83bf17b2 0x385c5948d851dbd 0x1fcc3ad8be5004e 0x1bec3cf86371752)) (q (w 0x23f4460821d1b2e 0x2454581890f0c0a 0x240436989170d02 0x14da37dc905012e) (w 0xecc04584650dce 0x313435486a7051e 0x5fc053829f054a 0x18dc35d86b913be))) (q (q (w 0x10c439580271752 0x2fbc3bd81d103c6 0xf046308043069a 0x1bec47f8b1505ba) (w 0x1a0448a8b03121e 0x23042e28d9711fa 0x240436989170c0a 0x158a045c905012e)) (q (w 0x30142a8828f8a72 0x2d7a230c4610176 0x11846028a810986 0x1aec35c83e907e6) (w 0x22c4828693122e 0x118604b89010da6 0x2d7c261cb570ac5 0x1a9c27084950aa2)))) (q (q (q (w 0x1af439c8c050a72 0x11842d880a1055a 0x1b4c48289170c0a 0x25da230c0971202) (w 0x245c35d85b18c02 0x118404b89010da6 0x1b9c0d282d28c0b 0x1a9c355862313c6)) (q (w 0xfc41f483f3146e 0x22c48289170c0a 0x118404b89010da6 0x22c2d886b88117) (w 0x2404369891708c2 0x25c48081bb012e 0x1ae2045c905116e 0xcec48040978a6e))) (q (q (w 0xfa2230c6dd07d3 0x72c36043e98da6 0xfd20e5c0271c2e 0x192435c82a50a66) (w 0x3ba229bc6230bd2 0x72c29b8c050a62 0x72e48086e7004e 0x2aec183865d0b05)) (q (w 0x1d443a989f114e6 0x1a2c33c821317ca 0x1314485843b0c62 0xfb41b381a70ac6) (w 0x18540f1827b077e 0x3bc42b14537921e 0x14dc4ef83b5035a 0x1b9c28586a70d56)))))) (q (q (q (q (q (w 0x23042f381cb04f6 0x16dc19d8e791202 0x24541f489170d26 0x424045844108c2) (w 0x131414741cb91fa 0x69c29980a7180a 0x1aec2f586bd0dce 0x245c433833b1202)) (q (w 0x39e448085e70376 0x42422086930676 0x72e1f4808b0396 0xa3e2b1852d1809) (w 0x12b20e5c3290395 0x118618183b713b6 0x10341c7c38f004d 0x139a29bc2af056e))) (q (q (w 0x124c26545b189f2 0x248406687228927 0x105448684ad09c2 0x36bc2c28261002e) (w 0x12245f0827d04fe 0x76c3b18a730cbe 0x1d443a989f102ea 0x78c45083631782)) (q (w 0x4644598615056e 0x173c4818843004e 0x5e02882dd0a16 0x23020edc3a91165) (w 0x76c00b84cb8672 0x23f42858af511fe 0x24540e5832310fe 0x5e25383f90afa)))) (q (q (q (w 0x19e20e5c5090395 0x2b9a302c8670622 0x9c066818303c6 0x125431584e10ac6) (w 0x13e43028c051502 0xcfc2f3890b0876 0x129c28589b30d26 0x72c43f85051182)) (q (w 0x5c48086d3122e 0x15f448a84410d1a 0x2414287808a802f 0x192628789048397) (w 0x21fa32fce6f1181 0x10cc48546818676 0x243c36e80168df7 0x2404373808b1202))) (q (q (w 0x6ec60389b28f3f 0x258c480879f0dce 0x18dc2af41bb9202 0x133e30484ce8f3f) (w 0x23f46a585e10941 0x133c32a863714ee 0x242c2ee84b90376 0x2452267c4410876)) (q (w 0x133e267881b8db6 0x1ffc3d586fb17a5 0x268c04e46fb899e 0x115c21884150df6) (w 0x133c3ff87ab17a6 0x8fc25c84ef0376 0x9a218c0510bba 0x14435583a91782))))) (q (q (q (q (w 0x157c2f48c04899f 0x1b6c48a84cf0a72 0x243c0dd88050eb6 0x1e7c32a44cf8862) (w 0x12e436d89150aa6 0x10c448785dd0376 0x1eac66a890a8863 0x14421887ff099e)) (q (w 0x6ec26584b909de 0x1a1c07d8f068863 0x1d245e984ca899f 0x132e48584330376) (w 0xf7c18482dd11fd 0x193c2ce4539877e 0x10cc34384cb0fe2 0x173c21885731216))) (q (q (w 0x10ec34884a08997 0x1b022a9c4cb0882 0x17a436d89150752 0x230415b80270aa6) (w 0x10c40dd84cb0672 0x9c536881a8997 0x10c419c88c1056e 0x1924265890f0376)) (q (w 0x1f0c2664431894e 0x4546c2872f0802 0x22842f48191180a 0x245400b8a9b0abe) (w 0x14434580fb09f2 0x23046a585f7121e 0x22c19188fd0672 0x3a42265c4310376)))) (q (q (q (w 0x44c08a80cd0306 0x1ecc0d4828e8aa7 0x14e4266428f90ce 0x13e439789f10f86) (w 0x3012266c68b01f6 0xa3c29980a7098a 0xa3e3d988670d7a 0x1de416e86971b39)) (q (w 0xefc1ef853911fe 0x45409b813f051e 0x13e445084cd0226 0x352c028868b01f6) (w 0x14e43bb8552899b 0x1334297828f0802 0x352c2fb84cb0db6 0x3ec34588c100a2))) (q (q (w 0x13e419188fd0672 0x10c404584410376 0x2aea045c6811216 0x168c2d08637188e) (w 0xa3e34489f10fd2 0x92a045c08b0375 0x17842e541bb8ea2 0x10c630084a08497)) (q (w 0x132e04586d1122d 0xfa604583e9122d 0xc8c47e83390cbd 0x22c48b86d31202) (w 0xfa61f4887f0396 0x132c48786c5002d 0x29140e5808b122e 0x22ca00bc4cb07d2))))))) (q (q (q (q (q (q (w 0x13ec48541cb8726 0x2b1a1f4c0171226 0x17fa265c2dd07a2 0x146445744cd8af2) (w 0x14c429a453998a2 0xcd444245358a72 0x154e02b887a8a73 0x53a0fec1fd004d)) (q (w 0x1d445f2414f9aea 0x20d44dc821d1bc6 0x269c46d80fb1d7a 0xc8c497455f92fe) (w 0x22ca2afc55f0af3 0xebc55b86bb1486 0xc2c35d8aea8b97 0x32545ec865d077e))) (q (q (w 0x27c434482b70c2a 0x2ea431b821d1a22 0xdc42d245ff8fd2 0x15cc620888d1b0e) (w 0x87468886890ba2 0xcbc4a946498c22 0x179c493465f857e 0x1e9421a84410db6)) (q (w 0x2d040f481d70dee 0xbfc324808b0cbe 0x27c416f857d047e 0x1a242d084111882) (w 0x8743f485d10ae6 0x3ec07b86730c22 0xb542e5808a81ef 0x27c42ff80271916)))) (q (q (q (w 0x15f43ea85d10ae6 0x2ea431b821d1a22 0xe544c942ff8fd2 0xb7416a89450116) (w 0x3dc18344118d1a 0x19cc64a80270822 0x1fa43ea82ff134e 0x1a242be80fb13e2)) (q (w 0x1b6c62740f7843a 0x18f43df8e570caa 0x160425686e90562 0xd43398611188a) (w 0x276c1db857301e6 0x22ca17fc21d0ba2 0xebc19789530dce 0x9c1588cd71216))) (q (q (w 0xbfc4d3821d17ca 0x3dc3a887df0ffa 0x242a17fc0fb12ca 0x254c0858635065e) (w 0x12b40eb8e4f0492 0x1dac1db89db05fe 0x259410e80f70ea2 0x360207bc5d101f6)) (q (w 0x13b2085cea901ae 0x20d46c441d78fa6 0x10463de802685ff 0x9a15ec2bd154d) (w 0x130c55341f783ee 0x2874115443588d6 0x14c46af44ad937a 0x26ec36989568987))))) (q (q (q (q (w 0x17fe495833e8b97 0x68638d87470341 0x98a324c017140d 0x275c34182e90386) (w 0x50c39d873d02ea 0x1d8429281290d3a 0x70e1b780950ff2 0x197e4dc85ef11b5)) (q (w 0x1a063558d391be5 0x8c444a88450875 0x1a0e6c188928463 0x38f416782891135) (w 0x1d4c4f887e913a2 0x8742e288010ea2 0x112c06486548513 0x20045a480ed0426))) (q (q (w 0x1dc437f89e90e86 0x362444986150ade 0xa2451e85f71112 0x100419c887b056e) (w 0xe4c44183631102 0x9c1d2887f0646 0x32625388b30752 0x349c35e82a71455)) (q (w 0x18344a28aaf07d6 0x1b4c44d887f067e 0x2202144c87b110a 0xe6418e8883133e) (w 0xae4346887b0512 0x32444289b30c12 0xc9c6cc88808513 0x32444282891cf2)))) (q (q (q (w 0x18c4002897a8513 0xbdc270849b085e 0x59403f4687867e 0x15940a98a39076a) (w 0x2a0424a84e10ac6 0x1a1c18e86051ba2 0xa2451e88d70876 0x22cc13d889b1126)) (q (w 0x1b4c4d984a70a16 0x142c6d380c9110a 0x32631389b280ff 0x9c2858ab90d4d) (w 0x298c03fc07f02a7 0x1b2c44b4165910a 0x127c509428980fe 0x17e441087b309de))) (q (q (w 0x1a0c1d4802706c6 0x220c16b82891136 0x1fc44b88b30726 0x142c353850b02ca) (w 0xed626285628513 0x592144c28910fd 0x59614488b3074a 0x592144cde1004d)) (q (w 0x5e40e6449f8dc2 0x1c5c6db8b4882f3 0x9a0e6c70900a6 0x1b9c0b243af875e) (w 0x127c44b8323110a 0x1a1e36a88988d07 0x13ec4d0449f893e 0x118a360c68f0d23)))))) (q (q (q (q (q (w 0x118e334821d0cfe 0x118c4f888130d81 0x118e32d85c90cfe 0x13ec185865d0d1d) (w 0x1fcc3bf867f01f6 0x268432ec7e91026 0x8742e484631432 0x1b060ed895288c7)) (q (w 0x325432e8027134e 0x1724231866f1752 0x127c37086e3043a 0x286c34744638daa) (w 0x1d4437f87e91032 0x118a374c5c90cfe 0x2d5401344638e4a 0x1b5423189a68df7))) (q (q (w 0x282c50d8b1888c7 0x19fc07d84fb0cba 0x118a32ec21d0b92 0x118e24f865d0dc2) (w 0xd8c1d48a09004d 0x197677d8026893f 0x83a007c00f0161 0x18d2058c4330dde)) (q (w 0x1dd43bf875b001e 0x8745d481e70fe6 0x273c27185a2801f 0x41a377c9f10fd2) (w 0x2664535471b8a66 0x1d1e01389a712a6 0x3342cb86210579 0x109417589e703a2)))) (q (q (q (w 0x27443778a5e8eef 0x8742e4867f0ed6 0x145c00789b90eee 0x25fc6ad891505ba) (w 0xe8422a8871134e 0x4242e483630752 0x9c36a86e108c6 0x26e421284648eef)) (q (w 0xc5400784c700be 0x25fc4e389150a2e 0x22cc02fc10910e2 0x6dc3bb840d065a) (w 0x392c37084630b92 0xadc15786cb0daa 0xc567148cf2855f 0x240400780c912ad))) (q (q (w 0xabc427895d062a 0x1b8423181090b92 0xadc01386e30daa 0x19c405886c08193) (w 0x2402157c0270b92 0x9c15781db062a 0x2c41968d5a83b7 0x3240ed89a712ba)) (q (w 0x8742e4867f056e 0x1b8c36a86e108c6 0x10fc20283c48193 0x76c02f840c83b7) (w 0xcb46ad80b10eee 0x19fc725821d04f6 0x1b2c4e389a70b92 0x1b8c36a895d036e))))) (q (q (q (q (w 0x1ba202fc4630dc2 0x19fc40087510dde 0x2452058c21d0b92 0x9c05881db865a) (w 0x118c4d3895d00be 0x282a02fc6e30daa 0x27c43f485a309c6 0x172433f87510dd2)) (q (w 0x7ac45942af843a 0x1a341a083151a12 0x1b8c370823f05fa 0x324157824700be) (w 0x243a18ac21d0b92 0xabc10e80b117ca 0xea401380b1180e 0xc5419689b31166))) (q (q (w 0x2c602f86e108c6 0xea424f8803004d 0x200466b8746855f 0x2ea434089a0862b) (w 0xabc18a87510fd2 0xcb448582d50ce2 0x32402f80b112a6 0x8742e486d50dc6)) (q (w 0x3ec458405f88c6 0x8c03440b190f2 0x138408f845d017e 0x143429780e10ac6) (w 0x271c24f8ab68047 0x2fe1f4887e80d3 0xe34f8003169d 0x5b2064c28d004d)))) (q (q (q (w 0x9a4013416d82de 0xa360c884d884d3 0xf046b28a2b1289 0x84c151849d077e) (w 0x35c33a8bae862b 0x32c3e584e88753 0x32e1718125019e 0xf163b589f1139d)) (q (w 0x9a15ac04b0569 0xeb401343a18742 0xe6e1cd8026875b 0x9a1d3c3a7004d) (w 0x80c0134207840e 0x7c60f880268407 0x9a0fdc1fb004d 0xe740134395872a))) (q (q (w 0xfa63138026873b 0xee21ddc27b0775 0x9ec10643b984f6 0x10163158026841b) (w 0x9a231c629004d 0x9ec13c40898112 0x9de13d827684f3 0x82a046c27b0119)) (q (w 0xb24013420b84f6 0xece1d980268593 0x18c2042c085004d 0x1884013449f84f6) (w 0x1886311802689c7 0x9a311c27b0c65 0x9bc013426d84da 0x99e133802684df)))))))) (q (q (q (q (q (q (w 0x9a040c081004d 0x2af4013428b8516 0x18a657f80268c4f 0x9a315c27b1589) (w 0x2e540134631972e 0x1b065bf80268c67 0xf5221fc43f004d 0x119c01343d584f6)) (q (w 0x1ba63dc802688cf 0x9a377ca0d004d 0x19c013474799be 0x1dde13d8a8c80cf) (w 0x9a3a2c745004d 0x2a5c01344a5894a 0x1eae74380268f3f 0x9a3dccd53004d))) (q (q (w 0x21c01347bd978a 0x1efe5b18026810f 0x34223eacd71004d 0x2a1401347f184f6) (w 0x200e5ce80268ffb 0x9a1aac27b06a9 0x9ec3d6481b9e16 0x187630e80268f5b)) (q (w 0x9a3fdc7fb004d 0x2cac01348419442 0x194e32980269087 0x9a161c2c3004d) (w 0x263c013417b82f6 0xee01d8026908b 0x9a43acab7004d 0x395401344af895e)))) (q (q (q (w 0x21fe739802690fb 0x3472441c9cb004d 0x9ec23e489584f6 0x227e13d8a5688fb) (w 0x6222ac455004d 0x9ec08c401984f6 0x9ee13d8a3e8233 0x9a0fac1f5004d)) (q (w 0x1a40134187830e 0x13843e482fa804f 0xeb429780e90dde 0x5ec0034069894e) (w 0xcbc56446ef908a 0x142c78f86ac908b 0xcbc422895d075e 0x22de1d788b2908b))) (q (q (w 0x1b4c1978b65138e 0x352c4d44845908a 0x22fe46e89811262 0xa7e152829f0191) (w 0x1fa41828c251751 0xa9607d821d13e2 0x5ec4a2869702a1 0x3ac52786730d1a)) (q (w 0xc7468a81d105f6 0x231c25386930b6e 0x254a0a8c32f0666 0x21140a887df054a) (w 0x246c19988c70a72 0x254a0a8c32f063a 0x255c581894d149a 0x231c29c84a702a2))))) (q (q (q (q (w 0xcbc18e891b0666 0x2d2c490894482a3 0x33406a80cf021a 0x50409f8137027a) (w 0x1d6c08a8a650226 0x14e434687030e82 0x246c19988c71296 0x80c00342a5863a)) (q (w 0x1692182c7fd05f6 0x15240b786f110a6 0xac4160830909ce 0x93420c84170cd2) (w 0x1a2c5418db10c16 0x5be3088673188a 0x195409284bd1241 0x16bc12d863706a6))) (q (q (w 0xc2c1098241039e 0x251416e869706ee 0x1bfc0b781e902f6 0x44c52787310e6a) (w 0xc1406682f901d6 0x1f0c15287e7100a 0x16dc34689f102ea 0x213c4a586b10d26)) (q (w 0x231c0288069114e 0x17dc4ab86110666 0x246c07d868b094e 0x253429c84f9063a) (w 0x54441a843b065e 0x3334086416f908a 0x4dc09e80cd019e 0x29940898141027e)))) (q (q (q (w 0x1cbc39d8751022a 0x16dc07d84f902de 0xc7448d894b0d26 0x1442538069114e) (w 0x231c0a88835129a 0x254c19785390666 0x1b74086c32f12ba 0x269c6a5897e826f)) (q (w 0x1bbc7598944827b 0x24bc34683330aa6 0x211403488bb063a 0x43419a81371132) (w 0x314c3e940699166 0x254c5cf8c7109ce 0x149c29484e1082a 0x29cc41286a30a46))) (q (q (w 0x1cbc39889f10f86 0x246c4a584a70226 0x43630886730d2e 0x208c41689f10549) (w 0x4543818726826f 0x149c29481410826 0x35406781370d46 0x254c5cf84f9021a)) (q (w 0x255c02886730c22 0x16dc41a85f7129a 0x213c35884a70d26 0xb7434b8333118e) (w 0x14e418e891b179a 0x19cc2b9866c821b 0x2c0c142894c822b 0xc2c3bc811512ae)))))) (q (q (q (q (q (w 0x2f340868865043a 0x229c48d88c705ba 0xccc18e853912ba 0x1b74508410d894e) (w 0x3acc44c4137875a 0x154c09b86dd125e 0xc7419982f7021a 0xebc1d68945066a)) (q (w 0xcbc0348363072a 0x1b9c034c68d108a 0x1c2c48dfe821b 0x21e209fc50f026f) (w 0x22620a0c8ab11ea 0x374209ec92f027a 0x3a418241518c42 0x3ac10182fa82df))) (q (q (w 0x1a41978d548407 0xc12120c6ab021a 0x255a120c24109ae 0xe846aa42a58ca6) (w 0x1a40868241075e 0x43633f8efc80d3 0x181a120c1190511 0x35c4cb426d84da)) (q (w 0xc2619d887a8513 0x1a4c284807f1131 0xe5608d856280ff 0x12f629781a50ac5) (w 0xb9a007c5bf001d 0xc74045860d16d2 0x19b634188808b7f 0x1ac610f82171185)))) (q (q (q (w 0x5a377c335002d 0x40447b473b80d2 0x6441c184d88e83 0x4f446d44d983be) (w 0x3ec02884748ffb 0x26fc270480581ae 0x1972422c0cd01ae 0x33c135465d83ee)) (q (w 0x186c1c4834284d7 0x173c465438983c6 0x21962c18db110a7 0x229c28286d31179) (w 0x1a3419e833910f2 0x92e21d824a8a0b 0x13e423a48df8a0a 0x138438f88b1019a))) (q (q (w 0x14445484150832 0x188420288ae9163 0xb9c09c862911c3 0x141444e850b15ea) (w 0x4e645a86771156 0x237c36288bb0da2 0x227441a88ab00a2 0xcbc00b88790a0a)) (q (w 0x22f436988a70646 0xb542fc88b291bf 0x238c75e88b491c7 0x238e36988a70da2) (w 0x22ec2c680c31169 0x237c197801711c6 0x1b4c45383231146 0x504282889d117a))))) (q (q (q (w 0x1b4c453832311be 0x30e282889d117a 0xe3c45d853716cd 0xf7c4a183930816) (w 0x14de282889d0b8a 0x22740a0cebd0281 0x184445d458d8a0a 0x141444e85f91b0e)) (q (w 0x50445a48df86c6 0xb5444e88df0283 0x228c28282e5067e 0x163422f88b491bf) (w 0xb54282889d0a96 0x2b445a445f9146 0x36144578d391086 0x14dc46f845f1176))) (q (q (w 0x141444e82e5067e 0x1b0a22fc8a30186 0x50410e85c50ae6 0x1a44518505113a) (w 0x22e061845f0116 0x17840b3886b09a1 0x1b020a0c08b0a0a 0x1ecc29981a9087e)) (w 0x27d43c5854b0552 0x2a985aa 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,427415755685924351888863206407067406483460),(1,1143983582973763637),(3,1327236),(4,93091900318792670742028308),(6,2804112281281264459785),(7,2231320102577810059113947012988934),(8,10920940892388331929605),(9,1204381814968135006812474627566420835306905628),(10,12080586871),(11,16711581748),(12,1139497022286987309),(13,1387146622408237061),(14,16711884925),(17,6198826671028720287840),(18,93091900318792670742028313),(19,51180430047641529533873878329842827305),(20,125357748953229),(24,108862792130662),(29,4645147224734799024778822619799596),(30,62644899903497302760791937443051184169),(31,13134536684180303421485),(32,11363433064927097757716),(35,287228385538451353318900080665),(41,9740205143287027277828),(42,999917878492004448),(43,1148483880039546905),(44,93091568020693064557502484),(45,7969898751338826875013),(47,544996034964021289),(48,974901),(50,9187509983536232071320),(51,102815277228076),(52,16711589932),(53,900812294652502148),(54,900812294652559497),(61,10920927395333613625352),(63,1121523858886361112),(64,86321394720812),(65,1067482315645829222),(66,86321126219820),(67,1148557005751246892),(68,112710479093804),(69,9187298289611646492700),(70,918813498284212269),(71,999920078052008032),(72,972891882479943776),(73,8634121180370836201608),(74,1823983139865886726),(75,1148548761695952992),(78,1121522214451314790),(79,16980476109),(81,106114751733918),(82,16980025501),(83,11678236816),(85,309520072655024977047137460244),(86,3800484172986658955305),(87,11510618956992403515073220961614881971340952412166),(88,702645108444725271),(89,6653323627855065977747230737743889),(90,126940162754778232313184264),(91,3501389870579092293152167917558535875079487492),(94,2353026927207922285613233324851212),(95,98966247776308),(96,12819243169),(97,1144051205019992092),(98,138555109671036),(100,6936768498718703976492),(101,2393542236974530723470984396062739),(110,16980082815),(111,9297888682611179692156),(118,107598382910851808959569965),(123,75259432755183651978944535),(129,10604445847),(130,12215058583),(131,12215107735),(133,240186663971797407479105822745),(134,2454458795566284658305981558964249),(138,126035128912324906508050487),(139,1139547610694852809),(140,139098757529645),(142,105564190449728),(150,257522055577684927996519170056),(155,990910678767673506),(156,42041886251250385072778424733543923720),(157,7707625171273973735461717765480469),(158,76169706153089825214619689),(159,1121517266984673442),(160,9187509973088052903964),(162,93091568002678666383532037),(163,309516143387771241327747211289),(165,20771378191898561837303293966025039908),(167,3122236371975499292792537209709832342381592580),(168,139104127385644),(169,16979329068),(170,299612924825269208975067684905),(178,139098422247448),(179,16711737446),(182,1396168114978594847),(183,103366241001516),(184,126940679326662691903455254),(186,3383611),(187,136347495350312),(188,470474041341872926701439352935),(189,103366643703852),(190,14966546529),(195,16980123692),(197,4353868498390145507336),(201,1338799979950018800216235059494916),(202,837725059920863261),(204,10330613570575056158737),(205,125907571646566),(206,287233221352410276277856313380),(207,381132203472411013419583788318041982533638),(208,237703832053155936910694285318),(209,9372067455029222309961),(210,95668317429856),(211,95668317397088),(212,106114550341728),(213,138555109138552),(214,88521223381088),(215,107598862544212123917393965),(216,88521223315552),(217,106113677893728),(218,88520954880096),(219,106113677860960),(220,106113677795424),(221,15200585517488947904520),(222,7084274890716094791777),(223,71952923323898028316200825788630859796),(224,10920940892388331905032),(225,79327478062417243668854350739719159961110295118741510),(226,10847144907794861588519),(227,124825206662251983023669283),(229,139101174456416),(230,35810090766470751631237136551415005772606410375172),(233,15237474508084322050083),(235,3813598950869927821145381151631230798013906966),(236,9150648035978360823976),(237,1135013219238117428),(238,32519705015408352674336433127109659700372080558086),(240,10920940890739064381445),(245,76473007564206094699462711),(248,92919806844972),(250,12148056108),(251,125905155678252),(253,92919806599212),(254,125905424130092),(257,103366240804908),(258,125906229436460),(259,125905155432492),(261,6641584561993418833965),(262,1026919682362613805),(263,13872496542763081982025),(264,869298094726373530),(273,8227792856207959187529),(274,8117540284312602222688),(275,10847144912193109418018),(276,11437373172956055117849),(277,17047716088),(278,92919941062758),(279,9335174023512826839104),(280,125906363687014),(281,96218475946086),(282,100616522457190),(283,100617059360870),(284,819750800968704162),(285,77075920906967278381351015),(286,819750800968704103),(288,16979828800),(293,76775977055511937996357734),(295,1135043460841013357),(296,972891879460020320),(297,12885942397),(300,345766600224705865125995893882824367997060),(307,96218744381484),(308,102816082649132),(309,84628054391810127288229896),(310,1071986469458173996),(311,129205167022124),(312,126034354072493372836585508),(313,76472712416232191306178581),(314,15384850284146908626963),(315,1053937981793255469),(316,1053944579064422445),(317,70729171052466017311842349),(320,9924807708507631837218),(321,732891939054826204498636382225),(322,58032239699579345414987801),(323,65289410742128094764662880),(324,309511609399357786510797807641),(325,842273746169495596),(326,240182432731419742480669843481),(327,124830999183119044953169958),(328,1139514621720789050),(329,299608088568588428247082311721),(330,1139516819871432732),(331,1396207697397194774),(332,1121526064956866662),(334,14456693229382109350876470473903882244),(335,7047503009105268801580),(336,139654017663153),(337,100067035119783),(338,7084288396563684261932),(339,16040419431),(340,3434661880658765084754339506897829638380527652),(343,5131927531705061863864596418600998),(346,89464347776934416151158801),(350,8744810659159710703764),(353,97318121750572),(354,124825944730198607065964569),(355,139654889734270),(356,106114751733804),(357,20771540461079818391499949978736164884),(358,886400735277397584968231051287),(359,93091568025197764837482537),(360,1139547607808114752),(361,8117540280463371935840),(364,14647012061241271173124),(367,11437512780695071825939),(371,16711630906),(372,1387141674136010772),(375,475414917993410568711016128553),(376,103367511432038939214929939),(383,1121521658588086313),(384,2693463350283608498201),(386,103366240927788),(388,1121502421361950744),(390,136351522463861),(391,2109625644049131916409294293352470),(394,51512757301775376597198012759480393781),(417,1032479775680835256241600561188),(422,31132238211059700312907812),(426,732918534389799519218492055577),(427,11400551756698472751126),(431,180757381578517295911741366292),(434,125356406153333),(435,140200551866512),(436,26296534919090384597655577),(437,240186966203243294590826127368),(448,1026875694313054231),(452,1032479775533247787902085439517),(455,106115557187628),(458,8117540284311192903776),(460,139100771754080),(461,103916399468588),(462,139100906020908),(464,106115557138476),(467,106115556941868),(468,309503750385406111440645070870),(470,103915996815404),(471,139100905971756),(473,139100905775148),(474,8117540282662395191392),(475,10920940888539839799313),(476,9298023808194401501229),(477,9298010295745849294893),(478,1785032802502925514603269586100244),(482,1391642524984328214),(485,3813588059175486950821526881412918122066788356),(489,14462819345579271913478),(490,105556404969513),(493,62870636657588969543925896),(494,138554371768365),(499,842273747377504358),(500,139104127590444),(513,11437445226701668032534),(514,139104127393836),(515,1117020814115668071),(520,972881985667309612),(521,30529029805961730265759748),(526,1459208065542299652),(527,1459221259950268420),(529,125352446599271),(531,13490495650),(536,1067482319873949798),(538,4706086071084070251625349798756448),(539,179227241021511),(540,179227241136199),(541,1638599),(542,128106528039079),(543,106114751643692),(548,93094151118840774288384036),(552,14564270176),(554,869298640253304876),(556,130855911088294),(560,402911604447023141743598675672598952747031),(561,130307497500716),(563,15369281580),(564,13134644785966536532036),(566,810731505810702365),(567,136899465838646),(568,8117540284313877586016),(569,1824016129241743426),(570,2048741264040418498981349084528648),(572,1139547057784029212),(573,1117018613817319544),(574,107603769918611120544604205),(579,138551351017593),(580,7221280614359363798183568682098724),(581,13134550210374026240036),(583,130567973429475023482552332),(585,1139525618113151120),(587,114912388055181),(590,1396149973036736550),(591,1067481769849749549),(592,130857454583910),(594,139101979516972),(595,16711884896),(596,314468205850091591984893730852),(597,900812292571865128),(598,9372063008059611349094),(599,129757741097004),(600,30829600855720030204313616),(601,7084401006900703100973),(602,8052879218775196961843489800429574),(605,31435650307131915578294289),(606,972891880399544416),(607,3542139693309100163076),(608,114912724066400),(609,9335169522662313492576),(610,114912723607648),(611,114912455172192),(612,125907571646627),(613,11585127268431583174698),(614,1891570674280390701),(615,129661094579312764018679833),(620,29319144589005041095122969),(622,113643491687329514750812185),(623,127558718529717),(625,130307900350508),(633,11363649242107526488089),(638,93095700663360112709312537),(642,136900540334108),(644,136903761535072),(645,16980353120),(646,14563876960),(650,136903761928288),(651,119310501748832),(652,139103053258848),(653,1126307422886199267974486766842802156079218692),(654,1121522215860740198),(655,103367511427536988922372166),(656,15237560095721850101786),(661,32040076413534073833144348),(662,14832738400),(663,14832345184),(664,139103053652064),(665,140202699120736),(666,1053963817161850908),(668,1121501872478748696),(669,139104060145760),(671,9298023787845046935576),(673,2048704128861886609078791503609881),(674,139101174472748),(675,3813600311999395485091287276343471735079829510),(676,8032096675049588280127517135863814),(678,12913288357932669026334),(679,122610378874976),(680,14966571105),(681,9408596165900206874664),(682,120959769190533),(683,465543332571803222146343073465450558046224),(684,13171506741769000239126),(685,309516445619311716127276900393),(686,3800484175735438065709),(687,5111783772596654540651558406037529),(688,122609573568608),(689,990910679237263456),(690,999920078052524128),(691,999920078052130912),(692,136352327770232),(693,999920077515260000),(694,11363649248705267540013),(695,1387164214527172653),(696,1387177408666705956),(700,1135044008248049718),(706,13134568226422339960868),(708,12148031637),(716,544758906659393423114151034976),(717,125906699329684),(722,38083487868849825580826630),(723,11400619313991485415446),(724,131407277252710),(725,127556637737062),(726,130857454321766),(727,130855172620390),(728,103367511432038388519346198),(729,128108474212454),(730,136904835670118),(734,128106594902118),(735,5172631010172875060871737117253673),(741,139653279121508),(752,136904835899494),(753,136904835407974),(754,128108473950310),(755,1049464070926041191),(756,140203773485158),(757,140203772993638),(762,33249260523580786655698980),(763,136904567357542),(764,76471679385074708387373106),(767,567037293857808733551518220390),(770,1148547110884794470),(773,13134604256868827963428),(774,32644797613773472336879657),(780,90672277539926908315402269),(782,8117414157133615767596),(784,139104127639596),(785,1135037413930401837),(787,846779546565206060),(788,1139540462862344236),(789,881488572200130949032610013229),(790,6247608613620005626209659653488665),(791,767592949359915552953386549270),(792,1058450378587349036),(793,1058450378654703660),(794,11363649243207575085076),(796,13208400240362920927302),(799,12618104419557713666070),(800,125907571605606),(802,1062975417483550822),(803,1031434826929086567),(804,12080128052),(809,125905088454700),(811,1333105624627855377),(812,89464311009554755215458329),(814,125907236053036),(815,9298280537558256222248),(819,37178453918299658996064292),(821,19608465940005286728449907341566296086),(822,139098421903384),(828,1148547110884655206),(832,16980418748),(833,139100503080984),(835,138548666638360),(840,1026887242205569049),(848,13208400238161615511593),(855,17047683169),(856,819747498070695971),(867,105564391579688),(868,139104060137516),(871,1783450743219552262),(879,138548934615068),(884,125907840032812),(885,107605761685042485908643885),(886,14499438098204019703812),(887,16711360564),(888,14647012050793696116740),(889,10920801290145732263961),(890,32039854976034099578814468),(891,15089733908562725355524),(892,1841997538375368710),(893,127558718095404),(894,765084727195193116863389728804),(895,3481897),(896,3514653),(897,3547417),(898,139654889193593),(899,15237560108917600305202),(901,3252489),(902,3318025),(903,33249260523578037876727849),(904,5030602140398166530661763015770157),(906,1751925545827958790),(907,1765436344710070278),(908,15384809751750262292499),(909,1148540512741023840),(910,15827531609519291531283),(911,163424709428498565612926271492),(912,15532383704339938705427),(913,15237235799160585879571),(914,16980418656),(915,15938536383718563266610),(916,3481929),(917,3481959),(918,17047715961),(921,35062649090867646140096553),(923,3514649),(924,15705120965),(925,16710533164),(927,107605761608481292578889773),(928,93696104843584061894443039),(929,3481969),(930,1139536612960788524),(931,15906676780),(932,3514697),(934,1328587180855132166),(938,3449129),(939,2531625),(941,3547433),(942,3219755),(945,3416365),(947,3481901),(948,3547437),(950,10604470301),(951,11437512782895236112425),(954,3547445),(955,1135012663307706413),(959,3547447),(960,3800484171886946000925),(961,3416379),(969,3547457),(970,105561103065152),(972,1769972933713297474),(973,3252549),(974,2068993968221652408009572623859716),(975,1139536614571597868),(977,3800484175185682210836),(980,563003833450930196),(981,564561111473924028858211794988),(982,1135037413930541101),(983,13355991172),(986,125907571744870),(987,157907136621553571773342074898393659064345),(988,1058449279075696684),(989,138548666179608),(990,1058473471150161964),(991,842264400790577196),(992,11363649242107862163485),(993,3383639),(996,13221798050),(999,139648849444990),(1000,12618036868861905264713),(1001,311992929976338370547667189790),(1002,56826413392393993112879148),(1004,140200014766176),(1005,37782769249625495042367529),(1006,15369412773),(1008,299614134341569300789794873380),(1009,3449189),(1010,309517654655852345188011106340),(1012,3383655),(1014,3449191),(1015,693274532771876569179268227080),(1016,8412580081103282741285),(1018,1396220899052937269),(1019,14462814868371346866222),(1020,262470491963644309505084358662),(1021,5030515483991691649145728937426988),(1022,76169706153098623186862183),(1024,10920940895137379459110),(1025,1058437182904361004),(1026,2048741273712562988727120085360665),(1027,1121526064956604518),(1028,11400632837986386247768),(1029,138549337817212),(1030,139098757988410),(1031,31132238197548901095252000),(1032,99135717629535929439035400),(1035,299612925305010656780795355165),(1037,1067479018653614124),(1039,1396149973036736534),(1040,4464566977782614499373),(1042,3416445),(1043,8412471988114417819676),(1045,14610253696477514235920),(1047,3383679),(1048,11363649242107526488084),(1050,16711753830),(1052,1026913082406707240),(1054,855784545454309478),(1055,1121522214786998420),(1056,1139536612423868460),(1057,139103993077804),(1058,628938829182923552851497263125),(1060,1031433177661751398),(1061,119988322805682997972582406),(1062,9335119966570180608040),(1064,125355600715879),(1065,900812291498090536),(1067,1121524407165583400),(1068,17046642785),(1069,139103590490214),(1070,124826092412252982304612402),(1072,1044943977483362406),(1073,51509978324425546537373823031492870148),(1074,881473760460799972890502774820),(1075,140203504681062),(1076,14610105065593773359110),(1077,8560181062994285076582),(1079,7084410014100092182686),(1081,1121505170209136742),(1082,1144053406190518316),(1083,6287802012729674287392267459231748),(1086,1139531665762648108),(1087,1139541010066882604),(1089,9372085503512726208556),(1093,215421515808933400127878594564),(1094,32644797613767974376046633),(1096,1139547610291896384),(1098,1135006066237988909),(1103,76170960743384612085202989),(1110,8117504251668567629920),(1111,128656551936028),(1112,20098056206134336375499091488142385812947987537936),(1113,16980082784),(1115,139100368404524),(1119,76774169062905936029212697),(1126,163424709428498568361369796612),(1127,1071984266005733478),(1129,139101174407264),(1131,136903694557286),(1136,1139541008321970204),(1141,262473817026188621641226010630),(1144,124826203092717423957598263),(1155,180759195041015678651917811721),(1156,16980082809),(1158,2150123604822501335320604474130436),(1160,131407545745511),(1168,421969742433686649593598532539770254524420),(1169,262470491963644311155090112518),(1171,16712007776),(1178,124828453883730841331204163),(1179,11363649242107258019859),(1180,136904567234656),(1181,22972247214591635689095172),(1182,9297969753445880012840),(1183,16711884927),(1186,12483231802),(1191,16980418625),(1192,1135035763789889564),(1196,1062975417483559014),(1201,16711884865),(1203,139104932896960),(1204,1144053409479696510),(1208,1144053408941981792),(1209,614074478963672038512452149273),(1211,16980475969),(1217,1053963821054165046),(1218,1139516821349032106),(1219,105564391596072),(1220,1134996177076527228),(1222,29319144665570633075466265),(1224,1139516821349032090),(1226,1143983582705557577),(1229,130857454600294),(1230,855787295844008087),(1237,139104060285024),(1238,11363716799401008857117),(1240,299612925305010659529708707885),(1241,16980476000),(1242,125907571646617),(1246,129757741654118),(1248,139650124816510),(1252,1144053409478852652),(1255,1396146124611698710),(1256,3416373),(1257,3088693),(1258,1387177408666705940),(1259,3449141),(1260,139104060186805),(1261,89464348029135995418124293),(1262,931007680981276002685425614873),(1264,206718655995932),(1266,76775976929407296380829721),(1267,11363716799950899027988),(1268,3481957),(1269,2924853),(1270,1116981778298609784),(1272,3383607),(1273,93469629776004),(1274,11363649245956488470569),(1276,3088695),(1277,13872496543862459277337),(1278,13134568225872584024105),(1279,11585001168741595570202),(1280,93091568209848098338783273),(1281,2150123604822501389363800002658310),(1282,11363649245956354228269),(1284,93091568025196665124528169),(1287,130855306838118),(1289,109961364316249),(1290,15975402818378152689684),(1291,136351723749416),(1293,108203177889075699699343401),(1294,1139547061073256568),(1295,139104060145821),(1297,2454463750953957205017653802631204),(1298,1116998822607650856),(1299,129757741818020),(1300,1121526064956645539),(1302,427415755685924352191426747748844711288838),(1304,15705350341),(1305,127558718529700),(1306,122056328028256),(1309,2548009),(1310,136902687375456),(1312,14966841441),(1315,990910678432129177),(1316,139102986444981),(1317,84628017435269385861365768),(1319,105563988983872),(1321,92919001186368),(1322,92919000727604),(1324,125907571646628),(1330,84628054184644544429211665),(1331,136350314561656),(1335,1135009364772757533),(1337,3416421),(1338,2109620692288900978903601092263956),(1340,11363716797201985601556),(1342,3088681),(1343,16712007881),(1344,16980222149),(1345,13134644787616005259300),(1349,85841887288559785981747220),(1352,905319193217540233),(1353,16711753897),(1356,113643491687321268010688537),(1359,91270472294443),(1360,90170892574759),(1363,1031445275444060308),(1365,16644571261),(1367,16980074653),(1369,93469495549991),(1375,1396185707433091094),(1376,9150611980239077974053),(1377,13171497719174300844068),(1382,13134644787066249322537),(1383,13134626775416653520932),(1384,89464348029142593159110664),(1385,127558718136453),(1386,36573843362459620236214308),(1388,138548935073820),(1394,89464311135655545251635236),(1395,217899512208696292325005139988),(1396,113643491624268672593748021),(1399,99135496273106796059893768),(1400,11363716799401008930857),(1401,1121501867177214016),(1402,139102986444987),(1408,84628054328766330044620820),(1409,136904567357641),(1413,2109588490735310581555671108599816),(1419,125907840041101),(1423,14966800539),(1425,13208440770560342548553),(1426,217895582757038166813528195080),(1430,11437373172956055093273),(1432,11363757329598632009764),(1435,1143983582705623129),(1436,1143983582705557529),(1439,2352977409606350870395089460559880),(1442,100615380787239),(1444,10920927384338698674184),(1452,2352908083452993533514966081126408),(1454,84628054391824420939399176),(1458,17047224445),(1459,309516445692932055387276156969),(1464,1026913077574344741),(1465,2535588435190407518493646237638692),(1468,2353017021571877128771592339619860),(1469,36573732681995178113146921),(1470,869299194305052705),(1473,11437445230550093045801),(1475,7969714099905477402633),(1480,138551350992960),(1481,8412471985915394564120),(1485,9298190436981158461564),(1487,105565331054656),(1489,113643491687329513744179241),(1491,10957910980217357008984),(1492,13208364209366676987945),(1493,93091568002678666652000276),(1495,35061136435335603819823124),(1497,1135033012326801532),(1500,12215083159),(1501,415961757322706005379592093700),(1503,1396185707433091110),(1504,89464237222574612355031048),(1507,138555109671032),(1508,10920801279150615986201),(1514,9298280537558256238664),(1516,267426182052018772385477271593),(1517,2150098839976533167854894152990724),(1518,2089306090804246212804507454439432),(1520,742796666782169733297973993489),(1522,1333121018059104294),(1523,10920801280799883427865),(1524,1144053409278304382),(1528,138553766879285),(1533,12483272762),(1539,1139541013222031412),(1540,13909376508015984435222),(1541,37782658375505168960921608),(1545,1261056275853246471),(1546,113643491687329514818117657),(1547,128656552230976),(1551,777463219122592087540249108499),(1552,12618577314011329257494),(1558,9372067513853228417064),(1562,128656552034344),(1563,15237560108917600051250),(1564,89464347885024655834292229),(1566,1139514621720789020),(1570,107598678076773038303813667),(1572,819754096349077556),(1576,138554170245244),(1577,11437512782895235981337),(1578,89464348029139843910148101),(1579,93696104730988573316472873),(1581,89464347821974261319671843),(1582,15237542078024470020118),(1583,84628386437721347741392904),(1585,1135012671696379957),(1586,534975058430475924070153993122502391513094),(1590,36573843362459620370456612),(1592,107598678076774687773073476),(1593,107598678072269438676475945),(1599,15238014972478085587014),(1601,138555109081185),(1604,2231322579063310946032723608133657),(1606,140203504681135),(1608,11474406290286323621910),(1609,36573474423075646063558681),(1610,4280108551391263694889),(1612,11363739317399145652249),(1613,15938473325626191806500),(1614,272378244514438206082985115689),(1615,84628054391824421409202196),(1617,869299194237894814),(1618,267426182052032287033119842345),(1622,139103993372892),(1625,2048741269480400219812491260272662),(1628,1044961021121700003),(1630,10367601642565148393494),(1631,2393542227302386202213211216969736),(1632,38387195243426663872405526),(1634,16712007833),(1635,84628386370166254490329113),(1636,90673421260580225223573545),(1637,89464347812967062064930824),(1640,125907571744937),(1641,777463219196379063835288641562),(1642,99135717634043377827258376),(1643,10920927384338698674214),(1644,869296994005762100),(1645,7221300425027028199148617258672164),(1646,1067482317055287450),(1648,855784545655701656),(1649,107598382910851808959569961),(1650,105015105847459),(1656,257522661258232984156594552854),(1658,31435871731112846156939289),(1661,136352327540800),(1662,126035128867282860168880164),(1664,93091568025196665124397081),(1666,1135012663307706397),(1673,13134604257418516668452),(1674,1603350193733672996),(1676,15237474524030059462678),(1677,138549740183592),(1679,9408681751338913300631),(1687,1603338098971156525),(1691,138551351042112),(1692,139103993372860),(1694,299612924271866886763781062681),(1696,1117018613012013176),(1699,139653681873022),(1700,31133049917325893372657684),(1701,3800421132487614603289),(1702,89464311009554755215458309),(1706,138551350796352),(1709,138550545686645),(1711,136355146989688),(1712,15975348768584749072392),(1715,1042421682784182024677563334681),(1716,255046175757377596626382954532),(1717,9335101965919057543316),(1723,1031427680908894356),(1729,16980484325),(1730,16980222140),(1731,32644797613770723155132457),(1732,125357748199465),(1733,1607818055877165076),(1737,250085953230197253612597747737),(1740,3800484178484351377453),(1741,756693258285949060),(1744,792301272474878621167380504589),(1745,136352327729249),(1746,12618104422856315822087),(1749,89464348029142592689324040),(1752,107598678076771388835045412),(1753,11363649248705535975465),(1756,139104060186811),(1763,1139547060871864440),(1764,120960775135253),(1767,1135012669683114037),(1768,1917132),(1781,1139539363417817152),(1783,1139541009127276584),(1786,16980476138),(1787,11363487112520941248532),(1789,990910678767476869),(1790,129757741613093),(1792,31133049917338538226163732),(1793,125357748330601),(1795,1117023015084687404),(1796,138555109081153),(1797,1139547060871594104),(1798,1148520721598955670),(1799,812120101274010199155186147398),(1801,16980418765),(1807,1139539913710534820),(1809,16980459708),(1810,10957897456222456176662),(1813,8449581673792694198408),(1815,864780199165861952),(1818,124828675262674120730927126),(1820,9150616488240846372984),(1823,138555109056565),(1829,1630311),(1831,10920936398135492943908),(1832,139650862661729),(1835,89464311009550906924777497),(1836,90675745743992145096056868),(1837,89464975092337560468619289),(1838,102262634897459),(1839,107598678076772488548032553),(1841,124826092412252981700288531),(1842,164713448857928919711826546411868415795206),(1843,13134604257418583777347),(1845,7261870196598804012851694345314342),(1851,69956870547573856363903789071744663572),(1855,136904567357609),(1863,8412706208290255831181),(1866,1134975279509479447),(1868,124825391300854247319855129),(1869,109962437927015),(1873,1116992224263053432),(1876,84628386433217749590450201),(1879,93393319990873888777494553),(1880,564555667728567452137953665049),(1885,255035295314320597772304359449),(1886,16711983305),(1890,1116958681976741911),(1894,136352327770176),(1895,2352977417766858429740411802296340),(1898,15495760477255641989168),(1899,16040960204),(1900,139104261603516),(1901,13171547282412923445321),(1902,732894054970293563059209576484),(1910,136904768487549),(1913,102266795630643),(1914,886454532660837893746031140900),(1916,13208945173718607781929),(1919,810733699196231725),(1921,4848048047966142291586137914269721),(1928,463926290916220973),(1931,63173901247271939285139638),(1932,4649119985813453864985),(1935,1139541010738053164)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2472568 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14b41df8867115d 0xb0420c88b110c6 0x27a46d58b4919c6 0x1dac3b889f10dfe) (w 0x129c45d86110552 0x22d42e888a90272 0x227441a88ab00a2 0x141441382d500c2)) (q (w 0x1064160851a8273 0x317c22b8dab1692 0x1dc439b87490dfe 0x12e402885d10ee6) (w 0x62c46642a989fe 0x2d2457782c10872 0x18402886ff0e52 0x85437b87a509fe))) (q (q (w 0x19dc1548145126e 0x10e407d81988317 0x1cd462f87b7119a 0x85437b87a50316) (w 0x19dc0a284ff00a2 0x4b20a2c2a9126e 0x209c09c81450162 0x22a441b8017067e)) (q (w 0x22d42e888a30186 0x20d445580510282 0x141444e88790116 0x142c17b84e08163) (w 0x105425386df1166 0x1d4c53985850dce 0x18540f188a717ce 0x2c4034832f056e)))) (q (q (q (w 0x22c43c88351156 0x22740a088b50ba2 0x1b7c453408b8a0a 0x4e637388a68163) (w 0x1a8410d8d610fe5 0x11fc00d841e8283 0x27443a48cd508a6 0x44a00dc7530eb2)) (q (w 0x212c44580d1197a 0x6c37981c103ca 0x65c0c486cf0f36 0x184028814109f2) (w 0x259c45d401b857e 0x22c19188a70dba 0x2744539873e8283 0x1bcc4528753010e))) (q (q (w 0x141444e82bf1b26 0x40c098823a810f 0x16fc3068533114a 0x182404388ab106a) (w 0x22d441380b11366 0x5c282889d0282 0x4e425386930b6e 0xc8c45380c3063a)) (q (w 0x14d2043c8790116 0x3bfc35586a90c42 0x229c34f833506c6 0x19e2045c0870676) (w 0x16d44f8843b062a 0x22d44fa888d0ed6 0x5c19488a3195a 0x141444e82bf066a))))) (q (q (q (q (w 0xcec45386d3117a 0x1a94304868d010e 0xd9c2f586ba8163 0x158c44681b5034e) (w 0x22bc3128495116a 0x5c19488a30162 0x141444e82bf066a 0x182404585090d26)) (q (w 0x1b4c45e88b30d4a 0x22e043833b114e 0xcec04584b311c1 0x26cc4598087066a) (w 0x21c19d88a70dbe 0x21c19d88a70dce 0x17c76e8ace8117 0x30e26085628163))) (q (q (w 0x22e2098c69b10b9 0x4e6453808b0dc6 0x1a0a0c0e50609 0x12047074145895e) (w 0x194a0c4c51f0a56 0x23844d9418b840a 0x6663388af0832f 0x142c7098cad115d)) (q (w 0x2b6404588b90dc2 0x89a0dac08b1172 0x1b5445c41c18562 0x151445941e58116) (w 0x22ec37081968477 0x65e04588b903ca 0x1b541b189091175 0x20743ba81970dd6)))) (q (q (q (w 0x22d44f0881514e6 0x65e04588b9036a 0x4e41fc8c3d1211 0x65c450808b1172) (w 0x65e21f840c8273 0x22c45c813915b1 0x6540f389ac8117 0x65466c88c48273)) (q (w 0x394419789c4836b 0x16d475d893083cb 0xc744c0808705ce 0x68c1cc80a50d26) (w 0x1a44e088dd0d3e 0xfe416384a70212 0x257a043c9c503ca 0x21e4e28087065e))) (q (q (w 0x271404383351135 0x296298887c810f 0x22a0d9c1b30115 0x334182416f82de) (w 0xaa6382808683cb 0x22ca163c6e3010d 0xe94043868d0d5e 0x21e15482c712be)) (q (w 0x22a154cd3917d1 0x77c30c40e981d2 0xaa435542c7856e 0x279418089808553) (w 0x73218ac087122e 0xecc42041cd8dda 0x10e606b808a883f 0x25243ba8aaf1bee)))))) (q (q (q (q (q (w 0x20d423e8f110fce 0x259c4dd81a31302 0x1b9c4e383291136 0xfe437189c516ca) (w 0x277222bc087122e 0xc544e286710bb6 0x274440a80610d3e 0x21c48b80d70082)) (q (w 0x11f6191822a88bf 0x117e22b895f08be 0x257c22f83211135 0x90423e445f88ae) (w 0x117c045845712be 0x117e2a2887488af 0x271c373847d92be 0x26ca240c4570db6))) (q (q (w 0x134624084571392 0x13444e3832316c9 0x115c11d870489a3 0x2714371895f0902) (w 0x285a22bc93109a2 0x237449886e3064e 0xc7c4af448188ae 0x24c422b88dd0902)) (q (w 0x120659c882088af 0x1a268c52f0115 0x14162f88ad30992 0x22a28dc5451ca1) (w 0x22a28fc3830232 0x19c045452b955e 0x1b8c19b895e8a6f 0x16362e989b08a97)))) (q (q (q (w 0x245c33882d5004d 0x1b8c4af8457010e 0x9e36a854b11ba 0x26cc4e8881515d1) (w 0x21c48b85df004e 0xfa42a588dd08ae 0x512013c6d5138e 0x9c4c084250e8a)) (q (w 0x9e36a89c707d2 0x26f410e85c91001 0x25a422b8087122e 0x1dc437f86d5138e) (w 0x115c3388027059e 0x152c46e8087122e 0x26044ca8292828b 0x245c16a8027028a))) (q (q (w 0x152c46e8457010e 0x5161bc851e804f 0x271c01383630551 0x1b8c23e40278daa) (w 0x2002149c6d5138e 0x180c07180071566 0x125420a8d4709c2 0x6dc304856301da)) (q (w 0x13bc106850b1366 0x1dc44f486ff16f6 0x5144fa86e312be 0x175436a89c70526) (w 0x152c46e80271376 0x2cdc043891708ae 0x26ec149814516f6 0x115c0438917004e))))) (q (q (q (q (w 0x1b544e3854b11ba 0x26ec4b8822a804f 0x1202154c8590d1a 0xaa40438917028a) (w 0xa4c39680271136 0x30b46c385b4804f 0xc4c0845705aa 0x27143088087122e)) (q (w 0xe9c0454293804e 0xe9e41a89808553 0x115c16a81a31b0e 0x26cc3048087122e) (w 0x9c4e288b306c6 0x10140a841a3938e 0x23742f18d9902a3 0x21c48b89bb0346))) (q (q (w 0x1a4c4e389b308ae 0x68e01389c5094e 0x17dc1f4873311b9 0x21c48b81a30bde) (w 0x1a4c4e389b308ae 0x68e01389c5094e 0x22c44d831511b9 0x90419d83390a8a)) (q (w 0x271c45981a312be 0x26a20d1c027138a 0x1064422871f1496 0x27a46d58a83082a) (w 0x1dc416087370dfe 0x79c4fa8c0b0ee6 0x17dc4c089bb00a2 0x129c22b896f106a)))) (q (q (q (w 0x245c0018027138a 0xbf445f4003810e 0x26ea18ac89b08ae 0xc542208ebd0526) (w 0x1a4c0d1889b0006 0x8fc01389c5094e 0xa4e19d8b648007 0x9c4e281a30006)) (q (w 0x237419c8b648007 0x68c01389c50006 0x694016829e8007 0x39c042861d09c2) (w 0x19c1cd8411000e 0xcec4af41a38a5e 0xc5601389c50dce 0xc0422f44118006))) (q (q (w 0x9044c088dd0116 0x257c4e389e50672 0x21c48b86e70db6 0x104444d8027138a) (w 0xdec04540038006 0xd8c0a2841f1106 0x19dc4dd8675138e 0x14ea120c087122e)) (q (w 0x271c1f488830dce 0x245c33b89bb0cea 0x19d44e3851b010e 0xfa44d98087122e) (w 0x19d44e386771376 0x26ea208c087122e 0x19d44e3867712e2 0x26ea20fc087122e))))))) (q (q (q (q (q (q (w 0x19d44e3867712d2 0x42a22fc087122e 0x226c4d48e1f03a2 0x271422b851309b6) (w 0x90433b89bb004e 0x14f40458be9083e 0x21c48b8675138e 0xc0418a889a8483)) (q (w 0x90434985ef11ba 0x2fa404581171302 0x271422f86a70a7a 0x271c33b89bb004e) (w 0x104404389170cea 0xe9a001c003083e 0x271446e85dd0b8a 0x29fa043c003004e))) (q (q (w 0x271400181178b6e 0xa8412c4241804e 0x7cc11688cf0c02 0x170c569833d1452) (w 0x173c4dd85b7010e 0x9c4e282411302 0x21c56987cf0006 0x26042e789bb0b6e)) (q (w 0x22a001c0030482 0x68c6e7402781c2 0x7dc003408798c6 0x38640d84af144e) (w 0x1b4c19d833d118d 0xd400741a38006 0x15cc16a863b1982 0x1b4c08481a308de)))) (q (q (q (w 0xcec579400f8006 0x3e001800f0da6 0x1b4c4ae822f0b95 0x286c16742418006) (w 0x1d443a987e913a2 0x96610e81451002 0x3c120c33b0481 0x902007c5130526)) (q (w 0xa120c5130526 0x151c4a942a18da2 0x182c10c8445089a 0x2f041638be1007e) (w 0x1bfc3b389e91002 0x22c3b587710f86 0x4641ea8145059e 0xa844d986091e3e))) (q (q (w 0xcec4a5884f1236 0x18400186d30652 0x9042eb81e70cee 0x2572007c1a3001e) (w 0x1b4c149800f0676 0x3742007c6ef0006 0x6b40454119880a 0x90678f86a88347)) (q (w 0x1972149c4730ec1 0x1b5446d42a1884a 0xc5637188c7074a 0xe9e18a832f11b1) (w 0xc46c83350aa5 0xc541d388c70da6 0xe9e00180dd062b 0xe9c208c6c511b5))))) (q (q (q (q (w 0x154c46343a78006 0xe9e34683a7065e 0x125424f441f866a 0xd643e4829e88af) (w 0x256a14fc26909c2 0x223446d445f8da6 0x12060fd87d488fb 0x235226dc0611891)) (q (w 0x32228dc8db1a2a 0x24ba161c2c303f6 0x332c46d447d88fa 0x5c489451f922a) (w 0x9c613887528a77 0x16ec33d866f1445 0x13ec0a287e08a8f 0x10e44f3454b83da))) (q (q (w 0x280a21cc3630756 0x154e1a78cd304ba 0x15d62ba860f0b05 0xd4413181290525) (w 0x40c41e4129869e 0x946253825084c7 0x25fa0aac5db02a9 0x176446d89b90336)) (q (w 0x32320cdc5db0b9a 0x6a43fd429387e2 0x13046e845bb84d2 0x284a2e5c5650b7f) (w 0xe1416745d78212 0x177e36980028bb3 0x25122f8c23f1d35 0xa8c303460d86ea)))) (q (q (q (w 0x183e2ee897c8547 0x92a30cc4e3095d 0x8fc2ee894d0646 0x36242f8860f0bbe) (w 0x17744a6424b8bb6 0x157e2af88988be3 0x26da08bc1170495 0x176c12585d1095a)) (q (w 0x13cc29d4117822e 0x45e2e281168497 0xfd2256c15f0115 0xf345ed43f599ca) (w 0x197616e89ff06a6 0x382234dcbb9023d 0xcb44ad8141075e 0x9841718c1e8283))) (q (q (w 0xb8e36787f90de2 0x31140e3824504f9 0x78c2bb825f05c2 0x14ec4f3892c838f) (w 0xb8606b8040848b 0x6606b80190115 0x2c2a2bbc33b136d 0x43402883fb07fa)) (q (w 0x3ec27d8ad51cca 0x269c2ea81e705aa 0x26e448a88db125e 0xfee1b2887112da) (w 0xff623f84830b09 0x22a23fc3eb0c65 0xe6c0454397872e 0x64e06981928737)))))) (q (q (q (q (q (w 0xd401b89cf108d 0x171423d8640806b 0x287464144838c1e 0x18ce30785c5137a) (w 0x11ac55385e9012d 0x26f42128451057a 0x82c010802b0c66 0x45c24185b7047e)) (q (w 0x17144de8e070c82 0x114421a40218c1e 0x188c3d684950c66 0x840e485ad0bd2) (w 0x16dc11f8a1d1c0e 0x19044de8117084a 0x2432010c60f0b8a 0x25e0a1814900e6))) (q (q (w 0x19dc4db8a1d1365 0x5261e38c56822f 0x6f41fd84a71385 0x6c20dec3f90516) (w 0xd8c405861d0dce 0xde41fc8c6300ce 0x7261be837b0116 0xa7a01dc2070075)) (q (w 0x29c240803b037a 0x57430e817307f2 0x19c4c4880b010a 0xd8c172853f0392) (w 0xde41fc8c6306fa 0x14ba0aec37b0116 0xdec0ae808b0dce 0x18c41b385de82bb)))) (q (q (q (w 0x22c1bc83f918c6 0x59c33c417386f6 0x26e41a081e71ad2 0xefc06f82e50076) (w 0xb54033880b0c62 0xbf41fb8239125e 0x5cc04d82bf0c62 0x1ee409782c3127a)) (q (w 0xb94137836302ba 0x19c1be880b010a 0xde41bd808b18c6 0x3c115403b87f2) (w 0xd8c01d892f08fe 0x318c0ae837d06f2 0xdec4a8800f87f2 0x1b9c0d6403b86fa))) (q (q (w 0xec628808902be 0xde403380df06c6 0x318c1bd808b02ba 0x3e1be800f07f2) (w 0x3c1bc84a51ba1 0x287a01dc37b0116 0xde41b1803b0c42 0x3e007837b0116)) (q (w 0x27a01dc62112ed 0xee01d8dd1080a 0x1382033c4fb134d 0x1d1c6fe408992c6) (w 0x15c00783bd15ce 0x26e37186d30006 0x26c2fb84330035 0x15c00784f90bba))))) (q (q (q (q (w 0x15f437186d30006 0x6c75e897e8037 0x269c4b6887109a6 0x1b8c4e18089019a) (w 0x1b8c75e89c28113 0x35c00d89a68137 0x1b9c253852f0116 0x21c4044809b12fe)) (q (w 0x6e37189c312da 0x114c0478c7f0f4d 0x135427c8433014e 0x28c414989a70fb2) (w 0xb9425385f7067e 0x1054001810900c2 0x144373842512fe 0x6c212897f0bba))) (q (q (w 0xc02b823f07f2 0x6e37189c30da6 0x35c04581a504a1 0x161c3f3877505e6) (w 0x1ce422d85730526 0x1a4c0f3800f106a 0x15c11f833f094e 0xb9437186d30006)) (q (w 0x22620a83f90212 0x2244bf82710de5 0x17440f38bf1082a 0x15c00d89b90dce) (w 0x270c369800f0006 0x2d141ff40898dc6 0x275c37f879119ae 0x35c0c782f30ee2)))) (q (q (q (w 0x14bc3ec808b0206 0xafc084800f09c2 0x1b4c001805703ce 0x4ac38e409b8dc6) (w 0x1e5c16d871501e2 0x184c20e893b0dea 0x344c10d82170b0e 0x25fc02588350ae6)) (q (w 0x1bcc1268c550c16 0x1dc437f89e919ae 0x26c06682f30ee6 0x1744253833f0112) (w 0x2fc44dc86e703ce 0x21c44b682bf0036 0x3c17283f91386 0xc02b823f0212))) (q (q (w 0x269200dc6e30da6 0x1b7400d40899a96 0x179c21d86048037 0x311414d879c8137) (w 0x33242448e5f19c6 0x27a462a82470de6 0x77c00786ff0ece 0x26cc304803b0566)) (q (w 0xbf425386930b6e 0x8fc373801b067e 0x1b8c369800300ae 0x19dc1fc810905ca) (w 0x37e406808a813f 0x27c3b882e11b66 0x1b4c001803b00ae 0x12f204fc01b0dc6)))))))) (q (q (q (q (q (q (q (w 0x3744149809b08b6 0x33404584e11502 0xec2858df705c2 0x6c19f84a70d26) (w 0xc02b823f0dce 0x42417286e30da6 0x37ec003409b87f2 0x12cc68f8e0c81e3)) (q (w 0x25e412d81cf01e2 0x91c3798cc90426 0x26c3b886ff0ece 0x1a4c19f85b7013e) (w 0xacc0ef8109094e 0x83430488b30a16 0xec1728057047e 0x1b8c36980031366))) (q (q (w 0x26e1fc801b0dce 0x19a444581270e39 0x269414d86f51276 0x338c2ba8583188a) (w 0xad41238cc90912 0x1bfc3b389e918aa 0xb8418087730ee2 0xacc0ef800f01ae)) (q (w 0xec08b896b0c12 0x21b4373801b1366 0x15c04d89b70ba2 0x27e37186d30006) (w 0x27c04580131019 0x26c4b589b70ba2 0x15c01d82b3001e 0x6c37389b30c12)))) (q (q (q (w 0x360c37186d30006 0x4e00d86e71366 0x6e009894f0f75 0x6b451a871b0045) (w 0x15e36e865e8047 0x15a011c0230115 0x1424349894f0afa 0xa3c0dd40578036)) (q (w 0xe40198037108e 0xca419e80228067 0x8e36980030036 0xe60a487410d9d) (w 0x1b3c0c983c907fd 0xe43bd872b0d42 0x3c03082ed096a 0x212a04dc2d5057e))) (q (q (w 0x1dfc201803901fe 0x26c32d85a10fe6 0x195c727801103aa 0xa3c3a8876b0f1a) (w 0x87401189a70866 0x25b44bf892f05aa 0x18415f80330dba 0x1a4c2db8329129e)) (q (w 0x24e400d85090bee 0x1b9c02b86d30006 0x1a3c4e98baa8023 0x6e487836501ae) (w 0x2022011c50d148d 0xd9421184fd09f6 0x129c238403380c2 0x24042a589528073))))) (q (q (q (q (w 0x26e3da8a0e80af 0x50204fc0b9092d 0xa6c0e240f180d2 0x45e19983a68207) (w 0x16a097c01304e5 0x1a2c178405b8a22 0x5263698f188283 0x13720aec6711411)) (q (w 0x140c580415f8cf6 0x64e33182cc82e7 0xea20d2c615035d 0x19dc09c41ad870e) (w 0x6be20786f48273 0x1d020ddc383058d 0x19d400441bd8d16 0x71600983548013))) (q (q (w 0x6720e4c3850ab5 0xdc4055419d801e 0x32e07a80ca8157 0x21a105c4f91009) (w 0x13ec08640878eee 0x66e2e0819a821b 0xb2a115c0130c59 0x19dc66d42518cee)) (q (w 0xce172803284e3 0xd1a139c3731459 0x304c0cf428b80d2 0x2de1b980b6833f) (w 0x154a147cda50795 0x19dc0ee429386e6 0xf611f803c83bb 0xa14dc3eb0005)))) (q (q (q (w 0xf84001429f8d6e 0xb0e1ef8002857b 0xa163c5eb0005 0xfc400142cb87e6) (w 0xb6e1f18002859b 0xa178c3e50005 0xfb400142f387de 0xd1e32180028683)) (q (w 0xa1aac5e90005 0x1afc00143678a66 0xde635d800286e7 0xa1bdc6bd0005) (w 0x53404540038d72 0xdf61d1808a829b 0x22a1d1c3ab0115 0xe4404543a78762))) (q (q (w 0xe7e1cf808a8723 0x22a1d4c53d0115 0x1f404540e781ce 0x216042808a80fb) (w 0x22a040c0810115 0x6c404543ab8a32 0xec61d9808a8363 0x22a1d6c3ad0115)) (q (w 0x55c045415982b2 0x22e0ad808a82af 0xee20adc1350775 0x4d425943b3826a) (w 0xde45208002826b 0xeee2a0837a8773 0x8aa1dec355141d 0xf1e0ef81c50eae)))))) (q (q (q (q (q (w 0xec41cf856f1265 0x30e410b890c8793 0x1944325859f0286 0x1fa438086ff0c26) (w 0x1dcc3b88a751b0e 0x6442fe82d70ed6 0x37ac499813906c6 0x1b2435485230752)) (q (w 0x16e44a5884f0d4e 0x4bc0f380610ae6 0x22141778f1f0d4e 0x142c78f86a6825f) (w 0x1f9c3ba822a842f 0x19dc10b8d2f1166 0x4be442812f03ce 0xd8c387864b1b0d))) (q (q (w 0xb5464a8f1f0d52 0x19dc09783291236 0xf2e3468a52825f 0x34bc0a280191b15) (w 0x3e431e81c287bf 0x35242ce8639082e 0x13416b87e914ea 0x6441b589330ed6)) (q (w 0xec41ce822b01ae 0x213c1ef824106c6 0x13bc2b985b91296 0x254c21984a70f2a) (w 0x3e633b850f129a 0x70e1bd8f0306f1 0xefc11484cf0ef9 0x15cc48d89010386)))) (q (q (q (w 0x255c19383330b6e 0x13e4117869311ae 0x22144a98a93129a 0xefc43b422b8796) (w 0x12ec0f781c30efa 0x10cc07c8573099e 0x8ac25384f91296 0x255c2e7890105aa)) (q (w 0x2a4c4a683331122 0x254c193891b01f6 0xf2207cc3cb110a 0x70e1b186771a02) (w 0xd546f586ab0b4e 0x13e41bd83790a82 0x255c48082d5173e 0x2a4c4a683331122))) (q (q (w 0x254c193891b01f6 0x3e607c83cb110a 0x3aa41b5c3a90d55 0x1df44e887370386) (w 0x3e41df82290ef2 0x24044ab891b05aa 0x129c1998891064e 0xf2c44289530456)) (q (w 0x8ae1d8824081f3 0xbf41728109067d 0x105401f43df81f2 0xea401383b109c2) (w 0x1d743fb43e18a26 0x112c132865507c7 0x93413e834b0432 0xf5462d81351002))))) (q (q (q (q (w 0x1bfc1728615007e 0x27a430587430ece 0x17441b189f50ee2 0x21ba1f2c67703ce) (w 0xc1bc860702fe 0x3c7c3538deb06aa 0x27a41f083e5073a 0xbf41b189f50ee2)) (q (w 0x20d41ef8885129a 0xe7607c88c7025e 0xa4c10c83e304c9 0x12245f0827d0caa) (w 0x1d0c1df8c5b1002 0x5d437f876713d2 0x199c3b5877106f2 0x5143e085fd0c02))) (q (q (w 0xea46f5860907aa 0x1aac35482410972 0x20d44a6839d1166 0x213c2e8812f03ce) (w 0xb5407c88c71296 0x352c28e42d185a2 0x8bc75e894d12a6 0x14ec29c80f9118e)) (q (w 0xee21cec68d05a2 0x129c25c86550c6e 0x14e45f387550ffe 0x231c2e8861507aa) (w 0x14ec03480f90fe2 0xe744ab868d05a2 0x142c0c883a88773 0x2c2c08980cd09c2)))) (q (q (q (w 0x254c02880fb09f2 0x1cdc2c284150772 0x2f9c3a9875914e6 0x17443f883d50a72) (w 0x255c30a80f9118e 0xb4429d8069073a 0x1fa477c43a98d1a 0x2b941df875106f2)) (q (w 0xea44a6883517b2 0xe744ab87f10c2a 0xb4429d806907aa 0xb4607c88c70d1a) (w 0xc744ab812f1201 0x231c41a850f1606 0xe76168891b01f2 0x231c45982ef0481))) (q (q (w 0xb4448d832901f2 0xec4146821685df 0x79c1778363078e 0x221446389570cee) (w 0x2534168891b0652 0x240444880f9073a 0x3e6168891b063a 0x1d441cc80fb1c69)) (q (w 0xc745e086d11236 0x14403483d501f2 0x254c29c8333118e 0x330408b428d92ae) (w 0x3e41cc893305ba 0xc7448d8835066a 0x14e407c80fb0da2 0xc7448d88350ae6))))))) (q (q (q (q (q (q (w 0x255c146894d12a6 0xa3449f822e851b 0xec4355428d81f2 0xbbe36880f885a3) (w 0x84c22580310ca9 0x1d0c4008bc1007e 0xf543b886ff13d2 0x182478f8145059e)) (q (w 0x19dc21d82ef1366 0x231c2db889112ae 0x253414689010bc6 0x26ca018c91b0b6a) (w 0xf1c459403f85de 0xfa199c6770da2 0xca444283331e3e 0x16d4463894d0062))) (q (q (w 0xa3448080f90bc6 0x249a018c89112ae 0x124a018c03105de 0x1dd42b2808f0386) (w 0x2c8c64487f30a82 0x253448d82d512a6 0x3e431d8a93064e 0x22142b985b90a16)) (q (w 0x255c09788c70796 0x240401884a7045e 0xc607c86d1051a 0x257201fc29b06e5) (w 0x19200ec031003a 0xe24268408f8bfe 0x13e45ae40f98a46 0x13844a980cd025f)))) (q (q (q (w 0x1cdc2c2841501f2 0x2f043a9875914e6 0x246c4ab87f100a2 0x20d418e85f7129a) (w 0x185c29c801d0db6 0xf5411f803112ba 0x23c4ab41c380d2 0x70c2f885d1063a)) (q (w 0x14e2047c23f066a 0x246a0e1c94d050a 0x3af404781c3063a 0xc7464a891a8387) (w 0x23c0e189570ce6 0x23e034803112ba 0x23e0478335022d 0xbc20a855908d1))) (q (q (w 0x3ec27c869304ae 0x254c0fd80850866 0x18400e88850aba 0x2534018895d0ae6) (w 0x2404193891b05aa 0x70e19e80e7011e 0x3343df87a91265 0x74018895d09c2)) (q (w 0x29a0fdc08f1202 0x158c13383670362 0x10bc24887ab0aca 0x95436d84d103f6) (w 0x15740f886c50d26 0x257400e81c3149e 0x240416a85730062 0x15f44a98cf50426))))) (q (q (q (q (w 0xcf44a685b9110a 0x6c6193891b011e 0xc44ae86db010d 0x70e0478901003a) (w 0x19ac4f4852903b9 0x2ac0c2818d0196 0x35c14480af0ee2 0x1b140d881ad004a)) (q (w 0x13e467a82210386 0x22144a9843301f6 0xc9c48d82d5067a 0x19d4030894b109e) (w 0x15cc2dc808f1202 0x2534018895d0c22 0x6c42f38eec8363 0x6c6018895d0afa))) (q (q (w 0xd641b0814d0ac5 0x35c27082a708b6 0xa6c442852306f2 0x11bc3f28933019a) (w 0x361c2b882e91236 0x3bb436d808713ea 0x79c0d885b9003a 0x231c4fe87e70eea)) (q (w 0x2574308808f1202 0xc44ae86c50062 0x5342f98eec829b 0x536018895d0362) (w 0xc44ae86db09a1 0x9c26884e08363 0x4740a682a483bb 0x255c00e8e7e83e3)))) (q (q (q (w 0xa6c1bc41fb829a 0x293a117c6370c76 0x3af44a642558a6e 0xba43b886ff038a) (w 0x77c0a68957110a 0xc43bb81fb118e 0x7c40478901019a 0xf545b3891b0652)) (q (w 0x7c40fd88c70b8a 0x23c480803112ba 0x7ee0188d5483e3 0x2d9a12bc46f1109) (w 0xca4463891b07aa 0x2404018895d067a 0xc040704285811e 0xa14070428d910a))) (q (q (w 0x5344ab8eed0b6e 0x1344146803112ba 0x17bc463808f1202 0x255c77685ed129a) (w 0xc44ae86db029a 0x200c188837a81c3 0x1d6c3e881c50a82 0x114c3d387b10f86)) (q (w 0x221419f805109f2 0x231c2db808f1202 0x163c20a86c50bde 0x138421680071462) (w 0x3844a98433003a 0x3bb42f6894d03e2 0x5344ab803112ba 0x9b4155823c838b)))))) (q (q (q (q (q (w 0x71414283291006 0x163c518858b000e 0x17bc07084e1085a 0xc44ae8eed0b6e) (w 0x7c40a68957003a 0x10cc27c845281c3 0x7160188d36829b 0xd620a5c1e70295)) (q (w 0xb425680c90182 0x109c217802901ce 0x318c3bb817b04de 0x240401883631a0a) (w 0x20d2060c477011e 0x9448d40c981c2 0x231c19e8327110a 0x20a43ba87e319c6))) (q (q (w 0x23c4808675105a 0x7c6018895d0c22 0xde41a0829b0471 0x1b141aa83bd11ae) (w 0x32421780050473 0x38400e803112ba 0x178c463426d88ee 0x10ec2e784a119c6)) (q (w 0x3840478901129a 0x9be018895d0c22 0x7143f18355106a 0x24cc34b86a31052) (w 0x19d426a80c104da 0x1054070808f1202 0xc44ae89570c22 0x9240288256838b)))) (q (q (q (w 0x23c48081e70b9e 0x1dd43ad88c713ea 0x16bc3f385e30426 0x23c480826f0942) (w 0x95e21d894d01c2 0x32412b86c506a9 0x255c0e285230182 0x38420a803112ba)) (q (w 0x1914430886a8183 0x178440380070876 0x18044cd41c581c2 0x3842f081c504af) (w 0x306060842d084a 0x2b0c67141c59462 0x235c463426d83ce 0x19d400e826d04df))) (q (q (w 0xc44ae861101c2 0xb5c4a689570b9e 0x98a142c08f1202 0x246c23780070536) (w 0x1b1416a856506ce 0x19d400e826d0db6 0x1844070808f1202 0x24cc137803112ba)) (q (w 0x173c070801d050a 0x952142c94d12ae 0xc46828c630eee 0x1244142808f1202) (w 0x7160e28415085e 0x3040e2842b182d 0x71424c8c16838b 0x30606087390182))))) (q (q (q (q (w 0x13820e2c0e7000d 0x6c6060801d0362 0x1c1c3ba857f0ae1 0x1a8c411882d03e2) (w 0x19d403086110b9e 0x148c0e180c9129a 0x1a5c060801d09c2 0x240416b803112ba)) (q (w 0x10c414c41f1811e 0x7c44ab82558bc2 0x324060843b01c2 0x305c36d852c83e3) (w 0x1384018895d03e2 0x305a0f8c0c1003a 0x7ec270852d0472 0x140d881f11266))) (q (q (w 0x7407080c90182 0xef2002c03112ba 0x52c362891b046a 0x305c12a89570c22) (w 0x2404018895d0a5a 0x138429181c3011e 0x1c43988c70be2 0x30400e843b000a)) (q (w 0x257436d80c901c2 0x79c13740058062 0x23c480801d04a2 0x257430880cd0386) (w 0x2744ab85cf0062 0x3040708005023a 0xf120d8c0c9129a 0x16ac07d89e70426)))) (q (q (q (w 0xc9c2f188851236 0x23c4808675067a 0x70c070803112ba 0x10ec4a98005019a) (w 0x58425841f18192 0x2cfc08982b10582 0x2f9c27c82fd0492 0x254c442833f00a2)) (q (w 0x311437f87730e6e 0x19a4064894d0b9e 0xba43b889e91b62 0x184433a80cd0386) (w 0x231c0f3803112ba 0x255c047890103e2 0x384002811d013a 0x110c0a041138182))) (q (q (w 0x23ac2a080ff09da 0x46c23785270ace 0x3114305811303ba 0x1dc43e189e919c6) (w 0x79c36d82e90ed6 0x148c4a981f1118e 0x255c30885cf0362 0x14066811d013a)) (q (w 0x304064894d0386 0x2404030867501c2 0xc44ae801d011e 0x2a7c13e4005909e) (w 0x1c941ea820d003b 0x155452782351e3e 0x25344d9850b0c12 0x1a3c370895d09ee))))))))) (q (q (q (q (q (q (q (q (w 0x27443b388150daa 0xb9411f82e90ee2 0x256c2ed867100c2 0x19044a64031800a) (w 0xfa4513408f92ae 0x24cc4ab8b910f3e 0x20743ba82ed05ae 0x23e04784f70d1e)) (q (w 0x23a060c0051d99 0xc40e881e703be 0x256c2ed867100c2 0x72018c953000a) (w 0x84c2708e2f16e2 0x2f9420a83d5041a 0x7ac4ab8ce31e3e 0x142c4d988b30c12))) (q (q (w 0x20544ae868f09de 0x1b8437f876713d2 0x279c3b889d10daa 0xb9411f80311236) (w 0x256c2ed867100c2 0x18041bc401d800a 0x24cc48d8c170536 0xb5c16a89b31502)) (q (w 0x85c30a86cb04da 0x138420a872512ae 0x256c2ed86710a16 0x143400e80cd000a) (w 0x1b84002895b1722 0x33ea00ec00512b6 0x741a44031800a 0x7611f800505ca)))) (q (q (q (w 0xdaa040c0810115 0xdb429d408f8746 0x18344e140c9928a 0x44e15e837881c3) (w 0x29a08dc2bd06f5 0x24ba08ec2f105b6 0x39aa0b0c8db00be 0x2dca0d8c7790fd6)) (q (w 0xb341bc41c383da 0x7ee1b3837283e3 0x9c200ec01d118d 0xa4a11cc9d70fc6) (w 0x2de1e880b70836 0xc12128c0290959 0xb4212ac0e9075a 0x9440ee426f8a16))) (q (q (w 0x9c674784ac84a3 0x26e446d850512fd 0xd8404c876c850b 0x9a61348358851b) (w 0x27ea14cc0610d1d 0x396c4dc86ff1032 0x2f02152c1d10412 0xac602889fb14fa)) (q (w 0x1c0c3bf826b1241 0x150427387cb04d7 0xe34054856b128e 0xbc2cd806d0176) (w 0x165c58b852d092a 0x1b844d380fb113e 0x424277823f12da 0xac44dc80510882))))) (q (q (q (q (w 0x245415280eb0016 0xa9615b867f0602 0x164c31183551335 0xd5415185ae859b) (w 0x26dc2e7897c8547 0xae41b442ed9c06 0xd9c05141498292 0xcce1b3837a85df)) (q (w 0xefc1bc433f8146 0x9a61a082688693 0x1a41a0c6e3136d 0xe7641a897886c3) (w 0x1b744dc83a706d5 0xc7475889408753 0xcd44dc88930732 0x26dc15c86e70dba))) (q (q (w 0xd861b083a90dc6 0xc1bc82f10aa1 0x22e58f808a8753 0x255a1d6c6db1371) (w 0x13821d8c361065e 0xc2a1dcc4510b12 0x13ec07d868f13f2 0xb1c1bc43c58cfe)) (q (w 0x26da1e5c0a7078f 0xf861d883df8daa 0x22cc1d886e1136d 0x255c1f089b9074a) (w 0xce446a436186c2 0xd8448788430602 0xde431b82588763 0x2a4c2db840111aa)))) (q (q (q (w 0x20d41b0890f0d26 0xf8628783231252 0x26cc1d889790da2 0x37d435483a31086) (w 0x26dc19d8893136e 0x4621d8c9b30dc2 0x5141f1c3b11086 0xdea1f2c361121e)) (q (w 0x87440043e98586 0xfb608e840c87d7 0x16ba1f7c9090aed 0x84c10e863708b2) (w 0x12dc15b82af0caa 0xd9430481b70ac6 0x2b5427783b10d4a 0x176c5b883e505ae))) (q (q (w 0x25040cc87710e86 0xd8448783ef0726 0x1b841f1857711aa 0x18dc08942af8aee) (w 0x12dc15b86cb0caa 0x1a9430481b70ac6 0xb5c56a84ef0762 0x1d0c2ed8b7107ca)) (q (w 0xe4c4a081990ee2 0x23541b0890f07de 0xabc49483e30aee 0x12a2157c5770dc2) (w 0x25e451e83e110a2 0x2bd41d189410602 0x243c5b8850b1166 0xadc157889306c2)))))) (q (q (q (q (q (w 0xec646a83e3136e 0xec41f0c3231251 0xfac41a43b1936e 0x13643b889790dfe) (w 0xfae1b0890f05c2 0xdae46a889306d6 0xbfe46a885105fd 0xbfc1b583eb0745)) (q (w 0xf8c4db82af1126 0x26dc1f083b111aa 0xb5c348815485ff 0xf9445983931282) (w 0x243c157889307c6 0x5561b082ff11aa 0x1dd44a082e10a55 0x305456a881d05ae))) (q (q (w 0xd942ed81550a02 0x2dc4157889305fe 0x18446a83e507c6 0xde20aac361121e) (w 0xce44db42af8586 0xb1c0d442ff82aa 0xec619b815486d7 0x18470185d70035)) (q (w 0xdea00dc361121e 0xefc1e6818d0aae 0xcc07d8b2d1d9e 0x1f0c06b82d709f6) (w 0x13f43b589f118a6 0x6c22089a100c2 0x25041b08365121e 0x6c18f89288037)))) (q (q (q (w 0xbfc0aa83b11126 0xe4c1d1854506c6 0x6e17f86cb1166 0x6e00d86e105fd) (w 0xce00d803b12ad 0x126c24a839509c1 0x200451d849c8077 0xd3451e83bd0426)) (q (w 0x127c3008379077e 0x1b4c28589b30076 0x16dc49482d50a12 0x1fc19488d516e2) (w 0x4c44989b7067a 0xcc34f8361121e 0x255c371801b12ae 0x125423540338036))) (q (q (w 0x255c373803280ff 0xd9c21f401b8036 0xb0c019c37b081a 0x255c0d986c502ab) (w 0xbfe1cd801b1372 0x12b40bd8085000d 0x68c1cd84d1004e 0xbfc0098893010b)) (q (w 0x2020bdc361121e 0x472040c4d10266 0x26e40bf80810d8a 0x13442b382a90036) (w 0xd9a0bfc4a70366 0x5fc206843f0d8a 0x6cc25384d10ace 0x5fe00d89b90552))))) (q (q (q (q (w 0x116c0148b1f02ad 0x7742b385630d26 0x68c28484d1004e 0x5fc4ab80131126) (w 0x26dc1b0890f02f6 0x1434013825082f7 0x1b544dc417f89a2 0x1b6c0bd82518036)) (q (w 0xeb20bdc01b1372 0x9444db42ff8036 0x26e21a6c33b04a3 0xd964ab801b0dba) (w 0xe441ac434d869a 0x2d9c1ce43958586 0x249c15b85b717ce 0x17643b886ff16e2))) (q (q (w 0x6c5f889b911aa 0x26e41ef8361121e 0xce4128439b8036 0xd84487801312ae) (w 0xbfc449817b0736 0xd020bdc929069a 0x255c00988930652 0xbfe0bd8361121e)) (q (w 0x26e417f832307bd 0x5520bdc17b0036 0xbfe1c782af06d6 0xd0641a83810805) (w 0x25e4028812f1341 0x1dcc39b80d711aa 0x24a40bd89b9004a 0xd84487801b17e2)))) (q (q (q (w 0x943b589f10682 0x2fc44dc833b1126 0x5ec1b0890f0036 0xf7c494836511aa) (w 0xd94191801b1372 0x6e00d89b907be 0x243c009833d1125 0xce44ab417b86c2)) (q (w 0x6e128801b02f6 0x55a0bdc3670235 0x214099845b0052 0x159c2b1869306ce) (w 0x68c268802703ba 0x362442940298a12 0x1b7400240858036 0xd0636a82518ad2))) (q (q (w 0x256a099c13302ad 0xb444e1434d800a 0xa61a084d10052 0xeac168c3a70d55) (w 0xd8629d83351386 0x15b41b2c329125d 0x174400d436b8eea 0xdac30a8c9a8703)) (q (w 0x9b21b5c1e31386 0x14ac304894505ae 0x77420a836b1366 0x19dc01483810a1a) (w 0xd041b0800f0036 0x16d478b436b869a 0x127c3008d9906f2 0x1a9c461839f092a))))))) (q (q (q (q (q (q (w 0xca434985630d56 0x236c46c83ab0a12 0xd34014836106d6 0xa61a081a30036) (w 0xa4371822b12b9 0x334256422b8682 0xa41a0848686c3 0x24043ba83c88683)) (q (w 0x10542c286e30fce 0x185428681dd1166 0x17541a083ab05a2 0x6c11581e30052) (w 0x8ac37188c68457 0x4c3dd40298052 0x8ae1a682550a76 0xb441a0c0130a75))) (q (q (w 0x8ac1b5c3ab02ca 0x1b54115c029069a 0x3114147439b92ba 0x19f42ea866f0a8e) (w 0xe6e137839a873b 0x4c1cfc1651131 0x9bc12a86d9122a 0x8ae014822b0736)) (q (w 0x1d6c5f38e4f17a9 0x24bc20a85850fce 0x1854074831d09c2 0x1a4c00983810a76) (w 0x270c1cf84d1094e 0xd34159836b04a2 0x6c11581e30052 0x15a137c6d504a3)))) (q (q (q (w 0x25741d582d10c2a 0x8ac014888504de 0x8ae00d82510baa 0x942137c0130c91) (w 0x236a115c22b0dc6 0x107c46c86d91166 0x21ec00988c1062a 0xa6014822b118e)) (q (w 0x8ae053834703e1 0x6ec5f0882b0ca9 0x8bc25a84f707aa 0x246c3ba89531e3e) (w 0xb5c16a87e7032a 0x1ffc3b28d8713fa 0xd8c11c801d0fc2 0x213c4d988b30c12))) (q (q (w 0xd342ea866f1296 0x3044ae890103ce 0x9462b988f0845f 0x398a168c3af0481) (w 0x27fc3cc86ed0d3a 0x13dc029890d0e12 0xefc039807704be 0x9fc13e824d0d1e)) (q (w 0x1d6c40a837917c2 0x17f430081750ed2 0x37443ef87e714e6 0x1054540867d0b0a) (w 0x213c084802312a6 0xd342ea866f1296 0xb4430a83d503c6 0xa441b1850b1366))))) (q (q (q (q (w 0x1e6c2a440779166 0x311412e841d051e 0x78463985850912 0x1d6c5398be104fa) (w 0x207440a87c30ed2 0x13ec158868f1026 0x213c4a987110cfa 0x175433780051296)) (q (w 0x6c30a81e3069a 0xd8c148807702ca 0x257416883d51166 0x6c014822f0182) (w 0x8be386805280ef 0x69c05384c305a5 0x69e28b82c706aa 0x15340a0844709d9))) (q (q (w 0x3fc3eb8723024e 0x86448386f901a6 0x79c0308ad1048e 0x1da093c7c305aa) (w 0x34c39141418dba 0x269c0de8126851f 0x25b451e897f0506 0x27c401a82d51386)) (q (w 0x1dc437f82fd0ed6 0x54c093c00f13ea 0x79c33b819d057e 0x142c09341bd8ba2) (w 0x67415f850d09c2 0x1854136841503ce 0x174400782d5037a 0x38c4f941278cee)))) (q (q (q (w 0x185413e825b024e 0x91c10981bd041a 0x27d43b886ff0ece 0x79c00782bf0ba2) (w 0x270a093c01b0a76 0xefc6d0419d86ca 0x18043ba837905d2 0x2a046718dd10fce)) (q (w 0x142c28684e1082a 0x1d940a9827f0f22 0x18240f385d10472 0x6f600782bf1366) (w 0x1bfc123821313e5 0x33407188310ee2 0x3324106825b037a 0x182411c876502a6))) (q (q (w 0x79c093819d1366 0x504014853b001e 0x1dc15f801b0ba2 0x47c189810681c7) (w 0xefc02183ff0306 0xc1bc824d06ce 0x1f9c30087930eb6 0x105454085851ba2)) (q (w 0x185428589b30046 0x3c44e181e306fe 0xafc071833501ca 0x1dc014801b0ba2) (w 0x1da011c1410a1a 0x8e01180e38dc6 0x1b74072c26f073d 0x1ce429684e0820f)))))) (q (q (q (q (q (w 0x1e42093c4511ba2 0x32941ff8a3d1ace 0x67630a82b303c6 0x20d20dec4f91965) (w 0x3ec0de897f0bea 0xefc1bc8637134e 0x78c1cc892f033a 0x150c4ba419d8566)) (q (w 0x63c00d83c106d2 0x150a106c2b3073e 0x6c106891f0692 0xfd2123c39f031e) (w 0xc09f82f506ce 0x24bc28588b306f2 0x6741238835101e 0x6c1cf818f06fe))) (q (q (w 0xbdc54084e0827f 0x24bc4d988b3093e 0x28f41aa820d1306 0xbdc093420d894e) (w 0x24bc4d988b30c02 0x4fc106880f0bce 0x129c349819d128a 0xe7c145837f031e)) (q (w 0x8c00d81070282 0x25ca093c0770052 0xacc4e1892d0732 0x5041cf828b024e) (w 0x1dc0118029020e 0x1a445b89c2824f 0x222c0678274827f 0x974130893b121a)))) (q (q (q (w 0x12242c281e104be 0x1d8c539875504fa 0x29c3c787910152 0xefc16583ff0a86) (w 0x78c0c781f106f2 0x18542e8837f0566 0x9f412f888a833b 0x2b9c3b180d517c2)) (q (w 0x13e40de87530786 0x78c0c786f30a86 0x35630a837f0566 0xee41b3829f04c5) (w 0x3544be84510b96 0x674300849f1502 0x21b44b5801b134a 0xe644a2850b063a))) (q (q (w 0x6744d240d59366 0x33820c7c86d12d6 0x244405082ab055a 0xc7400d80d5031e) (w 0x270c1cc89451366 0x49c09f839f063a 0x1dc0118141020e 0x4344d340238052)) (q (w 0x8a03bc2dd0053 0x37bc4d9402381c6 0x8c46386dd11b6 0x1aa4052884c8143) (w 0x35601186c6814b 0xde41de89f10fe9 0x15b43008a3d0ed6 0xec461849f1b32))))) (q (q (q (q (w 0x21ec46c850d0652 0xc5446080130dc6 0x236c28589b31166 0x8c46380a101aa) (w 0x85c4ae40238036 0x6fc3e240a18182 0x163448040d58f96 0x68c0bf83630662)) (q (w 0x38e4a6834d0036 0x13dc071881714a9 0x6c4a685d312a6 0x246c050834d0046) (w 0x23405c856281c7 0x47c2108bb902ae 0x68c01381dd0aaa 0x18e031850d09a2))) (q (q (w 0x293c2ae822d0105 0x26cc2aa803b093e 0x1434060895d0a16 0x18c48d82d50706) (w 0x8c52a80a101c6 0x18e01183250036 0xb12041c0c112b9 0xb7408683bf0776)) (q (w 0x15c4a988130522 0x19bc4a685d713f6 0x19fc03188850142 0x26cc30488b31236) (w 0xd3400d80830b9a 0x13ec33f8c208173 0x246c4a980fb069a 0x18042e540c1910a)))) (q (q (q (w 0xefc3e180c106e6 0xb74347810d1026 0x15c4a9829109f6 0x246c33f88850cde) (w 0x26cc30488b30a16 0x2e4228834d0b9a 0x18c050801b0106 0x221418c80568173)) (q (w 0xd3400d85cd0c12 0x28401180831366 0x69a02bc0b900c6 0x18e1bd837906ce) (w 0x20e011833d178d 0x15c00986dd073d 0x1b7409f40a18106 0x28602b80a10a76))) (q (q (w 0x2e644b83271101 0x2f1c2ae84a711ad 0x3822007c00f05aa 0x3c29d823f022e) (w 0x15c050801b0106 0x45c0bb400f8046 0x3c05c80130a76 0x15c011823f0106)) (q (w 0x55c58f8566801f 0x142c0d180270a56 0x125411240838a1a 0xef42d7849f058e) (w 0x105427089ed045a 0x6c21d82ed0b0a 0xcf40a989b30c12 0x3c285850d0046)))))))) (q (q (q (q (q (w 0x233c17981a68143 0x15542de806314ce 0x1bc04181350142 0x1dc43b389e904fe) (w 0x14ec0f6856d1b32 0x26cc304850b0036 0x54c15c88b306c6 0x8c007833d00ae)) (q (w 0x2512031c0230662 0x4c29d81490732 0x8fc031816506d6 0x15c00781530046) (w 0x45c1a0816480c7 0x3c0318177067a 0x1b8c02b8023047e 0x3c444b400f80ae))) (q (q (w 0xd9c2b3402380d2 0x270a02bc40d087e 0x2041f640638af2 0x5542b38367087e) (w 0x6cc15484d1094e 0x1a6a040c00f00df 0x7742b1815908ba 0x6cc286802702fe)) (q (w 0x2041a284d1001e 0x20600782a904aa 0x1034041c17b087d 0x6cc1548081057a) (w 0xe544a240a1801e 0x27a42ba81888173 0x113422287c30e92 0x1dac3b987711112)))) (q (q (q (w 0x724605883504da 0xadc64a83850bb2 0x2264443888f0c2a 0x7b433b806110f6) (w 0x4741e540c185aa 0x10ec1518dd1098a 0xe1430d8d87106a 0x159c1b385630646)) (q (w 0x38e0d984d1094e 0x25fc5f384f91c49 0xadc64a80fb106a 0x19dc03080e3134e) (w 0x129c2b3854103da 0x3c616a81b309a2 0x1dac42b87c30b61 0xe14598855d01f6))) (q (q (w 0x30407888db11a2 0x6c0f6806105aa 0x16dc05083dd0676 0x129c2b38541124e) (w 0x30600781b309a2 0x3bcc3b28e590729 0x186c07182b70472 0x304461892f070a)) (q (w 0xc8c49383dd0b6e 0x6c05081ed001e 0x10542e88ce28183 0x38e44b850d03ba) (w 0x27a407181090689 0x19dc17e85d90ee2 0x6c30d853b11b2 0xb6420e826c81c7))))) (q (q (q (w 0x123403c87130f36 0x12c028804504fe 0x70c11c8c0b0eca 0x7b433b85d1056e) (w 0x3c644b861b070a 0x270c071892d0642 0x30446c896b10da 0x284007801b0a76)) (q (w 0x10ec43582fa8183 0xb404640e38bf6 0x138426384c105f6 0x38a016c4510ac6) (w 0x225c016897d028e 0xcbc46c89c3125a 0x3a418b832d095a 0x28426880c106fa))) (w 0xb6007801b0366 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,427415755685924351888863206407067406483460),(1,15973728382),(2,16711680064),(3,1327236),(4,11363757329598631878676),(6,2804112281281264459785),(7,125357211500640),(8,136904566120501),(9,4362510361),(10,12080586871),(11,16711581748),(12,76467251603519573124653077),(13,1867876),(14,7084306385121254539317),(16,1117018609723187241),(17,99513855737880),(18,93091900318792670742028313),(19,10268876828),(20,5111474265824249877518965256110105),(22,76170739107693264246669340),(24,12885696576),(25,58337681405918566641565740),(26,170436516552711),(28,9187469454987541061728),(29,8744747601617363345504),(30,7647082507748774394149356341403689),(31,1071978769655718014),(32,11363433064927097757716),(35,287228385538451353318900080665),(41,9740205143287027277828),(42,999917878492004448),(43,4462664961238020183465718346154028),(44,93091568020693064557502484),(45,905311496300576901),(47,544996034964021289),(48,974901),(49,1135013217291927606),(50,9187509983536232071320),(51,1134975283939188761),(52,16711589932),(53,900812294652502148),(54,900812294652559497),(55,9187347812711114571804),(59,5111474265824249877518965524586521),(61,10920927395333613625352),(62,79724056453148),(63,71637415074307212777652360),(64,68915487089550706308644892),(65,7121267468498931286060),(66,125357748715625),(67,9298131896228685258805),(68,74957828498595596609069081),(69,67405731857687003958181916),(71,16980123676),(72,972891882479943776),(73,8634121180370836201608),(74,1823983139865886726),(75,25942836127355588952794822908137608699918113996806),(77,1071982617543622758),(78,1121522214451314790),(79,14027391117),(81,106114751733918),(82,9334899270392398315560),(83,11678236816),(85,37783211994021603576291348),(86,3800484172986658955305),(87,11510618956992403515073220961614881971340952412166),(88,881502772946418230415463882788),(89,6653323627855065977747230737743889),(90,126940162754778232313184264),(91,234974297260150668012528830949812091011995997386702854),(92,7121208893665825996828),(94,2353026927207922285613233324851212),(95,98966247776308),(97,8117540282665146777696),(98,138555109671036),(100,837768494790975533),(101,292180448849430019954954149907),(106,6957153728786471670896554362044436),(110,16980082815),(111,139096274452508),(112,9298276008119836844077),(114,810731504132685889),(115,10000310300),(116,12147925020),(118,107598382910851808959569965),(120,337585365853089205750952231368479928975366),(123,75259432755183651978944535),(124,1032508790527695305848186576937),(129,1324114368425951271),(130,12215058583),(133,240186663971797407479105822745),(137,130854837215358),(138,126035128912324906508050487),(139,136901345607720),(140,139104127631404),(141,122058744193150),(142,106115691053182),(148,28683330122368432716989370272080975888956438888477),(150,257522055577684927996519170056),(151,84628017435285878737109000),(152,124825944829288245168136242),(153,66497782988262836293173276),(155,990910678767673506),(156,11364032074464669016093),(157,7707625171273973735461717765480469),(158,76169706153089825214619689),(162,139092314988589),(165,2535568626940742411780187251712041),(166,812120101642940573180854738952),(167,3122236371975499292792537209709832342381592580),(168,16980484140),(170,58337607614438672175988780),(172,8117414157133414563868),(173,9298010295745848385565),(174,93091752492637402220044329),(175,13872496542763081867289),(176,76169042007237383523516519),(178,139098422247448),(179,16711737446),(182,1396168114978594847),(183,103366240075804),(184,126940679326662691903455254),(185,84629271813875194875027476),(186,3383611),(187,136347495350312),(188,470474041341872926701439352935),(190,14966546529),(195,16980123692),(196,31243254980791500466034391425224895981476261675036),(197,125906229305388),(201,108202698242185890940477463),(202,837725059920863261),(203,7121298999745919041580),(204,11363739317399145783337),(205,138546787590249),(207,46524927181690797536570286659917234196),(208,237703832053155936910694285318),(210,13134626771566013620269),(212,106114550341728),(213,138555109138552),(214,37781219506949420203843606),(215,3911115109379162546180),(216,1030001779834501696856999256102),(217,106113677393948),(218,7121280937511807680541),(219,106113677860960),(220,106113677795424),(221,11068393250537116868637),(224,88859811120687601754103842),(225,2535588435190407518493646237638701),(226,10872856604),(227,562205626884212886227178048445708845260835),(228,37782769240638636752740393),(229,139101174456416),(230,1814552551650929006536694997817559473934467972803221045252),(233,15237474508084322050083),(235,3813598950869927821145381151631230798013906966),(236,9150648035978360823976),(237,1135013219238117428),(238,972885281919991836),(240,10920940890739064381445),(242,103366240075797),(245,76473007564206094699462711),(250,12148056108),(251,125905155678252),(253,1071961175590158432),(254,125905424130092),(257,103366240804908),(258,125906229436460),(259,125905155432492),(261,250090184765695795595082702873),(263,13872496542763081982025),(264,869298094726373530),(273,8227792856207959187529),(275,10847144912193109418018),(276,11437373172956055117849),(277,1058446528350388350),(278,92919941062758),(279,14942186972073120833540),(280,125906363687014),(281,96218475946086),(282,100616522457190),(283,100617059360870),(284,127243427479589532511674404),(285,139101173710892),(286,819750800968704103),(288,1139516271457992748),(290,762646024316035913088378568724),(293,93093929478680465532755993),(295,1135043460841013357),(296,1022576255735541139812242645047),(297,12885942397),(299,1067482319873966182),(300,626430909175828489734594076713),(305,7010586996362240524390),(307,96218744381484),(308,846779546027933740),(309,324019846545638386729469533240335502350885429773926404),(310,2353026940507877269878270799003689),(312,564567156804106473091441524764),(313,52174774864004437486456014873999548422),(315,1053937981793255469),(316,1053944579064422445),(317,70729171052466017311842349),(320,9924807708507631837218),(322,1134975282529763368),(323,65289410742128094764662880),(324,309511609399357786510797807641),(326,855786744947286045),(327,124823546455278201533022227),(329,3501383071578177821898116451357111458084290566),(330,1139516819871432732),(331,1396207697397194774),(332,13872496542763149099061),(333,105015911309438),(334,14456693229382109350876470473903882244),(336,125907571597356),(337,71335294218790557849731174),(338,188590164136326050060052853193128442502561742180294681),(339,16040419431),(340,106115556016156),(343,130854837248126),(344,299617156545311750139668668441),(346,89464347776934416151158801),(350,106115691372670),(353,106115691405438),(354,124825944730198607065964569),(355,131403384602726),(356,106114751733804),(358,5111741693516979708611948150833197),(359,93091568025197764837482537),(365,106115691307134),(367,11437512780695071825939),(368,11363433064927097757721),(369,1924905698787624871766354893517496589961598047575550771204),(371,16711630906),(372,1387141674136010772),(374,136354744303721),(375,8228117148920664014944),(376,106115691176062),(383,7121285454858283647020),(384,2693463350283608498201),(386,103366240927788),(388,1121502421361950744),(390,136351522463861),(391,2109625644049131916409294293352470),(409,104464275980384),(415,7121298993699208806496),(417,1032479775680835256241600561188),(419,131407411535998),(420,15972941887),(422,12885884992),(426,131407411134566),(427,11400551756698472751126),(431,180757381578517295911741366292),(432,8117414157132474056725),(435,122606217838688),(441,130856783429758),(444,15973466238),(445,14899724414),(446,106115557138460),(452,1032479775533247787902085439517),(455,106115557187628),(456,106115557187612),(459,103916399665180),(462,266422067386418388033721402262338642296276153452929028),(463,83571205996568),(464,106115557138476),(465,139101174472732),(468,130854836748385),(473,9298023808194400591901),(474,8117540282662395191392),(475,10920940888539839799313),(478,1058455874735947878),(482,299616552193145461510748028953),(483,104465349722214),(485,855770800283697254),(489,14462819345579271913478),(493,62870636657588969543925896),(499,842273747377504358),(500,122058744225918),(510,13134550210373220933668),(513,11437445226701668032534),(515,1117020814115668071),(520,138549740429352),(521,30529029805961730265759748),(527,136901345738792),(539,179227241021511),(540,762647535879179331189986467865),(541,1638599),(542,128106528039079),(543,106114751643692),(548,93094151118840774288384036),(552,14564270176),(554,869298640253304876),(555,1067481769849790509),(559,136352327786616),(560,402911604447023141743598675672598952747031),(561,130307497500716),(563,15369281580),(566,810731505810702365),(569,1824016129241743426),(570,2048741264040418498981349084528648),(572,1139547057784029212),(573,1117018613817319544),(574,5111617881073980528044867295027248),(579,138551351017593),(580,7221280614359363798183568682098724),(581,13134550210374026240036),(583,130567973429475023482552332),(590,1396149973036736550),(591,1067481769849749549),(592,130857454583910),(595,16711884896),(597,900812292571865128),(599,129757741097004),(600,30829600855720030204313616),(602,8052879218775196961843489800429574),(607,3542139693309100163076),(608,114912724066400),(610,114912723607648),(611,114912455172192),(612,125907571646627),(613,11585127268431583174698),(614,1891570674280390701),(616,14831845404),(620,29319144589005041095122969),(621,100067638714487),(623,127558718529717),(625,130307900350508),(633,11363649242107526488089),(638,93095700663360112709312537),(645,16980353120),(646,14563876960),(650,136903761928288),(651,119310501748832),(653,107603696131628227092611108),(655,6004217218868554824317546430570504),(656,15237560095721850101786),(662,14832738400),(664,139103053652064),(666,1053963817161850908),(667,102815276302364),(669,12080578612),(674,139101174472748),(679,122610378874976),(687,5111783772596654653243201847623725),(688,122609573568608),(689,990910679237263456),(691,999920078052130912),(692,136352327770232),(693,999920077515260000),(695,1387164214527172653),(696,1387177408666705956),(700,1135044008248049718),(706,13134568226422339960868),(708,12148031637),(716,544758906659393423114151034976),(717,125906699329684),(722,38083487868849825580826630),(724,131407277252710),(725,127556637737062),(726,130857454321766),(727,130855172620390),(728,103367511432038388519346198),(729,128108474212454),(733,337592179465092613523687591019678710628396),(734,128106594902118),(735,128656887849056),(747,109959283679257),(748,93091900318792670742159401),(752,136904835899494),(754,128108473950310),(764,76471679385074708387373106),(767,567037293857808733551518220390),(773,13134604256868827963428),(780,129207985283116),(785,1135037413930401837),(787,846779546565206060),(788,1139540462862344236),(789,881488572200130949032610013229),(791,767592949359915552953386549270),(794,11363649243207575085076),(796,13208400240362920927302),(799,12618104419557713666070),(800,125907571605606),(802,1062975417483550822),(803,1031434826929086567),(809,125905088454700),(811,1333105624627855377),(812,89464311009554755215458329),(814,234973840362473506795293080311229455800009819852685316),(819,37178453918299658996064292),(822,139098421903384),(832,16980418748),(833,139100503080984),(835,138548666638360),(856,819747498070695971),(884,125907840032812),(886,14499438098204019703812),(888,14647012050793696116740),(893,127558718095404),(894,765084727195193116863389728804),(895,3481897),(896,3514653),(897,3547417),(901,3252489),(903,33249260523578037876727849),(907,1765436344710070278),(908,15384809751750262292499),(912,15532383704339938705427),(913,15237235799160585879571),(914,16980418656),(915,15938536383718563266610),(916,3481929),(917,3481959),(923,3514649),(925,16710533164),(931,15906676780),(932,3514697),(934,1328587180855132166),(938,3449129),(939,2531625),(941,3547433),(942,3219755),(945,3416365),(947,3481901),(950,10604470301),(951,11437512782895236112425),(954,3547445),(955,1135012663307706413),(959,3547447),(960,3800484171886946000925),(961,3416379),(972,1769972933713297474),(977,3800484175185682210836),(982,1135037413930541101),(983,13355991172),(986,125907571744870),(990,1058473471150161964),(993,3383639),(1000,12618036868861905264713),(1001,311992929976338370547667189790),(1005,37782769249625495042367529),(1006,15369412773),(1009,3449189),(1012,3383655),(1014,3449191),(1015,693274532771876569179268227080),(1020,262470491963644309505084358662),(1022,76169706153098623186862183),(1024,10920940895137379459110),(1025,1058437182904361004),(1027,1121526064956604518),(1029,138549337817212),(1032,99135717629535929439035400),(1035,299612925305010656780795355165),(1039,1396149973036736534),(1040,4464566977782614499373),(1042,3416445),(1047,3383679),(1050,16711753830),(1052,1026913082406707240),(1054,855784545454309478),(1055,1121522214786998420),(1057,139103993077804),(1060,1031433177661751398),(1061,119988322805682997972582406),(1067,1121524407165583400),(1069,139103590490214),(1074,881473760460799972890502774820),(1076,14610105065593773359110),(1077,8560181062994285076582),(1083,6287802012729674287392267459231748),(1087,1139541010066882604),(1093,215421515808933400127878594564),(1098,1135006066237988909),(1103,76170960743384612085202989),(1110,8117504251668567629920),(1113,16980082784),(1126,163424709428498568361369796612),(1129,139101174407264),(1131,136903694557286),(1141,262473817026188621641226010630),(1158,2150123604822501335320604474130436),(1168,421969742433686649593598532539770254524420),(1169,262470491963644311155090112518),(1171,16712007776),(1178,124828453883730841331204163),(1181,22972247214591635689095172),(1186,12483231802),(1196,1062975417483559014),(1218,1139516821349032106),(1219,105564391596072),(1222,29319144665570633075466265),(1224,1139516821349032090),(1230,855787295844008087),(1237,139104060285024),(1241,16980476000),(1242,125907571646617),(1246,129757741654118),(1255,1396146124611698710),(1256,3416373),(1258,1387177408666705940),(1259,3449141),(1260,139104060186805),(1261,89464348029135995418124293),(1267,11363716799950899027988),(1268,3481957),(1269,2924853),(1270,1116981778298609784),(1272,3383607),(1274,11363649245956488470569),(1278,13134568225872584024105),(1279,11585001168741595570202),(1280,93091568209848098338783273),(1282,11363649245956354228269),(1287,130855306838118),(1289,109961364316249),(1290,15975402818378152689684),(1291,136351723749416),(1294,1139547061073256568),(1298,1116998822607650856),(1304,15705350341),(1305,127558718529700),(1310,136902687375456),(1316,139102986444981),(1321,92919001186368),(1324,125907571646628),(1330,84628054184644544429211665),(1335,1135009364772757533),(1337,3416421),(1340,11363716797201985601556),(1342,3088681),(1345,13134644787616005259300),(1349,85841887288559785981747220),(1352,905319193217540233),(1356,113643491687321268010688537),(1360,90170892574759),(1363,1031445275444060308),(1365,16644571261),(1375,1396185707433091094),(1376,9150611980239077974053),(1382,13134644787066249322537),(1385,127558718136453),(1400,11363716799401008930857),(1419,125907840041101),(1426,217895582757038166813528195080),(1430,11437373172956055093273),(1432,11363757329598632009764),(1439,2352977409606350870395089460559880),(1444,10920927384338698674184),(1452,2352908083452993533514966081126408),(1459,309516445692932055387276156969),(1465,2535588435190407518493646237638692),(1468,2353017021571877128771592339619860),(1469,36573732681995178113146921),(1470,869299194305052705),(1473,11437445230550093045801),(1475,7969714099905477402633),(1481,8412471985915394564120),(1485,9298190436981158461564),(1489,113643491687329513744179241),(1491,10957910980217357008984),(1492,13208364209366676987945),(1493,93091568002678666652000276),(1495,35061136435335603819823124),(1497,1135033012326801532),(1501,415961757322706005379592093700),(1503,1396185707433091110),(1507,138555109671032),(1508,10920801279150615986201),(1516,267426182052018772385477271593),(1517,2150098839976533167854894152990724),(1518,2089306090804246212804507454439432),(1520,742796666782169733297973993489),(1522,1333121018059104294),(1523,10920801280799883427865),(1533,12483272762),(1539,1139541013222031412),(1540,13909376508015984435222),(1541,37782658375505168960921608),(1562,128656552034344),(1563,15237560108917600051250),(1570,107598678076773038303813667),(1576,138554170245244),(1577,11437512782895235981337),(1578,89464348029139843910148101),(1581,89464347821974261319671843),(1582,15237542078024470020118),(1586,534975058430475924070153993122502391513094),(1590,36573843362459620370456612),(1592,107598678076774687773073476),(1593,107598678072269438676475945),(1601,138555109081185),(1608,11474406290286323621910),(1609,36573474423075646063558681),(1610,4280108551391263694889),(1612,11363739317399145652249),(1614,272378244514438206082985115689),(1615,84628054391824421409202196),(1617,869299194237894814),(1628,1044961021121700003),(1631,2393542227302386202213211216969736),(1634,16712007833),(1635,84628386370166254490329113),(1640,125907571744937),(1646,1067482317055287450),(1649,107598382910851808959569961),(1656,257522661258232984156594552854),(1658,31435871731112846156939289),(1662,126035128867282860168880164),(1673,13134604257418516668452),(1674,1603350193733672996),(1676,15237474524030059462678),(1677,138549740183592),(1687,1603338098971156525),(1692,139103993372860),(1694,299612924271866886763781062681),(1696,1117018613012013176),(1700,31133049917325893372657684),(1701,3800421132487614603289),(1702,89464311009554755215458309),(1709,138550545686645),(1711,136355146989688),(1717,9335101965919057543316),(1723,1031427680908894356),(1730,16980222140),(1731,32644797613770723155132457),(1732,125357748199465),(1741,756693258285949060),(1745,136352327729249),(1749,89464348029142592689324040),(1752,107598678076771388835045412),(1756,139104060186811),(1763,1139547060871864440),(1764,120960775135253),(1768,1917132),(1792,31133049917338538226163732),(1795,1117023015084687404),(1796,138555109081153),(1797,1139547060871594104),(1809,16980459708),(1813,8449581673792694198408),(1820,9150616488240846372984),(1823,138555109056565),(1829,1630311),(1835,89464311009550906924777497),(1838,102262634897459),(1839,107598678076772488548032553),(1843,13134604257418583777347),(1851,69956870547573856363903789071744663572),(1866,1134975279509479447),(1868,124825391300854247319855129),(1869,109962437927015),(1873,1116992224263053432),(1879,93393319990873888777494553),(1890,1116958681976741911),(1898,15495760477255641989168),(1899,16040960204),(1900,139104261603516),(1901,13171547282412923445321),(1902,732894054970293563059209576484),(1913,102266795630643),(1914,886454532660837893746031140900),(1916,13208945173718607781929),(1928,463926290916220973)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2472568 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c5c491804b1815 0x25143cc876f18a6 0x182c24582ff0a4e 0x184468a8b731cce) (w 0x27a40f380610ba2 0x1dac4f880350ee2 0x23617e838713ea 0xb0c13481a90065)) (q (w 0x1032060c3a10143 0x8641eb40e38352 0x2ebc4e7812502d2 0x1e6407f87230f12) (w 0x1064209888f019a 0x222443284e10c16 0x20d420a89f113d2 0x1dc429185270a52))) (q (q (w 0x2dcc6c3826d0ed6 0x2e4c16a89f50c22 0x2204443883310f6 0x129c191833b07f2) (w 0x6c33b89270b6e 0x3c197853b070e 0x6c33b808c820f 0x3c197853b020e)) (q (w 0x3d40928722811b 0x247c4a288eb124a 0x19a441a82ff0a4e 0x182c56686fd188a) (w 0x2343088a831b62 0x27a433b89270b6e 0x1dac4f880350ee2 0xe1c00d81e705d2)))) (q (q (q (w 0xcbc29d810701ae 0x6ba046c00f0646 0x1214293830103c2 0x186c31581c918e6) (w 0x1dc437f89e9011a 0x249c2db81e705d2 0x35c1c3801b0cee 0x3c197853b020e)) (q (w 0x50c090835c811b 0xbfc1578183054e 0x2514161838f02aa 0x3d629d83870156) (w 0xf3402681310ff1 0xb5433b8229025e 0x2bc03089f118a6 0x8a406b867709f2))) (q (q (w 0x4364f880fb139e 0x7bc0d786950e4d 0x215c2b9851b0b02 0x149c29488d1021a) (w 0x18449385b707f2 0x20e441d88c9070e 0x1cdc3b5877505aa 0x943b889e90ee6)) (q (w 0x41c191808d1186 0xcbc29d8677005a 0x3d2086c01b001e 0x1dcc380810d0386) (w 0x2344618839004a 0xb41c3810701ae 0x19dc49385b70646 0x6c007832f0a76))))) (q (q (q (q (w 0x118439188cc811b 0x36ac160890d0252 0x10641b78c530ede 0x2514028841717ce) (w 0x199441a82ff12fe 0x36c44fe8ce3188a 0xb544b6887100c2 0x1bfc3b5817513e2)) (q (w 0x18d43b889e90c16 0xe7c06b8323125e 0x249c2db81e70676 0x3d6197853b0cee) (w 0x41e17f8ef9055d 0x25fc086c20b134d 0x236c016833b073e 0x24bc197853b0036))) (q (q (w 0x47e0078323011a 0x47c41a8edd0e1d 0x3d4083894506de 0x1bfc3b587e903ce) (w 0xc8c49786350ee2 0xb419d839f01ae 0x236c007832f0a76 0x25fa07ac01b011a)) (q (w 0x397c1808107906a 0x1dc44f480f50c2a 0xe7c49780d70c6a 0x14ec33b808d11b6) (w 0x6c19d8323065e 0xa5a046c02d001e 0x10ec47585ab01fe 0x21b400d897d0bf6)))) (q (q (q (w 0x141c27240f5934a 0x269407a8441086e 0x1e642a087a10f9a 0x148c29385290ace) (w 0x2a0c305814b188a 0x6dc339896b0ba2 0x27c4030800f112e 0x27a44fe876b0f86)) (q (w 0x6c1c389f50ee2 0x14ec56080f591b2 0x143412788d90046 0xb404689c3112e) (w 0x47e190892c8047 0x23400788970046 0x49e17283448047 0x234011810905fa))) (q (q (w 0x4bc27c87ee8263 0x1a8c4d2813581f6 0x1f9c3f187031052 0xc0c0678720827f) (w 0x1dbc12481290cba 0x20a43bc875302ea 0x19cc35183431046 0x198434b837705ba)) (q (w 0x1cc40974141921a 0x3344d280f30e32 0x504293830511d6 0x182c20b8419121a) (w 0x21b44b58a831b62 0x1744622805105ba 0x33c49041418ce6 0x1a2c09784f914ca)))))) (q (q (q (q (q (w 0x208c4f8805101f6 0x18ba067c82d0e06 0x1a8c09a872f13e2 0x5040f4843b019e) (w 0x25f42fd8051027e 0x236400d867312d6 0x1a5c1bb82dd0742 0x1a2c07d80c1128a)) (q (w 0x15a067c00f134a 0x73c133813f8352 0x148c182800705f2 0xc2c35183bf0426) (w 0x1f8c4f88829165a 0xddc16e83a10fbe 0x3ec06089450d2e 0x6020a0c9a50d16))) (q (q (w 0x484206843f06ce 0x96c13383530352 0xbec7518105039e 0x3044a2869703ea) (w 0xc2c1df82130742 0x208c4f88175165a 0x3044a2837705ba 0xbf44d2868b01f6)) (q (w 0x314c0eb41058212 0x1a2c07d89f10f86 0x31540c289228287 0x50c3978751021e) (w 0x6bc3d08045086e 0x19cc541860b0f32 0x31c20a1c0fb0ba2 0x496092890d1276)))) (q (q (q (w 0x5d41858aa106a5 0x15a0a3c2dd13e2 0xefc121810f0306 0x1a2c07d8b2d0616) (w 0x73c119813e80af 0xd441a983bf04b6 0x1cbc02b87790f06 0x50c0f48125028e)) (q (w 0xc1400380cd05f2 0x1a8c29185270a52 0x80c0a08c45020a 0x1a2c067844108a2) (w 0x21b44b589a501f6 0xddc16e83a10ce6 0x3c06089450d2e 0x15e46c801b0ba2))) (q (q (w 0x87418581150ef1 0x236400d80570d12 0x3c060894505ba 0x4c429d824f1d8a) (w 0x8c04689c3005a 0x2f9c0e0824880af 0x70462a40c180a2 0x1d2c06081af13b6)) (q (w 0x338c622860b0f32 0x14a43b886ff13d2 0x35c5b982e90a4e 0x25ac29d8ac1070e) (w 0x236400d85d10ce6 0x27a400d80c193fa 0xe1c06b82e90ee2 0x24b418b8ac10a76))))) (q (q (q (q (w 0x15c12788d9001e 0x2344e1802d0046 0x23640f180f48047 0x14ea02bc01b0c36) (w 0x14340078057065a 0x3c44b811f112e 0x8c04689c3005a 0xe2439b813480af)) (q (w 0x1ec02887530eb2 0x6c4be8d8900a2 0x3974596407b934a 0x158a067c3bf0586) (w 0x6e4263877901f2 0x3d6228811d019e 0xd6c07cc3670ed9 0x242082c38d06f6))) (q (q (w 0x6a40538d5f098e 0xdec163835506ce 0x3d4048c45106f2 0x6c03d89a50ba2) (w 0x19cc46c8c95001e 0x27a4060407b8036 0x236429d824b0ee2 0x15c03d801b0c36)) (q (w 0x23401689c30046 0x15c03d892d062e 0xb404689c30046 0xbf40404023801e) (w 0x15e26388ac805b 0x31a03dc6d50045 0x2a4406d88ad1516 0x25fc0e681a1098e)))) (q (q (q (w 0x269c27b810101fe 0x1dbc24e881f042a 0x2dec4f887010dfe 0xdbc3b587730ee2) (w 0x251c09c843f0152 0xb0c178811d05b6 0x21c433f83f9077e 0x79c0db85d512da)) (q (w 0x2061cf832d122a 0x30a046c35506f1 0x13dc4bf8c510a5a 0x2c404640c1934e) (w 0x1dc437f89e90182 0x79c1b18b7b13ea 0x17c0468c508163 0xdcc2b386370a5a))) (q (q (w 0x2c4206843f06ce 0x245401680810a1a 0x236c1cf81b7065a 0x8c007801b00f6) (w 0x77420a81a4805b 0x1dc45bd89e909de 0xb0c4a38199112a 0x1304628405f922a)) (q (w 0x14340604081915a 0x2044bf803d1746 0x1a3464a808d0a6a 0x6dc2ea867f0cde) (w 0x236c196805f122a 0xf600d800f0046 0xd3c0dd82610525 0x8e433387850eca))))))) (q (q (q (q (q (q (w 0x76c02fc61503c6 0x236c2ea896d10e2 0x29bc1df80230036 0x2a4016839f007a) (w 0xb0c4a382dd023a 0x76a040c07b001e 0x23428680c1102e 0x236c2ea866f192a)) (q (w 0x3c0db80230036 0xb403d839f007a 0xaa4206402d8102 0xc84497403d8366) (w 0xb4007807b073e 0x20631380e2805b 0x13ec07d8c090d1d 0x24bc33f8541134e))) (q (q (w 0xb0c03b89468163 0xdec2ea866f077e 0x3c49780b100ef 0x236c00d85d50cde) (w 0x2c6016802300f6 0x326427e84550101 0x13ec347881d0eea 0xd9c21f89a7007a)) (q (w 0x236c00d85d50cde 0x18415e802d0046 0x3c0588317122a 0x3c058811b00f6) (w 0x784158839c8103 0x1f0c0f182b70c2a 0x29cc40e875b1026 0x175427d868f102a)))) (q (q (q (w 0x269c058c66f0cfa 0xb446d896d0a82 0x1ec00d80810046 0x236c03b892e8103) (w 0xb403d80810236 0x8e007801b0046 0xb619c8337112d 0x8a03bc339112d)) (q (w 0x2692016c00f005a 0xddc351407b8672 0x93c412852309a2 0x33c26387790ac6) (w 0x13e419c817712fa 0x8c11f84ef00f6 0x6e4016801b0ce6 0xb0c4a28697023a))) (q (q (w 0x1a2c6484081801e 0xce40bb80cf01f6 0x8c11f808100f6 0x1ee007802d0a82) (w 0x2061c785bb06b1 0x30e34580fb0b61 0x24e04685bd0125 0x30c4be82510121)) (q (w 0x1dac3e18081128a 0xcac01e853b004a 0xd9c05185410ce6 0x8fc0bb868b0212) (w 0xb403d8339134a 0x31e00d800f0046 0x38e0d983910819 0x13e44be8d2f0121))))) (q (q (q (q (w 0x2cb418580e3015e 0x1dac3b889f113d2 0x14ec1c282d5140a 0x19cc1fc89450656) (w 0x5dc34580fb10da 0x25f207ac9a5047e 0x5dc34580fb0b62 0x344c0484101847e)) (q (w 0x1dc43e189e90202 0x14ec0f6856f0ed6 0x19cc0d9840d06fa 0xb407a861b134a) (w 0x8c2a083670146 0xa22080c01b001e 0xcac29d815b16fa 0x8fc0bb897d09f2))) (q (q (w 0x3d44d281010696 0xce41b380a3018e 0x3c011802d00f6 0x344c049410f8036) (w 0x15844f48b590086 0x15bc20687710306 0x28c29d815b03da 0xcac228834b06ce)) (q (w 0x3d41ba8101021e 0x269407d80c70c36 0x19cc11f833902ee 0x8c00780a30036) (w 0xc7c03d802d06ce 0x56203dc023001e 0x3341a884d10242 0xdc40238baf0f06)))) (q (q (q (w 0x1004067853b0ef2 0x4740dc83bf0656 0xb0c4a282dd0d2e 0x24e11f817701f6) (w 0x97408181230e99 0x2692051c34f06a2 0xce4339802d0126 0xb6011801b001e)) (q (w 0x1b54016807b06f5 0x1ee0ca88fe805b 0xa2063c3391385 0x6c063866f0b9a) (w 0x245416a83371132 0xefc01680230656 0xb2401e4029801e 0x10341b1882081eb))) (q (q (w 0x31c19f80f50366 0x4060638067122a 0x20542e680670d1d 0x1a3404084fd13a2) (w 0x2454063867f0cde 0xcdc44c80290202 0x8c016892f0656 0x2082040c01b001e)) (q (w 0x40404080670706 0xcdc48a88990052 0x3c01180c70656 0xc7c016892f0036) (w 0x6a011c00f0046 0x100445940298b9a 0xca016c023001e 0x19e011800f0a8a)))))) (q (q (q (q (q (w 0xec040c601093d 0xde428689b30a16 0xb401181b700ce 0x153c0cb403b801e) (w 0x8ec007410186ce 0x14c476c41038046 0x35c3d1410f8d56 0x14c42628038822b)) (q (w 0x2341638dd1014e 0x1ec1bc8367022a 0x5c1c9801b0746 0xd140078023074a) (w 0x5941bc810f074a 0x8c007802d0076 0x3614040403b8206 0xb401d837a8103))) (q (q (w 0x1ab41a38118805b 0x151403381010352 0x8c15e81130236 0x204354403b801e) (w 0x206459802280cf 0x242a080c50b0045 0xc044be40b18162 0x2302087c8d90a76)) (q (w 0x29cc2b78e670162 0x1a3c40e88150eea 0x214087866f002a 0x12542b184ef08a2) (w 0x26cc3048601093e 0xe4c205807b0202 0x150401d80810746 0x46c089831702ca)))) (q (q (q (w 0x6c01683230642 0x38a00ac023001e 0x30a016c37b05de 0x1f0c1bd897d0a82) (w 0x15bc788876b0122 0xee4d2853b125a 0x13bc6e884950ac5 0x2467888821011a)) (q (w 0xdcc2b5860108ad 0x1a3c40982c50a82 0x24447e80bf1216 0xec337802909b6) (w 0x102c0da89b30a16 0xd8c1d183930802 0xc7c0b281030102 0x8fc19583370672))) (q (q (w 0x8c007801b002a 0x5622284e8801f 0x3a011c6e7001d 0x8c1a680298dc2) (w 0x24b201dc3370047 0xcec46c40818676 0x2b419080808123 0x6c370853b0122)) (q (w 0xcb401d8023001e 0xcdc048403b8046 0x8a058c0230103 0x107c46c40bf8676) (w 0x38e3708c828187 0x37a080c10b1349 0xb543c0853b1e22 0x37e29d833902ee))))) (q (q (q (q (w 0x40e06b87a300f5 0x37e01180df0035 0x14ec0bb8b311385 0x34bc3f387750672) (w 0x8c06f853b03da 0x32422440df8036 0x45629d8113055e 0x19c1d183930205)) (q (w 0x21ec0f68677022a 0x1f9c3ba80230076 0x14ec00d80df1a5e 0x37e00780df1a36) (w 0xabc77980c91b0d 0x1aa403386090226 0x37c29d801b0746 0xb8433640c98046))) (q (q (w 0x34bc05687e70eea 0x14ec01d801b0192 0x1b6c497403b81be 0xec64180ad0646) (w 0x3c00d853b01be 0x30a01dc0290046 0x326011803b0656 0x8a06fc34917b1)) (q (w 0x37c4964103865e 0x32403382b70206 0xc5c4ec86090036 0x1b84011803b074a) (w 0x21a443b40c9801e 0x1fb431c40df85ba 0xcbc4e14103899a 0x8c01d80c90db6)))) (q (q (q (w 0xee00786e1001e 0x1e144f880a30939 0xbac33382390ed6 0xb5c1c181ed0cee) (w 0x32604780228147 0x2c444b8101001d 0x3241c1801b03da 0x2342080c53b02ee)) (q (w 0x7b419188c30216 0x21ec00783830036 0x32408080230672 0x3a058c53b0162) (w 0x4564e181018db6 0x346c01183390162 0x452058c0b1001e 0x466011833b0192))) (q (q (w 0x25ac43680f11385 0x1e4629828081e3 0x78415a825d001a 0x9f4244851f17ca) (w 0x1bfc4f481c704fe 0x1dac3b8876513e2 0x18444c856f0472 0xdb411f81ed0cee)) (q (w 0x362e882b70c2a 0x2c406481190db6 0x6c007803b0a76 0x12e43aa8ed480f3) (w 0x226441a897f17ce 0x18542e886db056e 0x1e44a282af0c6e 0x3c064811901e2)))))))) (q (q (q (q (q (q (q (w 0x14ec0f6803b0046 0x148203cc0b10036 0xdec17185410a4a 0x17c48683bf079e) (w 0x6ec5f087850cce 0x8e43b2827f00e6 0xadc62d876b05aa 0x2f9410c85d118e6)) (q (w 0xb3c3b889e90dfe 0x185433b81ed0706 0x8c16189848193 0x1d3c25c822e81e3) (w 0x2d2431b82270caa 0xefc37f837917ca 0x97402f80c90ee2 0x1ec09c82d704be))) (q (q (w 0x9f4039825b01e2 0x1ffc3b28be104fe 0xe0c0f6800f0472 0x21b44b5853b00f2) (w 0xec2e882b70c2a 0x46608480b10036 0x1ec0d78525012d 0x3b4639825b01e2)) (q (w 0x9f40dd81e1188a 0x1cf43b286ff13d2 0x35c12582390ee2 0x46444b819109b2) (w 0x3c30a82b70ba2 0x2c400d81ed0cee 0x25ac29d80790706 0x1bb204bc11510da)))) (q (q (q (w 0x89c0b5874b051e 0x32402f890d0962 0x30dc37f8be5006e 0x98412e876b0ee2) (w 0x1ec09c82d704be 0x9f4039825b01e2 0x1d940dd8be104fe 0xadc2e882390cce)) (q (w 0x18401d800f0c2a 0x2c400d81ed0cee 0xde29d80790706 0x1b6c44c84d9020d) (w 0x1e404b8037017e 0xec007853b0162 0x19c1d440378052 0x3c19789c3074a))) (q (q (w 0x3c36d8023006e 0x236a01bc00f0dc2 0x61c011403b818e 0xce446d405f806e) (w 0x2ea43268db080cf 0x1dac3b887e913d2 0x79c33b863516f2 0x8742b982d50ba2)) (q (w 0x1cac77a8db080f3 0x1de43bd8a730dfe 0x3dc201407b8ae6 0x1ee0f3867700f6) (w 0x13fc00d8e9508e9 0x25e44c897f00a2 0x2f9c1c582c110d1 0x274437f82291402))))) (q (q (q (q (w 0x1cbc398873513e2 0x8543788787029e 0x3644d380fb025a 0x13fc028809701a2) (w 0xb5403d883512fe 0x25b443883f900c6 0xec2e881e70cee 0x226400d800f006e)) (q (w 0x245401189c30676 0x1e42bc406380be 0x29e42bc40798036 0x25fc663873113a2) (w 0x18c06b8079106a 0xcec44c803b03ce 0x19dc011800f1386 0xa400d805f122a))) (q (q (w 0xee1aa85ac8053 0x8c42183a11c45 0xcac46d405f806e 0x18e014805f0046) (w 0x17c011832d1131 0xe840b740798052 0x140474a8110812f 0x19fc54c881d0e06)) (q (w 0x24bc04b819103ca 0x1a44e183a1062e 0xa402f806300f2 0xdc011800f0036) (w 0x20403b887a801f 0x3e080800e8047 0x6a014c3a31165 0x3a01bc00f016e)))) (q (q (q (w 0xc8c23e405f8da2 0x3c369834d0c2a 0x18e00d88db056e 0x18c03bc32f0a75) (w 0xa44e18339147a 0x3c369834d00be 0x2692031c00f0d8a 0x25141e88023008e)) (q (w 0x19dc1c1805f0396 0x1b4c1a6801b0a76 0x5dc4e18063001e 0x3c369834d144a) (w 0x19dc4eb8e768047 0x6140b68170808f 0xf4c02980fd0256 0x1c2c378809508e6))) (q (q (w 0x9943af87610eba 0x27a45a48c73006e 0x86410a89f10dfe 0x199c136876b0ee2) (w 0x3c16782d516f2 0x6ec3c286770ba2 0x9fc039827d17c2 0xe0c15b80470eca)) (q (w 0xde00d861503c6 0x1bfc0dd8c5b1275 0x1dc406d80d30eca 0xb5401b823904da) (w 0xadc0f18615059e 0xe0c00d86770ba2 0x1acc25f8654806f 0x1c400089e919c6)))))) (q (q (q (q (q (w 0x1e143ff877100e6 0x3c0238059017a 0x174415b81e30c2a 0xb5c1c1801b0cee) (w 0x35c190839e8003 0x17c0e589450002 0xd3429d8037125a 0x18c220800f0da6)) (q (w 0x8c4e1886d12d6 0x41d280dc8003 0x3c369834d1386 0x2512000c00f0d8a) (w 0x30c0e5853b1e22 0x20d402f833911b6 0x3c369834d0036 0x20d400040238002))) (q (q (w 0x34bc4f584f2808f 0x234c2af40538a76 0x11c02f839f00a6 0x110400d8023047e) (w 0x1b4c1a6833b00c6 0x3c3628001001e 0x8e1d184788003 0x9cc35a864f04fd)) (q (w 0x1dc40ba882f0ece 0xf4434c86850ed6 0x14e3698a52808f 0x13e407d8015025d) (w 0x1cdc4f48585134a 0xbac06a87730ee2 0x8c029889701ae 0x19dc0f6814505aa)))) (q (q (q (w 0x5dc3428a250a76 0xd3400d861511b2 0x25f4176800f0da6 0x27d200ac9c30002) (w 0x78c30a800f008e 0x15044a2811f0036 0x143445985670726 0x43c0a2839f036e)) (q (w 0x21b44b580010a76 0x8c2858015047e 0x1b4c1a689c300be 0x17c2858a49001e) (w 0x3c369834d1386 0x21200ac00f0d8a 0xa41a640478672 0x2d2029c00f0da6))) (q (q (w 0x12dc0c682bb009a 0x232c41d80a304e6 0x1e1461b83d10072 0x199c4a283390ed6) (w 0xe4c2fc84390472 0x22cc2858053028a 0x19dc03080010c2a 0xd3400a801b03da)) (q (w 0xe616a800f0da6 0x235c6898edb134d 0x3c30a88db12fe 0x6c0f686770002) (w 0xe4461404d802a 0xe7c191804d0672 0x11c19d805f094e 0x400786d3069a))))) (q (q (q (q (w 0x3c362853b002a 0xd3419780148073 0xe601c800f0da6 0x14c180833b073d) (w 0x5400786d3069a 0x14a023c05f0072 0x25fc42a8961006e 0xde02f80390002)) (q (w 0x27c1c883610c69 0x1d4c2b1894513a2 0x2f9c0d984d1001a 0xe7c01b80470602) (w 0x14ec056833b094e 0xadc00d81e30002 0xd3400a805f0072 0x54197800f0da6))) (q (q (w 0x3600786d3069a 0xc8c48f8047125d 0x1b4c1a680150002 0xd3403b800d001e) (w 0x1b1400a800f0da6 0x600786cb001e 0x3a006c6c5001d 0x8ec06340158d96)) (q (w 0x40068015069a 0x270a01bc00f0da6 0x1b4c1a640398476 0x292026c015008f) (w 0x3c00084110a8a 0x3c01b8987006e 0x14e07f829c806f 0x22cc4bf810d125d)))) (q (q (q (w 0xdc00d8001071e 0x21fc3144059873e 0x1d4247405f925e 0x184c20d848b07fa) (w 0x3cc10a8bdb0252 0x2afc5df84cb0ede 0x1a64030800107a2 0x19dc305836f001e)) (q (w 0x17a031c01b03ce 0x18a02fc92f0a16 0xd402c8945126a 0x1dd44f8817513d2) (w 0x18d416a876b0ee2 0x54000800f00be 0x362400d867700c2 0xd61cf80d7006e))) (q (q (w 0x1c04f85370115 0x9c42b1856701ce 0xd426882a90366 0x5401c8323094e) (w 0x1ec51e40358002 0xe7c01b801b006a 0x5401c832300be 0x401c873b0002)) (q (w 0xe200dc00d002a 0xcec0008015001a 0x1b44007804d0036 0x362be8001801e) (w 0xb32007c2c30059 0x41200ac5950852 0x289429d401b8586 0x166c000402d8daa))))))) (q (q (q (q (q (q (w 0xde074837d006b 0x136182818b0001 0xc1202cce390001 0xb1c13c405f8ca6) (w 0xef4031c09b039e 0x3a8c65f81f90426 0x1a2c0268059019a 0x1444d282dd09f2)) (q (w 0x1ed400d897d128a 0x449686db1d8a 0x1f2c054826a809b 0x15041b384e7014e) (w 0x1c1bd83c70016 0x3b141c689450802 0x1ed44be84f900a2 0x73a02cc0010d16))) (q (q (w 0x28c413c85950b52 0x10040468379078e 0x41c683a100b2 0x44d2892d08f6) (w 0xdc362804d0db6 0xb601686d50a76 0x128421483550c45 0x17940ff89590b2a)) (q (w 0x179437d40378002 0xda026c001040a 0xde00087b50876 0x17a016c02d1555) (w 0x448a82050742 0x35dc5cd82fa80b3 0x17e000837d01d2 0xf6a00ac0150001)))) (q (q (q (w 0x15ac03583c706ce 0x165c2708495054a 0x31445188b170a5a 0x1024200840b011a) (w 0x42419588db05f6 0x1ae00087b512fe 0xefc4d385411925 0xd5404682130006)) (q (w 0x84c0314003877a 0xc4d380fb197e 0x1ac06680eb1016 0x25fc02885d70cfe) (w 0xb7419588db0f6a 0x4497801b128e 0x17c36586e11766 0x121c000891500b2))) (q (q (w 0x2001c02d1386 0x10f41de401b88ce 0x165c2c98a310546 0x8b4424402d8002) (w 0x179456980070876 0x14ea02cc001136a 0x1b5444b405f8daa 0x18e02f8003065a)) (q (w 0xd2035c7b50001 0x18c5554071872e 0x22640ed848680c7 0xe00180631386) (w 0x2031c05f1229 0x109400040738bda 0x1de2cb800080eb 0x203cc5930001))))) (q (q (q (q (w 0x10b4000407b8b22 0x22e2148000810b 0x204ac6250001 0x7e4000409788c6) (w 0x28e1048000813f 0x2052c2010001 0x165400040a983e6 0x2c630f8000815b)) (q (w 0x205ac4e30001 0x301c00040b795a6 0x2fe50e8000817b 0x2063cb170001) (w 0x216c00040c98dd2 0x3565188000819b 0x206ecd6b0001 0x38ac00040e79466))) (q (q (w 0x196032800081db 0x2078ccd10001 0x1f7400040f38f7a 0x27604e800081ef) (w 0x207ec5e10001 0x2a9c0004101900e 0x41e3208000820b 0x2084c5b30001)) (q (w 0x2564000410d8c8a 0x4662f28000822b 0x2090c6470001 0x2964000412589be) (w 0x4ae0f580008253 0x2096c1d90001 0x26f4000412f9a72 0x4d641f80008263)))) (q (q (q (w 0x209cc4c90001 0x3504000413f913e 0x50e34080008283 0x20a3c1f70001) (w 0x12bc00041498e8e 0x53e70380008297 0x20a9c5ff0001 0x81c000415783fa)) (q (w 0x56e150800082b3 0x20b2c9b50001 0x35dc00041698462 0x5be65c800082db) (w 0x2008c0110001 0x84000409b8136 0x5c630c80008043 0xa12000c7250001))) (q (q (w 0x27c003400d801a 0xc18b806282f7 0x606051800682ff 0x28e04280a30159) (w 0x3742038c0e900e1 0x63e064818b9006 0x3546e8809700ed 0x65405a812c832b)) (q (w 0x4ca026c1f5009a 0xbc03680bb0132 0x7ec0534099810a 0xd542d782370622) (w 0x264063807d027e 0x1344035843b0632 0x1c07b808501d2 0xa34036407180e2)))))) (q (q (q (q (q (w 0x128c1f3802f04ee 0xfa017cdd104f6 0xbc1aa8cdd01f2 0xa6c0968007010a) (w 0x1ac18c82fb0766 0x13436b818100e2 0xbe2b482530b12 0x26c163835504f1)) (q (w 0xfe074816d072e 0xecc14d833304c5 0x63c36b803f02da 0xfe11a809f039e) (w 0x9e414d899d1079 0x73c04d82f7058e 0x26a026c235013e 0x63c01f804d06aa))) (q (q (w 0xbc2b4809f046a 0x5fc062831b04a6 0x192001c00300c6 0x95c311402f82a6) (w 0xbc04e81010116 0x1a43468047006e 0x5ec07e8335065e 0x5c18e80fd0146)) (q (w 0x35405640038006 0x176c255402f81e6 0xfe36589c2806f 0x77c5e440478d8a) (w 0x18e0a38006809b 0xba034c0a9000d 0x188a017c1570232 0x45405686010116)))) (q (q (q (w 0x2d46e8406b8232 0x1ebc435406d80ee 0x1c60ac814702ae 0x1f644b801312b5) (w 0x2dc2d5822d000d 0x41c1a2843b0232 0x41c08c8014810b 0x2161728084802b)) (q (w 0x55c093408b8006 0x5a04cc08b0006 0x26e00280118022 0x2a404ec0a5000d) (w 0x114403f8622813f 0x25f403a81310212 0xadc1268be70086 0x23404f88d90042))) (q (q (w 0x27c437f89a5019e 0x225c598876b0ee2 0x74436a892d00fa 0x1b6c04c8003008e) (w 0x25aa021c69f0116 0x246a021c0430daa 0x2c46e8407f8256 0x26605f81308117)) (q (w 0x27e0a080bf0229 0x1b44051c0bf1365 0xd12052c0470d96 0xb94220800d047e) (w 0x55c1a2400d8086 0x251a042c2e5010a 0x34f41b68383001e 0x13446d801503a2))))) (q (q (q (q (w 0x66c347881d0eb6 0x344bf85d7010a 0x4c16a895d0dc2 0x24bc001867f0ce2) (w 0x3605280431132 0x26ca00ac3a50285 0x1b8c03f4085817a 0x1fe459808511a6)) (q (w 0x2045c0950115 0x3600680a58dc2 0x270c1d2812f1c15 0x256c37380a28153) (w 0x344e1853b0152 0x27c08740a98086 0x1f40c380990046 0x270c44b80a905ca))) (q (q (w 0x1f2a006c043001a 0x4c16a8019142a 0x3ec03f863f0ce2 0x175c4b2836302a2) (w 0x33445989b312c2 0x221c48e867f0dc2 0x10c006896b12da 0x10e0a3880a801b)) (q (w 0x1fe04b80b518a1 0x32411a81470315 0x27e0b4801c812f 0x1da054c14b000d) (w 0x5a409640ad83a2 0x11c3668000816b 0xb8464c88c48177 0x5140ef835e817b)))) (q (q (q (w 0x25f429d81870032 0x1b4c22f8099062e 0x11c34180bb02ee 0x1a05dc00d05fa) (w 0x52404bc14b012e 0x158a064c00d018f 0x1254015846d0366 0x11446e887ad020a)) (q (w 0x29f402640cf820e 0x184098897f1746 0x13207cc31f11b6 0x33c01b897f174e) (w 0x236c4d384fb01f2 0xc7c370808d0daa 0xb9405d800d057a 0x3240018e3f00c2))) (q (q (w 0xdc3bb809e806f 0xc00680130192 0x53c04b40378d0e 0x96c05c4097801a) (w 0x1d8c4e8827d15e2 0x185c15b809f8ea6 0x4c44be810f009a 0x77c1c2823f05ca)) (q (w 0x13205cc2fd02ee 0xadc4be810f013e 0x23405c8609019e 0x25c1c281df0db6) (w 0x225c03e823f057a 0x38fc01b89c302ee 0x3417e800305ca 0x1b544b640378176))))))))) (q (q (q (q (q (q (q (w 0xde01b809792d6 0x1b8429d80bf0169 0x2d600680370002 0x741b181450481) (w 0x2546e840b982d2 0x2e415e808d1366 0x43c01140c98026 0x61c06486e10132)) (q (w 0x2d417280130172 0x2ec01b868302d2 0x434003400d801a 0xce443580e68027) (w 0x3f4191869302ce 0x4943494023801a 0x3407e80230136 0xe04b8002801b))) (q (q (w 0x8e0848071020d 0xce161838f0065 0x1fc0a580430059 0x11c36a802f0046) (w 0x52c031802c806f 0xdc0178023029e 0x59421d4023808e 0x1aa016c4a1001a)) (q (w 0x46405b802d00d2 0x29c29683b4805b 0xdec1e383671ba2 0x14340db82c3011a) (w 0x1b8c00e402f801a 0x14340178087006f 0x74704802d001a 0x11c016802f010e)))) (q (q (q (w 0x34071850d0046 0x164006402d8006 0x4741b383ca805f 0x6dc28680570ace) (w 0x1a5c5fd4043801a 0x20a402185230d46 0x18240e8844913ae 0xea021c131020e)) (q (w 0x84c01dc3bd0212 0x1dc406086ff1002 0x77c1b68af118da 0x24bc46d819b128e) (w 0x340db850d0daa 0xb1c5074057805e 0x357c1b384c5014e 0x148c01d85670ac6))) (q (q (w 0x20a440086a30426 0x10c3b889d70dfe 0x185c01085d90d2e 0x24b446c894501c2) (w 0x6dc01780571386 0x38fc006850d0046 0x11c071802d0006 0x8c0628aab0047)) (q (w 0xb6190800c8047 0x31c011402f8046 0x5a43bb80368077 0xc3bb801d1c12) (w 0x8c0b4802f0076 0x46405b80128007 0xa009c0030116 0x2c4151401d819a))))) (q (q (q (q (w 0xbe05280028047 0x10ec0118dc70d4d 0x7436880bf0026 0xc000802f0006) (w 0x4c0168da28027 0xe0018001005e 0x3400180fd1989 0x360d480328007)) (q (w 0x4a2009c0951355 0xd7200ec139013a 0x269a011c17d054e 0xb542e4821d078a) (w 0xe440bc8210805b 0xbe4a383d90006 0x138201bc01b00d9 0x1144268815b038a))) (q (q (w 0x20c01e403b80ea 0x38c01d403d857a 0xb601680028087 0x20743ba8199005d) (w 0x17244d384fb0532 0x7446d802d125e 0x245402180031132 0x2362016cd5b0daa)) (q (w 0x8ac6e8401d803a 0x158c1b384c1098e 0x24b422884d10ace 0xadc36285c516ce) (w 0x270c29d803b003a 0xc07181b3005a 0x13440748104803b 0x76071801d08a2)))) (q (q (q (w 0x145c01384d10209 0x1a00ec0e3003a 0xb6076813900ba 0x74725850f00ca) (w 0x1454349402f8006 0x7419d802e8077 0xbe19c8064803b 0xcec07180031c96)) (q (w 0x285c122404381c6 0x10c228802c808f 0x130476b8378805b 0xa1c2328077023a) (w 0x414236801f0056 0x10c2288075003a 0xd9c1538ca2803f 0x2fec16183e9055e))) (q (q (w 0x1d401b86170156 0x3ec201402b8006 0x225c06b802a806f 0x148c296805f0daa) (w 0x7418686c5003e 0xae0018e4b0086 0x44c1bc82db0479 0xc3018601039e)) (q (w 0x11946cd856280af 0x3ac03b80570b7e 0x1d4082813701ee 0xde202bc0f108a2) (w 0x3dc03b86010802 0xd626b8075006a 0x15c29686d51abe 0x10c725802b0d8a)))))) (q (q (q (q (q (w 0xe3c313402b8006 0x16c003400d801a 0x100c40080ef02b6 0x8742e287790ea6) (w 0x1e001812111b2 0x1764175814f0159 0x24b416a800713a2 0x1d409088d90642)) (q (w 0x14ec1c38043036e 0x74015830d0daa 0x1e015832d0006 0x5c4405402b807e) (w 0x20743ba82e102b6 0xb43478c5111b6 0x269c00f84fb0a5a 0x19ec021801d1c96))) (q (q (w 0xac44c89151ab6 0xc00389c30b82 0x24bc0c18c9e803f 0x226422a831f02aa) (w 0x3142016c947134e 0x392c02b852d006a 0x10c015801f000e 0x1fc054401f8006)) (q (w 0x1d5c0ae402b82b6 0x87401583831002 0xb5409088db0b92 0x2454190892f0006) (w 0x7c00389c3003a 0xea003c01f065a 0x1e021800700e6 0x7440ef812911b1)))) (q (q (q (w 0x222a00ec3830216 0x44440081d30436 0x12c39b86ff128a 0x1dcc3b88991008a) (w 0xb840be8b250ed6 0xaf408d802103be 0x13d400e892d02ee 0x6441c180d7134a)) (q (w 0x1b844b588970a76 0x1c368808f030e 0x54003401d8006 0x40034015803a) (w 0x6a00ac015003b 0x2fc31d807704b2 0x1d409088d90042 0x24b40018015000e))) (q (q (w 0x2e0a00dc6e10a76 0x1d4431b89f10692 0x8410e880104b2 0x24b400a81210122) (w 0x6c0018007030e 0x5419086e10a76 0x1e00e8015065a 0x1c725833b005d)) (q (w 0x51c03c40078006 0x6e05f8db8802b 0x269400ece010005 0x640c8830102ee) (w 0x225c0718187011e 0x1b844be853b07f2 0x18f464e4019800e 0x6200fc003079a))))) (q (q (q (q (w 0x14a010c6e10102 0x124027875103a6 0x2f7400f880119e2 0x77c16b85c3043a) (w 0x47c015c0030866 0x251401089a509e2 0x6407181870036 0x25ac29d897d0972)) (q (w 0x6600386e110da 0x6e48a804d12fd 0xd12010c1830065 0x247a007c019001e) (w 0x1ea017c889004a 0x3a644d34033882a 0x57c409892f1426 0xa46ad800712fe))) (q (q (w 0xc00c86d5073e 0x32640168344806b 0x35c40e87750e06 0x356c48a897f02be) (w 0x1c3658a13030e 0xd400c86d5073e 0x21448a402d8006 0xfe00c86d50077)) (q (w 0x2eac48c81cb125d 0x1a3c40e87751932 0xb401f867101ae 0x284c33d80350b82) (w 0x6436a839f000e 0x6401d402d8006 0x5cc0108946806b 0x25fc46d80d71932)))) (q (q (q (w 0x860038187007a 0x2f200dc01b11b5 0x8400d80290396 0x1dd4381875b063e) (w 0x19c42e0868f103a 0x1b541cf802d006a 0x19ec00c80071426 0xdca00dc0030d96)) (q (w 0x64c18383bf0446 0x204c68c89f10fd2 0x19ec107843309ee 0x6a010c0030b8e) (w 0x874010402d866e 0x58446d89a70c6e 0x1c000800312fe 0x449740218ce2))) (q (q (w 0xec01080190daa 0x6436586d5005a 0x9c26885988043 0xc8401040278a1a) (w 0x28c4e1401b8036 0x6400081aa8043 0x18462e402d8036 0xee39b819e806b)) (q (w 0xa44e1809301e9 0x1dfc05980de807f 0x208c35181890f96 0xd4378872f0f4e) (w 0xdc403080d901a2 0x87c27c84330d2e 0xea01ac00319ea 0x2ebc6a4877302c6))))))) (q (q (q (q (q (q (w 0x185c0818035008e 0x33d446c8221007e 0x26946a5843309f2 0x25ac43683f91d8a) (w 0x25f42e1889700c2 0xdc471f892d000e 0x14ec016800f128a 0x6c00c80291386)) (q (w 0xd5c012400f8006 0x3b140c380391c7e 0x1c4be89a509f2 0x1f4c27540358006) (w 0x1f0c26685270a52 0x1dac4eb80af0156 0xc3401281ad0c2e 0xc1c180d700c2))) (q (q (w 0xd46a481850042 0x269421984f919ea 0x21b400c83f91d8a 0x25f42e1802d12d6) (w 0x3c06b892d000e 0xc00d853b112e 0xe1430b809e801f 0x38fc02682b703be)) (q (w 0x25f4014803d1386 0x53201aca17000e 0x1442e189a50066 0x27543b987490006) (w 0x53c4e1800d128a 0xd406b8301030e 0x3c50b823f080e 0x6c4be853b112e)))) (q (q (q (w 0xc00c802d000e 0x6dc0038026801b 0x9e3ed8002801f 0x1bfc2018b870491) (w 0xbac3b5877113e2 0x1ec06a80f303a2 0x874203801513da 0x14340a78081047e)) (q (w 0x170c49682d5036e 0xe1c71f800712fa 0xc00781871386 0x270c0138080801f) (w 0x25f42e1892d0002 0x64001800f000e 0xc84006801b0a76 0x27c4201400d801a))) (q (q (w 0x56033800c801f 0x54191813d0005 0x1b14000800d000e 0x4bc61a40158da2) (w 0x52009c0130726 0xfa200ac00d0676 0x5416182af0046 0x1b6c3fe40198006)) (q (w 0xcec0c38339000e 0x6e001800d0646 0x6c006801500dd 0xce414a88da8037) (w 0x23c4bf4023801a 0x10cc4c6402d800e 0x5c0478899134e 0xb4011801b001a))))) (q (q (q (q (w 0x3419d80030db6 0x279c6e4844e8047 0x1f2c3e387750e52 0x159c25b854109d6) (w 0x13e425384d10ac6 0x2344461843301f6 0x5c030887b1196 0x18e40c4402d8006)) (q (w 0x1f0c3f48cfd0e92 0x1343a887530eb2 0x2494440843309f2 0x77c013891f123a) (w 0x19d474d8061005a 0xc00b83850c2e 0xce191800c805b 0xcec019802d0ff9))) (q (q (w 0x6c01180290366 0xc0068339000e 0x64406b801c8037 0x232c46888c30612) (w 0x3419c8017000e 0x42c4ba40238036 0x77c1c18301123e 0xb9c1c980188053)) (q (w 0x220425c84f10056 0x221c4198889111e 0x1c3fe81870052 0x6c0068339002e) (w 0xcec00180230db6 0x660068323001a 0x21ec27c8eaf0049 0x19d446588d11186)))) (q (q (q (w 0x3c3b540238006 0x247c4ba802f01f6 0x3e00186751112 0x5ac42588690b49) (w 0xb7c32c8e57076e 0x27c437f8b830806 0x9410e876b0ee2 0x223c4b2885f124a)) (q (w 0x96001867500c2 0x1d2402a84b71021 0x275459f87730306 0x19d41f482e71de6) (w 0x13e402880d7070e 0x3a6c011800f004a 0x6419d80070672 0x3400b80150036))) (q (q (w 0xe3c05040298006 0xa2015c019002a 0x1f0c3e884a70a82 0xac17389d50ed6) (w 0x9406b830109f2 0xce4011800f1d36 0x6c00c833b002a 0xc003800d002e)) (q (w 0xc3c3c189fe8053 0x21a402981230362 0x1972016c0030e2e 0x168c2d0864b0276) (w 0x5d43f488250c72 0xb432b87510ea6 0x36c06981d518ca 0x1840048571096a)))))) (q (q (q (q (w 0x87401383870cea 0x10cc16a801f0d2e 0x212c6a640098006 0x3fc2bd88690de2) (w 0x6c420185a10cae 0x27444f887e90dfe 0xb9c004876b0ee2 0x2204013821d0056)) (q (w 0x10cc01488871066 0x184011800f004a 0xcec74d801b002e 0x3400a8339000e) (w 0x11b406e40098006 0x129c493850b0016 0x6140c680cb1776 0x7417382210d62))) (q (q (w 0x4c21984f919ea 0x18446588d11186 0x1ff41cf80d71d36 0xce400c833b0012) (w 0x3400b801b000e 0x27c401b400b8006 0xc043b5891f12ea 0x35c0c3800b0082)) (q (w 0x1c004839f0ffa 0xcec00d8339002e 0xc8c001800d0032 0x2e1968009801a) (w 0x236c006c32b0011 0x3461a400f8daa 0x3c1d2812f1b0a 0x1b5409e400f8012)))) (q (q (q (w 0x234c0018007001e 0x3e00580090dc2 0x25f400680890185 0x3c0048007112e) (w 0x1e004832f0006 0x24003832f1259 0x2418b800b001e 0x2572004c031000f)) (q (w 0x144ad86d50002 0x14ea002c0070012 0x1c002801100fa 0x2437280048013) (w 0x2c07280048017 0x2600480050db2 0x12005c6e30009 0x5bc2c4400d8dce))) (q (q (w 0x3e004813500e6 0x82002c6dd0009 0x4600680050016 0x22cc28582f701b9) (w 0x3c18e8693027a 0x140088117094e 0xe001800d0012 0x1c00183350135)) (w 0xe003800b178e 0x1800d0001 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h56 h64 h73 h92 h105 h107 h109 h120
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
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
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have u106 := (R (R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107) u109 109)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2472568 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3829,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z906,(R u92 Z1633 92),(R u101 Z2729 101)⟩,⟨⟨Z287,Z3943,Z287,Z287⟩,Z1103,(R u37 Z1907 37),(R u57 Z3010 57)⟩,⟨⟨Z512,Z4019,Z512,Z512⟩,Z1355,Z2242,Z3337⟩,⟨⟨Z754,Z4113,Z754,Z754⟩,Z1516,Z2562,Z3589⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R u65 Z64 65),(R u65 Z64 65)⟩,Z935,(R u106 Z1749 106),Z2786⟩,⟨⟨(R u71 Z330 71),Z3962,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1165 71),(R u101 Z1940 101),(R u64 Z3162 64)⟩,⟨⟨Z599,Z4039,Z599,Z599⟩,(R u92 Z1426 92),(R Z2299 u41 41),Z3394⟩,⟨⟨Z783,(R Z4141 u107 107),Z783,Z783⟩,Z1537,Z2618,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3902,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z971,Z1818,Z2843⟩,⟨⟨(R u71 Z368 71),Z3981,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u56 Z1201 56),Z2048,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z665,Z4059,Z665,Z665⟩,(R u92 Z1442 92),Z2382,Z3458⟩,⟨⟨(R u1 Z814 1),Z4161,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1554,(R u56 Z2652 56),Z3691⟩⟩,⟨⟨⟨Z186,(R Z3924 u107 107),Z186,Z186⟩,Z1032,Z1863,(R u57 Z2920 57)⟩,⟨⟨(R u106 Z479 106),Z4000,(R u106 Z479 106),(R u106 Z479 106)⟩,(R u57 Z1253 57),(R (R u106 Z2169 106) u122 122),(R u64 (R u56 Z3281 56) 64)⟩,⟨⟨(R u7 Z710 7),Z4079,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1499 u89 89) u125 125),Z2463,Z3524⟩,⟨Z876,Z1586,Z2675,Z3776⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),Z3835,(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97)⟩,Z910,(R u92 Z1643 92),Z2753⟩,⟨⟨Z293,Z3948,Z293,Z293⟩,Z1120,(R u37 Z1912 37),(R u57 Z3014 57)⟩,⟨⟨Z546,Z4024,Z546,Z546⟩,(R Z1364 u28 28),(R u106 Z2260 106),Z3352⟩,⟨⟨Z764,Z4119,Z764,Z764⟩,Z1520,Z2567,Z3608⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,(R u65 Z68 65),(R u65 Z68 65)⟩,Z944,(R u106 Z1755 106),Z2798⟩,⟨⟨Z334,Z3966,Z334,Z334⟩,(R u71 Z1172 71),(R u37 (R u7 Z1971 7) 37),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z609,Z4044,Z609,Z609⟩,(R u92 Z1430 92),Z2349,Z3408⟩,⟨⟨Z794,(R Z4146 u107 107),Z794,Z794⟩,Z1541,Z2627,Z3653⟩⟩,⟨⟨⟨Z157,Z3906,Z157,Z157⟩,(R Z994 u28 28),Z1828,(R Z2856 u120 120)⟩,⟨⟨(R u1 Z389 1),Z3985,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1219,(R Z2058 u120 120),(R u64 Z3268 64)⟩,⟨⟨Z678,Z4064,Z678,Z678⟩,(R u92 Z1446 92),Z2395,Z3477⟩,⟨(R u65 Z840 65),Z1559,Z2656,Z3722⟩⟩,⟨⟨⟨Z190,Z3929,Z190,Z190⟩,Z1051,Z1869,(R u57 Z2927 57)⟩,⟨⟨(R u106 Z485 106),Z4005,(R u106 Z485 106),(R u106 Z485 106)⟩,(R Z1309 u28 28),(R Z2194 u41 41),Z3317⟩,⟨⟨(R u7 Z719 7),Z4093,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1503,Z2483,Z3534⟩,⟨Z880,Z1591,Z2682,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,Z916,(R u37 (R u1 Z1672 1) 37),(R u56 Z2764 56)⟩,⟨⟨(R u7 Z315 7),Z3953,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1126,(R u101 Z1932 101),(R u92 Z3098 92)⟩,⟨⟨(R Z569 u28 28),Z4029,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u92 Z1372 92),(R u106 Z2264 106),Z3373⟩,⟨⟨Z771,Z4123,Z771,Z771⟩,Z1529,(R (R Z2588 u113 113) u122 122),Z3616⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,Z952,Z1765,(R Z2802 u120 120)⟩,⟨⟨(R u7 Z340 7),(R Z3972 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u56 Z1189 56),(R u101 (R u71 Z1997 71) 101),Z3211⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z4049,(R (R (R Z647 u69 69) u73 73) u109 109),(R (R (R Z647 u69 69) u73 73) u109 109)⟩,(R u92 Z1434 92),(R u106 Z2368 106),Z3433⟩,⟨⟨Z799,Z4151,Z799,Z799⟩,Z1545,(R Z2643 u113 113),Z3660⟩⟩,⟨⟨⟨Z161,Z3910,Z161,Z161⟩,(R u92 Z1005 92),Z1840,(R u64 (R u56 Z2874 56) 64)⟩,⟨⟨Z443,(R Z3991 u107 107),Z443,Z443⟩,(R Z1231 u120 120),(R u106 (R u105 Z2145 105) 106),(R u64 (R u56 Z3272 56) 64)⟩,⟨⟨Z685,Z4069,Z685,Z685⟩,Z1470,(R (R Z2430 u107 107) u109 109),Z3508⟩,⟨Z864,Z1566,(R u56 Z2660 56),Z3746⟩⟩,⟨⟨⟨Z261,Z3935,Z261,Z261⟩,Z1064,(R u37 Z1880 37),(R u57 Z2950 57)⟩,⟨⟨Z494,Z4010,Z494,Z494⟩,Z1313,Z2228,Z3322⟩,⟨⟨Z728,Z4103,Z728,Z728⟩,Z1507,(R Z2487 u128 128),Z3568⟩,⟨Z891,Z1597,Z2689,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3862,(R u1 Z43 1),(R u1 Z43 1)⟩,Z922,Z1728,(R u56 Z2769 56)⟩,⟨⟨(R u71 Z320 71),Z3958,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1137 7),(R u101 Z1936 101),(R u57 Z3118 57)⟩,⟨⟨Z583,Z4034,Z583,Z583⟩,(R u92 Z1422 92),Z2268,Z3385⟩,⟨⟨Z776,Z4129,Z776,Z776⟩,Z1533,(R Z2593 u122 122),Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3898,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z964,Z1791,(R u56 Z2807 56)⟩,⟨⟨(R u71 Z364 71),Z3977,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u56 Z1197 56),(R u56 Z2028 56),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z654,Z4054,Z654,Z654⟩,(R u92 Z1438 92),(R u106 Z2372 106),Z3439⟩,⟨⟨Z804,Z4156,Z804,Z804⟩,Z1550,(R u56 Z2648 56),Z3666⟩⟩,⟨⟨⟨Z180,Z3917,Z180,Z180⟩,Z1019,Z1850,(R u57 Z2915 57)⟩,⟨⟨Z454,Z3996,Z454,Z454⟩,(R u57 Z1244 57),(R u106 (R u105 Z2152 105) 106),(R u64 Z3277 64)⟩,⟨⟨Z701,Z4074,Z701,Z701⟩,(R (R Z1495 u89 89) u125 125),Z2444,Z3514⟩,⟨Z869,Z1580,(R u56 Z2664 56),Z3760⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3939,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1073 u69 69),(R u101 Z1896 101),(R u57 Z3000 57)⟩,⟨⟨Z500,Z4015,Z500,Z500⟩,(R u92 Z1328 92),Z2232,Z3328⟩,⟨⟨(R u71 Z742 71),Z4108,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1511,(R u57 Z2499 57),Z3574⟩,⟨Z899,Z1606,(R Z2698 u120 120),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,Z907,Z1635,(R u101 Z2736 101)⟩,⟨⟨Z288,Z3944,Z288,Z288⟩,Z1105,(R u37 Z1908 37),(R u57 Z3011 57)⟩,⟨⟨(R (R Z541 u73 73) u107 107),Z4020,(R (R Z541 u73 73) u107 107),(R (R Z541 u73 73) u107 107)⟩,Z1358,Z2243,Z3339⟩,⟨⟨Z758,(R Z4116 u107 107),Z758,Z758⟩,Z1517,Z2563,Z3591⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R u65 Z65 65),(R u65 Z65 65)⟩,Z938,Z1750,Z2788⟩,⟨⟨(R u71 Z331 71),Z3963,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1167 71),(R u101 Z1941 101),Z3183⟩,⟨⟨Z602,Z4040,Z602,Z602⟩,(R u92 Z1427 92),Z2329,Z3401⟩,⟨⟨Z787,(R Z4142 u107 107),Z787,Z787⟩,Z1538,Z2619,Z3645⟩⟩,⟨⟨⟨Z141,Z3903,Z141,Z141⟩,Z973,Z1820,Z2847⟩,⟨⟨(R u71 Z369 71),Z3982,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1209,Z2050,(R u64 Z3265 64)⟩,⟨⟨Z675,Z4060,Z675,Z675⟩,(R u92 Z1443 92),Z2388,Z3463⟩,⟨⟨(R u1 Z817 1),Z4165,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1555,(R u56 Z2653 56),Z3716⟩⟩,⟨⟨⟨Z187,Z3925,Z187,Z187⟩,(R Z1046 u5 5),Z1865,(R u57 Z2922 57)⟩,⟨⟨(R u106 Z481 106),Z4001,(R u106 Z481 106),(R u106 Z481 106)⟩,(R u57 Z1254 57),Z2179,(R u64 (R u56 Z3282 56) 64)⟩,⟨⟨(R u7 Z713 7),Z4081,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1500,Z2465,Z3528⟩,⟨Z877,Z1588,Z2676,Z3778⟩⟩⟩,⟨⟨⟨⟨Z35,Z3837,Z35,Z35⟩,Z911,(R u92 Z1644 92),(R u56 Z2754 56)⟩,⟨⟨(R Z295 u69 69),Z3949,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1121,(R u37 Z1913 37),(R u57 Z3015 57)⟩,⟨⟨Z548,(R Z4026 u107 107),Z548,Z548⟩,(R Z1365 u28 28),(R u106 Z2261 106),Z3353⟩,⟨⟨Z765,Z4120,Z765,Z765⟩,Z1524,Z2579,Z3610⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,(R u65 Z69 65),(R u65 Z69 65)⟩,Z945,(R u106 Z1756 106),Z2799⟩,⟨⟨(R u7 Z335 7),Z3968,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u71 Z1174 71),(R u37 (R u7 Z1973 7) 37),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨Z612,Z4045,Z612,Z612⟩,(R u92 Z1431 92),(R Z2351 u42 42),Z3410⟩,⟨⟨Z795,Z4147,Z795,Z795⟩,Z1542,Z2630,Z3654⟩⟩,⟨⟨⟨Z158,Z3907,Z158,Z158⟩,(R Z995 u28 28),Z1831,(R u64 (R u56 Z2861 56) 64)⟩,⟨⟨(R Z410 u41 41),Z3987,(R Z410 u41 41),(R Z410 u41 41)⟩,Z1220,(R Z2060 u120 120),(R u64 (R u56 Z3269 56) 64)⟩,⟨⟨Z679,Z4065,Z679,Z679⟩,Z1447,Z2401,Z3500⟩,⟨(R u65 Z843 65),Z1560,Z2657,Z3724⟩⟩,⟨⟨⟨Z191,Z3930,Z191,Z191⟩,Z1054,Z1870,(R u57 (R Z2929 u41 41) 57)⟩,⟨⟨(R u106 Z486 106),Z4006,(R u106 Z486 106),(R u106 Z486 106)⟩,(R Z1310 u28 28),Z2195,Z3318⟩,⟨⟨(R u7 Z722 7),Z4097,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1504,(R Z2484 u128 128),Z3563⟩,⟨Z881,Z1592,Z2683,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3858,(R u1 Z39 1),(R u1 Z39 1)⟩,Z917,(R u37 (R u1 Z1678 1) 37),(R u56 Z2765 56)⟩,⟨⟨(R u7 Z316 7),Z3954,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1127,(R u101 Z1933 101),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R Z570 u28 28),Z4031,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u92 Z1373 92),(R u106 Z2265 106),Z3375⟩,⟨⟨Z772,Z4126,Z772,Z772⟩,Z1530,(R (R Z2589 u113 113) u122 122),Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3895,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z956,Z1773,(R Z2803 u120 120)⟩,⟨⟨(R u7 Z343 7),Z3973,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1193,(R u101 (R u71 Z1999 71) 101),(R u64 Z3220 64)⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u109 109),Z4050,(R (R (R Z651 u69 69) u73 73) u109 109),(R (R (R Z651 u69 69) u73 73) u109 109)⟩,(R u92 Z1435 92),Z2369,Z3434⟩,⟨⟨Z800,Z4152,Z800,Z800⟩,Z1546,(R (R Z2644 u113 113) u123 123),Z3661⟩⟩,⟨⟨⟨Z163,Z3913,Z163,Z163⟩,(R u92 Z1011 92),Z1842,(R u64 (R u56 Z2879 56) 64)⟩,⟨⟨Z446,Z3992,Z446,Z446⟩,(R Z1233 u120 120),(R u106 (R u105 Z2147 105) 106),(R u64 (R u56 Z3273 56) 64)⟩,⟨⟨Z690,(R Z4071 u107 107),Z690,Z690⟩,Z1472,(R (R Z2434 u107 107) u109 109),Z3509⟩,⟨Z865,Z1571,Z2661,Z3752⟩⟩,⟨⟨⟨Z264,Z3936,Z264,Z264⟩,Z1067,(R u37 (R Z1888 u5 5) 37),(R u57 Z2951 57)⟩,⟨⟨Z496,Z4011,Z496,Z496⟩,(R Z1314 u28 28),Z2229,Z3324⟩,⟨⟨(R u71 Z733 71),Z4104,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1508,(R u57 Z2490 57),Z3569⟩,⟨Z894,Z1598,Z2693,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3863,(R u1 Z44 1),(R u1 Z44 1)⟩,Z924,Z1731,Z2771⟩,⟨⟨(R u71 Z321 71),Z3959,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1141 7),(R u101 Z1937 101),(R u57 Z3123 57)⟩,⟨⟨(R u92 Z584 92),Z4035,(R u92 Z584 92),(R u92 Z584 92)⟩,(R u92 Z1423 92),Z2269,Z3386⟩,⟨⟨Z777,Z4130,Z777,Z777⟩,Z1534,Z2594,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3899,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z966,(R (R Z1813 u97 97) u107 107),(R u56 Z2811 56)⟩,⟨⟨(R u71 Z365 71),Z3978,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u56 Z1198 56),Z2029,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z659,Z4055,Z659,Z659⟩,(R u92 Z1439 92),(R u106 Z2373 106),Z3451⟩,⟨⟨Z805,Z4157,Z805,Z805⟩,Z1551,Z2649,Z3668⟩⟩,⟨⟨⟨Z182,Z3919,Z182,Z182⟩,Z1023,Z1856,(R u57 Z2916 57)⟩,⟨⟨Z457,Z3997,Z457,Z457⟩,(R u57 Z1245 57),(R u106 Z2154 106),(R u64 (R u56 Z3278 56) 64)⟩,⟨⟨Z702,Z4076,Z702,Z702⟩,(R (R Z1496 u89 89) u125 125),(R u64 Z2452 64),Z3515⟩,⟨Z871,Z1581,(R u56 Z2665 56),Z3762⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3940,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1076,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),(R u57 Z3001 57)⟩,⟨⟨Z503,Z4016,Z503,Z503⟩,(R (R Z1339 u89 89) u122 122),Z2233,Z3331⟩,⟨⟨(R u71 Z745 71),Z4109,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1512,(R u57 Z2503 57),Z3577⟩,⟨Z902,Z1608,(R Z2699 u120 120),Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3832,(R u65 Z22 65),(R u65 Z22 65)⟩,Z908,(R u92 Z1637 92),(R u101 Z2742 101)⟩,⟨⟨Z290,Z3945,Z290,Z290⟩,Z1107,(R u37 Z1910 37),(R u57 Z3012 57)⟩,⟨⟨(R (R Z543 u73 73) u107 107),Z4022,(R (R Z543 u73 73) u107 107),(R (R Z543 u73 73) u107 107)⟩,(R Z1362 u28 28),(R Z2244 u42 42),Z3341⟩,⟨⟨Z759,(R Z4117 u107 107),Z759,Z759⟩,Z1518,Z2564,Z3593⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R u65 Z66 65),(R u65 Z66 65)⟩,Z940,(R u106 Z1752 106),Z2796⟩,⟨⟨(R u71 Z332 71),Z3964,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1169 71),Z1957,Z3204⟩,⟨⟨Z605,(R Z4042 u107 107),Z605,Z605⟩,(R u92 Z1428 92),Z2333,Z3403⟩,⟨⟨Z788,(R Z4144 u107 107),Z788,Z788⟩,Z1539,Z2620,Z3651⟩⟩,⟨⟨⟨Z155,Z3904,Z155,Z155⟩,Z977,Z1822,Z2850⟩,⟨⟨(R u71 Z370 71),Z3983,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1210,Z2052,(R u64 (R u56 Z3266 56) 64)⟩,⟨⟨Z676,Z4062,Z676,Z676⟩,(R u92 Z1444 92),Z2389,Z3469⟩,⟨⟨(R u1 Z823 1),Z4166,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1556,(R u56 Z2654 56),Z3718⟩⟩,⟨⟨⟨Z188,Z3926,Z188,Z188⟩,(R Z1049 u5 5),Z1866,(R u57 Z2923 57)⟩,⟨⟨(R u106 Z482 106),Z4002,(R u106 Z482 106),(R u106 Z482 106)⟩,Z1288,(R Z2191 u41 41),(R u64 Z3283 64)⟩,⟨⟨(R u7 Z714 7),(R Z4087 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1501,Z2470,Z3530⟩,⟨Z878,Z1589,Z2677,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3840,(R u1 Z36 1),(R u1 Z36 1)⟩,Z912,(R Z1656 u128 128),(R u56 Z2757 56)⟩,⟨⟨(R Z296 u69 69),Z3950,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1123,(R u37 Z1914 37),Z3052⟩,⟨⟨Z557,Z4027,Z557,Z557⟩,(R Z1366 u28 28),(R u106 Z2262 106),Z3357⟩,⟨⟨Z769,Z4121,Z769,Z769⟩,Z1527,Z2580,Z3614⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R u65 Z71 65),(R u65 Z71 65)⟩,Z947,(R u106 Z1758 106),(R Z2800 u120 120)⟩,⟨⟨(R u7 Z338 7),Z3969,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1175 71),(R u37 (R u7 Z1974 7) 37),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨Z615,Z4047,Z615,Z615⟩,(R u92 Z1432 92),(R u106 Z2366 106),Z3412⟩,⟨⟨Z797,Z4148,Z797,Z797⟩,Z1543,(R (R Z2641 u113 113) u123 123),Z3656⟩⟩,⟨⟨⟨Z159,Z3908,Z159,Z159⟩,(R Z996 u28 28),Z1833,(R u56 Z2863 56)⟩,⟨⟨Z440,Z3988,Z440,Z440⟩,Z1222,(R Z2061 u120 120),(R u64 Z3270 64)⟩,⟨⟨Z681,Z4067,Z681,Z681⟩,Z1468,Z2406,Z3501⟩,⟨(R u65 Z849 65),Z1564,(R u56 Z2658 56),Z3726⟩⟩,⟨⟨⟨Z192,Z3933,Z192,Z192⟩,Z1056,(R u37 Z1873 37),(R u57 Z2947 57)⟩,⟨⟨(R Z487 u73 73),Z4007,(R Z487 u73 73),(R Z487 u73 73)⟩,(R Z1311 u28 28),(R Z2196 u41 41),Z3319⟩,⟨⟨(R u7 Z723 7),Z4099,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1505,(R Z2485 u128 128),Z3564⟩,⟨Z882,Z1594,Z2687,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3859,(R u1 Z40 1),(R u1 Z40 1)⟩,Z919,Z1712,(R u56 Z2766 56)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3955,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1128,(R u101 Z1934 101),(R u57 Z3110 57)⟩,⟨⟨(R Z571 u28 28),Z4032,(R Z571 u28 28),(R Z571 u28 28)⟩,(R (R Z1393 u89 89) u123 123),Z2266,Z3382⟩,⟨⟨Z774,Z4127,Z774,Z774⟩,Z1531,(R (R Z2591 u113 113) u122 122),Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3896,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z958,Z1787,(R Z2805 u120 120)⟩,⟨⟨Z360,Z3974,Z360,Z360⟩,Z1194,(R u101 (R u71 Z2000 71) 101),Z3237⟩,⟨⟨Z652,Z4051,Z652,Z652⟩,(R u92 Z1436 92),Z2370,Z3436⟩,⟨⟨Z802,Z4153,Z802,Z802⟩,Z1547,(R (R Z2646 u113 113) u123 123),Z3663⟩⟩,⟨⟨⟨Z164,Z3915,Z164,Z164⟩,(R u92 Z1014 92),Z1843,(R u56 Z2882 56)⟩,⟨⟨Z451,Z3993,Z451,Z451⟩,(R u57 Z1239 57),(R u106 (R u105 Z2148 105) 106),(R u64 (R u56 Z3275 56) 64)⟩,⟨⟨Z699,Z4072,Z699,Z699⟩,Z1475,Z2435,Z3510⟩,⟨Z866,Z1572,Z2662,Z3756⟩⟩,⟨⟨⟨Z265,Z3937,Z265,Z265⟩,(R Z1070 u69 69),(R u101 Z1889 101),(R u57 Z2953 57)⟩,⟨⟨Z497,Z4012,Z497,Z497⟩,(R u92 Z1325 92),Z2230,Z3325⟩,⟨⟨(R u71 Z739 71),(R Z4106 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1509,(R u57 Z2493 57),Z3570⟩,⟨Z895,Z1600,(R Z2695 u120 120),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3864,(R u1 Z45 1),(R u1 Z45 1)⟩,Z926,(R Z1734 u42 42),Z2772⟩,⟨⟨(R u71 Z327 71),Z3960,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1146 7),(R u101 Z1938 101),(R u57 Z3124 57)⟩,⟨⟨(R u92 Z588 92),Z4036,(R u92 Z588 92),(R u92 Z588 92)⟩,(R u92 Z1424 92),(R Z2274 u107 107),Z3388⟩,⟨⟨Z780,Z4131,Z780,Z780⟩,Z1535,Z2615,Z3639⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3900,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z968,(R Z1814 u97 97),(R u56 Z2813 56)⟩,⟨⟨(R u71 Z366 71),Z3979,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1199,(R u56 Z2030 56),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z663,(R Z4057 u107 107),Z663,Z663⟩,(R u92 Z1440 92),(R u106 Z2374 106),Z3454⟩,⟨⟨Z809,Z4159,Z809,Z809⟩,Z1552,Z2650,Z3679⟩⟩,⟨⟨⟨Z183,Z3920,Z183,Z183⟩,Z1025,Z1857,(R u57 Z2918 57)⟩,⟨⟨(R Z462 u42 42),Z3998,(R Z462 u42 42),(R Z462 u42 42)⟩,(R u57 Z1248 57),(R u106 Z2158 106),(R u64 (R u56 Z3279 56) 64)⟩,⟨⟨Z703,Z4077,Z703,Z703⟩,(R Z1497 u125 125),(R u64 Z2454 64),Z3519⟩,⟨Z873,Z1582,(R u56 Z2666 56),Z3763⟩⟩,⟨⟨⟨Z284,Z3941,Z284,Z284⟩,Z1098,Z1905,(R u57 Z3002 57)⟩,⟨⟨Z505,Z4017,Z505,Z505⟩,Z1341,Z2240,Z3333⟩,⟨⟨(R u71 Z746 71),Z4111,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1513,Z2541,Z3578⟩,⟨Z903,Z1609,Z2700,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3833,(R u65 Z26 65),(R u65 Z26 65)⟩,Z909,(R u92 Z1638 92),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z292,Z3946,Z292,Z292⟩,Z1109,(R u37 Z1911 37),(R u57 Z3013 57)⟩,⟨⟨(R (R Z545 u73 73) u107 107),Z4023,(R (R Z545 u73 73) u107 107),(R (R Z545 u73 73) u107 107)⟩,(R Z1363 u28 28),(R Z2249 u42 42),Z3351⟩,⟨⟨Z761,Z4118,Z761,Z761⟩,Z1519,Z2565,Z3601⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,Z943,(R u106 Z1753 106),Z2797⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3965,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1171 71),(R u37 (R u7 Z1962 7) 37),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z606,Z4043,Z606,Z606⟩,(R u92 Z1429 92),Z2339,Z3405⟩,⟨⟨Z791,(R Z4145 u107 107),Z791,Z791⟩,Z1540,Z2626,Z3652⟩⟩,⟨⟨⟨Z156,Z3905,Z156,Z156⟩,(R Z992 u28 28),Z1827,(R Z2855 u120 120)⟩,⟨⟨Z386,Z3984,Z386,Z386⟩,Z1213,Z2055,(R u64 Z3267 64)⟩,⟨⟨Z677,Z4063,Z677,Z677⟩,(R u92 Z1445 92),Z2394,Z3472⟩,⟨⟨Z833,Z4167,Z833,Z833⟩,Z1558,Z2655,Z3721⟩⟩,⟨⟨⟨Z189,Z3928,Z189,Z189⟩,Z1050,Z1868,(R u57 Z2925 57)⟩,⟨⟨(R u106 Z484 106),Z4003,(R u106 Z484 106),(R u106 Z484 106)⟩,Z1305,(R Z2193 u41 41),(R u64 (R u56 Z3284 56) 64)⟩,⟨⟨(R u7 Z716 7),Z4089,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1502,(R Z2482 u128 128),Z3531⟩,⟨Z879,Z1590,Z2681,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3841,(R u1 Z37 1),(R u1 Z37 1)⟩,Z914,(R u37 (R u1 Z1666 1) 37),Z2760⟩,⟨⟨(R u7 Z306 7),(R Z3952 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1125,Z1931,(R Z3076 u28 28)⟩,⟨⟨(R Z567 u28 28),Z4028,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1367,(R u106 Z2263 106),Z3372⟩,⟨⟨Z770,Z4122,Z770,Z770⟩,Z1528,Z2583,Z3615⟩⟩,⟨⟨⟨Z87,Z3880,Z87,Z87⟩,Z950,(R Z1761 u97 97),(R Z2801 u120 120)⟩,⟨⟨(R u7 Z339 7),Z3970,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1182,(R u101 (R u71 Z1988 71) 101),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z628,Z4048,Z628,Z628⟩,(R u92 Z1433 92),(R u106 Z2367 106),Z3432⟩,⟨⟨Z798,Z4150,Z798,Z798⟩,Z1544,(R (R Z2642 u113 113) u123 123),Z3658⟩⟩,⟨⟨⟨Z160,Z3909,Z160,Z160⟩,(R u92 Z1001 92),Z1839,(R u64 (R u56 Z2868 56) 64)⟩,⟨⟨Z441,Z3989,Z441,Z441⟩,Z1225,(R u106 (R u105 Z2144 105) 106),(R u64 Z3271 64)⟩,⟨⟨Z682,Z4068,Z682,Z682⟩,Z1469,Z2418,Z3505⟩,⟨(R (R Z859 u89 89) u113 113),Z1565,(R u56 Z2659 56),Z3733⟩⟩,⟨⟨⟨Z247,Z3934,Z247,Z247⟩,Z1058,(R u37 Z1879 37),(R u57 Z2948 57)⟩,⟨⟨Z493,(R Z4009 u107 107),Z493,Z493⟩,(R Z1312 u28 28),Z2223,Z3321⟩,⟨⟨(R u7 Z725 7),Z4101,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1506,(R Z2486 u128 128),Z3566⟩,⟨Z884,Z1595,Z2688,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3861,(R u1 Z42 1),(R u1 Z42 1)⟩,Z921,Z1724,(R u56 Z2768 56)⟩,⟨⟨(R u71 Z319 71),Z3957,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1135 7),(R u101 Z1935 101),(R u57 Z3112 57)⟩,⟨⟨(R Z572 u28 28),Z4033,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u92 Z1421 92),Z2267,Z3384⟩,⟨⟨Z775,Z4128,Z775,Z775⟩,Z1532,(R (R Z2592 u113 113) u122 122),Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3897,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z961,Z1788,Z2806⟩,⟨⟨(R u71 Z363 71),Z3975,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u56 Z1195 56),Z2011,Z3257⟩,⟨⟨Z653,Z4053,Z653,Z653⟩,(R u92 Z1437 92),Z2371,Z3437⟩,⟨⟨Z803,Z4155,Z803,Z803⟩,Z1549,Z2647,Z3665⟩⟩,⟨⟨⟨Z179,Z3916,Z179,Z179⟩,(R u92 Z1016 92),Z1844,(R u57 Z2914 57)⟩,⟨⟨Z452,Z3994,Z452,Z452⟩,(R u57 Z1242 57),(R u106 (R u105 Z2150 105) 106),(R u64 Z3276 64)⟩,⟨⟨Z700,Z4073,Z700,Z700⟩,Z1487,(R u64 Z2443 64),Z3512⟩,⟨Z868,Z1577,Z2663,Z3757⟩⟩,⟨⟨⟨Z267,Z3938,Z267,Z267⟩,(R Z1072 u69 69),(R u101 Z1892 101),(R u57 Z2955 57)⟩,⟨⟨Z499,Z4014,Z499,Z499⟩,(R u92 Z1326 92),Z2231,Z3327⟩,⟨⟨(R u71 Z740 71),Z4107,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1510,(R u57 Z2497 57),Z3572⟩,⟨Z897,Z1604,(R Z2696 u120 120),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3866,(R u65 Z63 65),(R u65 Z63 65)⟩,Z932,(R Z1737 u42 42),Z2784⟩,⟨⟨(R u71 Z328 71),Z3961,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1163 71),(R u101 Z1939 101),Z3158⟩,⟨⟨Z594,Z4038,Z594,Z594⟩,(R u92 Z1425 92),(R u37 Z2278 37),Z3390⟩,⟨⟨Z782,(R Z4140 u107 107),Z782,Z782⟩,Z1536,Z2616,Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3901,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z970,(R (R Z1817 u97 97) u107 107),Z2832⟩,⟨⟨(R u71 Z367 71),Z3980,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u56 Z1200 56),Z2033,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z664,Z4058,Z664,Z664⟩,(R u92 Z1441 92),Z2375,Z3456⟩,⟨⟨Z811,Z4160,Z811,Z811⟩,Z1553,Z2651,Z3689⟩⟩,⟨⟨⟨Z185,(R Z3923 u107 107),Z185,Z185⟩,Z1028,Z1860,(R u57 Z2919 57)⟩,⟨⟨Z477,Z3999,Z477,Z477⟩,(R u57 Z1251 57),(R u106 Z2161 106),(R u64 Z3280 64)⟩,⟨⟨Z704,Z4078,Z704,Z704⟩,(R (R Z1498 u89 89) u125 125),Z2457,Z3521⟩,⟨Z875,Z1583,Z2667,Z3775⟩⟩,⟨⟨⟨Z285,Z3942,Z285,Z285⟩,Z1102,(R u37 Z1906 37),(R u57 Z3003 57)⟩,⟨⟨Z509,Z4018,Z509,Z509⟩,Z1353,Z2241,Z3335⟩,⟨⟨(R u71 Z751 71),Z4112,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1514,Z2551,Z3579⟩,⟨Z905,(R Z1627 u28 28),Z2722,Z3828⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
