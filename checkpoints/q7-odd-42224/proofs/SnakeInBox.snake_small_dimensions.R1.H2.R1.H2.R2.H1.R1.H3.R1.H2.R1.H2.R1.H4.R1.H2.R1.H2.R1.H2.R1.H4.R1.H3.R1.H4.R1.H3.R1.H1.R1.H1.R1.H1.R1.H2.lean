import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s2287719 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 141304358772929) (lf 286739) (lf 286739)) (node (lf 6375858207) (lf 105564391079976) (lf 6375858207) (lf 6375858207)) (lf 101167352037526) (lf 53332555816989)) (node (node (lf 7379382255801213173892) (lf 3211559) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 29140078370853) (lf 13423370312) (lf 29140078370853) (lf 29140078370853)) (lf 96114251527134608856825886) (lf 876643)) (node (node (lf 1220629) (lf 3260747) (lf 1220629) (lf 1220629)) (lf 8560118009301034123400) (lf 12101532530700077006856) (lf 16040960235)) (node (node (lf 119309428007063) (lf 3506545) (lf 119309428007063) (lf 119309428007063)) (lf 62125695688745) (lf 123709085556937) (lf 9445818464107210014928))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 35736342732825) (lf 13892943916) (lf 35736342732825) (lf 35736342732825)) (lf 94905178124558541550600218) (lf 53332690034775)) (node (node (lf 95118293049477) (lf 3457325) (lf 95118293049477) (lf 95118293049477)) (node (lf 1368103) (lf 15033172047) (lf 1368103) (lf 1368103)) (lf 106115288670369) (lf 61029808136231)) (node (node (lf 86321931657363) (lf 3473751) (lf 86321931657363) (lf 86321931657363)) (lf 102816082649251) (lf 1679555) (lf 16175177933)) (node (node (lf 50031738740763) (lf 3506559) (lf 50031738740763) (lf 50031738740763)) (lf 132503030849709) (lf 6107619411) (lf 8523817079))) (node (node (node (lf 7231862348606289805445) (lf 3211535) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 123705863954585) (lf 15435874356) (lf 123705863954585) (lf 123705863954585)) (lf 35738221977629) (lf 140202699612319)) (node (node (lf 1187857) (lf 3506487) (lf 1187857) (lf 1187857)) (node (lf 127005875314855) (lf 131956428636256) (lf 127005875314855) (lf 127005875314855)) (lf 5167980613) (lf 8121032807)) (node (node (lf 84022336846697872777953286) (lf 3490145) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 103915460059301) (lf 7315496973) (lf 132507192090855)) (node (node (lf 981886983952621714) (lf 1106040) (lf 981886983952621714) (lf 981886983952621714)) (lf 3691421747) (lf 12618104419007622332438) (lf 8523833435))) (node (node (node (lf 40134926016521) (lf 3473689) (lf 40134926016521) (lf 40134926016521)) (node (lf 2885984291) (lf 105565599039546) (lf 2885984291) (lf 2885984291)) (lf 35738356244527) (lf 1585320401323032608)) (node (node (lf 14026940553) (lf 3506497) (lf 14026940553) (lf 14026940553)) (lf 10920940892388331913224) (lf 127008023060679) (lf 62129453998121)) (node (node (lf 1253401) (lf 3441003) (lf 1253401) (lf 1253401)) (lf 4228243495) (lf 909391) (lf 62129856913489)) (node (node (lf 6936696433977169445004) (lf 139648178307096) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1499191) (lf 123159866687640) (lf 14093884496544902529086)))) (node (node (node (node (lf 1335429) (lf 141303419248833) (lf 1335429) (lf 1335429)) (node (lf 14966595743) (lf 11274977320) (lf 14966595743) (lf 14966595743)) (lf 101717107875993) (lf 53332555702301)) (node (node (lf 24740957921293) (lf 3326247) (lf 24740957921293) (lf 24740957921293)) (node (lf 3557105701) (lf 15033172035) (lf 3557105701) (lf 3557105701)) (lf 35738356260897) (lf 7181459491)) (node (node (lf 46731190509587) (lf 3178833) (lf 46731190509587) (lf 46731190509587)) (lf 32438613270563) (lf 128107668906183) (lf 1941613)) (node (node (lf 6789122479188201341064) (lf 3424627) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 62125695672361) (lf 123709085556881) (lf 9445818463007429755056))) (node (node (node (lf 4630814725) (lf 3514795) (lf 4630814725) (lf 4630814725)) (node (lf 53330676293661) (lf 11543707692) (lf 53330676293661) (lf 53330676293661)) (lf 12617998490) (lf 69825364451415)) (node (node (lf 918820095555379332) (lf 3244337) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 56628003282983) (lf 1695864) (lf 56628003282983) (lf 56628003282983)) (lf 1153027620096901280) (lf 108203214755541699262988326)) (node (node (lf 85771907383428) (lf 3391835) (lf 85771907383428) (lf 85771907383428)) (lf 1053937981860438178) (lf 1794243) (lf 1080994218401956012)) (node (node (lf 102815008792731) (lf 11543830572) (lf 102815008792731) (lf 102815008792731)) (lf 106114751766697) (lf 46734814781461) (lf 8523800679))) (node (node (node (lf 581639) (lf 3326223) (lf 581639) (lf 581639)) (node (lf 123705863938201) (lf 102266795671606) (lf 123705863938201) (lf 123705863938201)) (lf 106115557187757) (lf 9371954918370892693662)) (node (node (lf 3288473609) (lf 3440955) (lf 3288473609) (lf 3288473609)) (node (lf 6715398561535624495238) (lf 15436021862) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 46734412128261) (lf 62129454243913)) (node (node (lf 118207768879251) (lf 3391845) (lf 118207768879251) (lf 118207768879251)) (lf 8707709976289488486564) (lf 15906513101) (lf 132507192058031)) (node (node (lf 85835946946058649289785356) (lf 10200973336) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 3959873587) (lf 122609976533143) (lf 2105581))) (node (node (node (lf 79791760605864921497911300) (lf 3244315) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6644129827) (lf 126456320278586) (lf 6644129827) (lf 6644129827)) (lf 35738356211743) (lf 123710025179345)) (node (node (lf 7674638256168252833928) (lf 3211591) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 128104447402149) (lf 1646665) (lf 132506789159081)) (node (node (lf 10330320810210796666888) (lf 3244397) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11879702699) (lf 1958095) (lf 62129454063665)) (node (node (lf 8117414155484147122316) (lf 102265050841116) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 65424633159703) (lf 6376104027) (lf 115457101795695841518534718)))) (node (node (node (node (lf 1335443) (lf 3195139) (lf 1335443) (lf 1335443)) (node (lf 1318945) (lf 131952670539816) (lf 1318945) (lf 1318945)) (lf 101717040758936) (lf 123709890977949)) (node (node (lf 42334217674757) (lf 3457321) (lf 42334217674757) (lf 42334217674757)) (node (lf 3020201989) (lf 1597560) (lf 3020201989) (lf 3020201989)) (lf 1441187619047702576) (lf 7315431461)) (node (node (lf 46731190542357) (lf 3391829) (lf 46731190542357) (lf 46731190542357)) (lf 10994736874783114616866) (lf 8560262142083443769540) (lf 7584194637)) (node (node (lf 7969822190145161576584) (lf 3187075) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 35737416572945) (lf 132505178546321) (lf 974899))) (node (node (node (lf 11074084997) (lf 3211529) (lf 11074084997) (lf 11074084997)) (node (lf 53330676293649) (lf 12885426228) (lf 53330676293649) (lf 53330676293649)) (lf 1548349) (lf 123710025195735)) (node (node (lf 253969) (lf 3424565) (lf 253969) (lf 253969)) (node (lf 56628540203047) (lf 16107044948) (lf 56628540203047) (lf 56628540203047)) (lf 565315) (lf 130857454854342)) (node (node (lf 30238247673875) (lf 3244383) (lf 30238247673875) (lf 30238247673875)) (lf 59926403964941) (lf 1679437) (lf 69826572574823)) (node (node (lf 120409073885339) (lf 12886007872) (lf 120409073885339) (lf 120409073885339)) (lf 132504104607917) (lf 1531270608053633044) (lf 7986798647))) (node (node (node (lf 1630343) (lf 3490067) (lf 1630343) (lf 1630343)) (node (lf 106113677861009) (lf 13893025846) (lf 106113677861009) (lf 106113677861009)) (lf 12685107373) (lf 53332690051105)) (node (node (lf 5436219409) (lf 3326269) (lf 5436219409) (lf 5436219409)) (node (lf 22542605918217) (lf 17046683768) (lf 22542605918217) (lf 22542605918217)) (lf 112713432342661) (lf 57731273269289)) (node (node (lf 100615985488019) (lf 3539301) (lf 100615985488019) (lf 100615985488019)) (lf 1433647) (lf 13758931085) (lf 140203773452463)) (node (node (lf 85837127663781805736230924) (lf 10201096216) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 3959840787) (lf 118761685827734) (lf 1941693))) (node (node (node (lf 92919001325701) (lf 3440925) (lf 92919001325701) (lf 92919001325701)) (node (lf 11476983971) (lf 109964048269376) (lf 11476983971) (lf 11476983971)) (lf 34638576148527) (lf 123709622460577)) (node (node (lf 3422724115) (lf 3375433) (lf 3422724115) (lf 3422724115)) (lf 128105521160359) (lf 57729796874309) (lf 131957033337000)) (node (node (lf 1261025489527668744) (lf 3285391) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 16040452267) (lf 53331750395921) (lf 13577312605488510795824)) (node (node (lf 2214846487) (lf 126454307012636) (lf 2214846487) (lf 2214846487)) (lf 11437512780695877238806) (lf 8255135771) (lf 17181958366)))) (node (node (node (node (lf 1089541) (lf 3285391) (lf 1089541) (lf 1089541)) (node (lf 35736342749209) (lf 100067101294636) (lf 35736342749209) (lf 35736342749209)) (lf 67624193450027) (lf 15101304989)) (node (node (lf 86321394720901) (lf 3244331) (lf 86321394720901) (lf 86321394720901)) (node (lf 94569275629730) (lf 131954818023496) (lf 94569275629730) (lf 94569275629730)) (lf 106115557171377) (lf 1603340847549022244)) (node (node (lf 29139004465157) (lf 3539285) (lf 29139004465157) (lf 29139004465157)) (lf 129204361732267) (lf 8560262142083443769480) (lf 13429734148749316948012)) (node (node (lf 32437539397651) (lf 3383707) (lf 32437539397651) (lf 32437539397651)) (lf 91880723694654925561987088) (lf 8855446076609906966672) (lf 811091))) (node (node (node (lf 13221601413) (lf 3178765) (lf 13221601413) (lf 13221601413)) (node (lf 88521357631641) (lf 1695796) (lf 88521357631641) (lf 88521357631641)) (lf 33539064504365) (lf 123710025162911)) (node (node (lf 1302673) (lf 3359031) (lf 1302673) (lf 1302673)) (node (lf 100616656707747) (lf 131955757547606) (lf 100616656707747) (lf 100616656707747)) (lf 1614019) (lf 1071984270166769830)) (node (node (lf 47832447000599) (lf 3375457) (lf 47832447000599) (lf 47832447000599)) (lf 90673421238057828838834188) (lf 6241755205) (lf 69826438291503)) (node (node (lf 120409073868947) (lf 14362402902) (lf 120409073868947) (lf 120409073868947)) (lf 132503030800529) (lf 52232641372183) (lf 991350))) (node (node (node (lf 40133852209157) (lf 3326231) (lf 40133852209157) (lf 40133852209157)) (node (lf 7084274890716363292816) (lf 126456051843126) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 12953559197) (lf 12986944728738600452128)) (node (node (lf 11879456909) (lf 3375425) (lf 11879456909) (lf 11879456909)) (lf 57727112224777) (lf 56630687899719) (lf 8121032777)) (node (node (lf 6715326495144419672198) (lf 3457383) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 7449485359) (lf 8707854109071898083468) (lf 9372022478413690945710)) (node (node (lf 103914654638221) (lf 117657945423896) (lf 103914654638221) (lf 103914654638221)) (lf 1387141674136125460) (lf 123709622509721) (lf 69827243663455))) (node (node (node (lf 110511187435657) (lf 3522847) (lf 110511187435657) (lf 110511187435657)) (node (lf 29139809902627) (lf 126456722931776) (lf 29139809902627) (lf 29139809902627)) (lf 69823216705567) (lf 9445746397716005126304)) (node (node (lf 10134659219) (lf 3490121) (lf 10134659219) (lf 10134659219)) (lf 6789194545579406164104) (lf 12101532530700077023300) (lf 7449960547)) (node (node (lf 101715631349911) (lf 3408241) (lf 101715631349911) (lf 101715631349911)) (lf 26941189365801) (lf 62128917192721) (lf 132507192107185)) (node (node (lf 4228112411) (lf 94569274638376) (lf 4228112411) (lf 4228112411)) (lf 101167352037526) (lf 14967070875) (lf 17249067233))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 17248952545) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 86441664369572614550798358) (lf 13087604776) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12282282134) (lf 51133398294557)) (node (node (lf 7379454317793767399558) (lf 3227943) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 24741763391493) (lf 688195) (lf 24741763391493) (lf 24741763391493)) (lf 96114251522628260181950494) (lf 811043)) (node (node (lf 29138736029715) (lf 3293515) (lf 29138736029715) (lf 29138736029715)) (lf 8560118009301034107016) (lf 128106595147973) (lf 15906726059)) (node (node (lf 119309428007061) (lf 3539313) (lf 119309428007061) (lf 119309428007061)) (lf 62126769446959) (lf 132505178579145) (lf 9445818464107210014896))) (node (node (node (lf 2483134469) (lf 3424517) (lf 2483134469) (lf 2483134469)) (node (lf 53328528777241) (lf 117659287601196) (lf 53328528777241) (lf 53328528777241)) (lf 94905178115550791936065562) (lf 69825498701915)) (node (node (lf 112710479093893) (lf 3522861) (lf 112710479093893) (lf 112710479093893)) (node (lf 30239321546787) (lf 15436734566) (lf 30239321546787) (lf 30239321546787)) (lf 141300197695649) (lf 108203214782563847118798918)) (node (node (lf 86321931657349) (lf 3490135) (lf 86321931657349) (lf 86321931657349)) (lf 129205167055019) (lf 1794253) (lf 16175177901)) (node (node (lf 10404368998033204142098) (lf 3539327) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106114751783081) (lf 5839151123) (lf 8121147495))) (node (node (node (lf 73735) (lf 3244303) (lf 73735) (lf 73735)) (node (lf 123708011454623) (lf 16107044916) (lf 123708011454623) (lf 123708011454623)) (lf 35738221912093) (lf 140202699579551)) (node (node (lf 1140957193) (lf 3522871) (lf 1140957193) (lf 1140957193)) (node (lf 100617059360931) (lf 15033368672) (lf 100617059360931) (lf 100617059360931)) (lf 5704851525) (lf 7047274569)) (node (node (lf 84023517438318590189256710) (lf 3514795) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 130303739125925) (lf 100344827939109294114897932) (lf 140203907735787)) (node (node (lf 1286173) (lf 17046757502) (lf 1286173) (lf 1286173)) (lf 3959857203) (lf 12618104422856248573974) (lf 8523833403))) (node (node (node (lf 40134926082057) (lf 3490073) (lf 40134926082057) (lf 40134926082057)) (node (lf 6644080675) (lf 109963645616186) (lf 6644080675) (lf 6644080675)) (lf 35738356244511) (lf 123710025212121)) (node (node (lf 11879587985) (lf 3522881) (lf 11879587985) (lf 11879587985)) (lf 97318121824421) (lf 7896134315035445444742) (lf 132506789404873)) (node (node (lf 18143619768341) (lf 3506539) (lf 18143619768341) (lf 18143619768341)) (lf 7449468967) (lf 1712335) (lf 62129856913457)) (node (node (lf 8117288054694580748428) (lf 94568469331996) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 34638307581975) (lf 119311374549144) (lf 14093884496544902398014)))) (node (node (node (node (lf 1597573) (lf 1157564758318907584) (lf 1597573) (lf 1597573)) (node (lf 10671579287) (lf 117659019165736) (lf 10671579287) (lf 10671579287)) (lf 106115288604825) (lf 51132995575837)) (node (node (lf 42334217707533) (lf 3375401) (lf 42334217707533) (lf 42334217707533)) (node (lf 2751766533) (lf 15436636262) (lf 2751766533) (lf 2751766533)) (lf 35738356162593) (lf 7047241797)) (node (node (lf 46732801122323) (lf 3293521) (lf 46732801122323) (lf 46732801122323)) (lf 58826892337187) (lf 128106595147913) (lf 7584194667)) (node (node (lf 7969714099905612644488) (lf 3539315) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35737416605713) (lf 132505178579089) (lf 1007735))) (node (node (node (lf 78582687194285503361908741) (lf 3522821) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 35736342700049) (lf 139649520484396) (lf 35736342700049) (lf 35736342700049)) (lf 103366643761306) (lf 69825364418591)) (node (node (lf 918828891648401540) (lf 3309873) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 56628540153895) (lf 17047347326) (lf 56628540153895) (lf 56628540153895)) (lf 1153027620096835744) (lf 108203214782563847118569510)) (node (node (lf 85772108734596) (lf 3195229) (lf 85772108734596) (lf 85772108734596)) (lf 1053944578930204834) (lf 1925315) (lf 1957999)) (node (node (lf 120407194837147) (lf 1105972) (lf 120407194837147) (lf 120407194837147)) (lf 97318390276241) (lf 51132995510293) (lf 8523800663))) (node (node (node (lf 1122439) (lf 3375377) (lf 1122439) (lf 1122439)) (node (lf 106113677893777) (lf 105565330604086) (lf 106113677893777) (lf 106113677893777)) (lf 106115557187741) (lf 9371950412022486253726)) (node (node (lf 5435957257) (lf 3473723) (lf 5435957257) (lf 5435957257)) (node (lf 8486285992611741450374) (lf 139653412798566) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 5167947781) (lf 62129454243881)) (node (node (lf 100615985504407) (lf 3424613) (lf 100615985504407) (lf 100615985504407)) (lf 8707709976289488486540) (lf 14027432077) (lf 140203907735727)) (node (node (lf 85837127537679366701088780) (lf 100065759117336) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 3691405347) (lf 122060287959238) (lf 2105565))) (node (node (node (lf 84122371432581) (lf 3277083) (lf 84122371432581) (lf 84122371432581)) (node (lf 87650737709102135901454371) (lf 12483231802) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 69823350956087) (lf 123710025179297)) (node (node (lf 1204243) (lf 3227975) (lf 1204243) (lf 1204243)) (lf 101716705222823) (lf 44535120453701) (lf 131957033582792)) (node (node (lf 10330320810210796666888) (lf 3309933) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11879702695) (lf 1712209) (lf 13577312605488510992464)) (node (node (lf 8117414157133615890572) (lf 105563585773596) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 11437260579116744491030) (lf 6241869851) (lf 141304358887647)))) (node (node (node (node (lf 1597587) (lf 3227907) (lf 1597587) (lf 1597587)) (node (lf 18144022470681) (lf 11275272232) (lf 18144022470681) (lf 18144022470681)) (lf 105565532782744) (lf 14832853149)) (node (node (lf 42334217805837) (lf 3506473) (lf 42334217805837) (lf 42334217805837)) (node (lf 3557072901) (lf 17047249022) (lf 3557072901) (lf 3557072901)) (lf 1441187619047702560) (lf 1603340847951921220)) (node (node (lf 29138736029701) (lf 3424597) (lf 29138736029701) (lf 29138736029701)) (lf 10994736881380318601250) (lf 7969930299079227113608) (lf 7584194605)) (node (node (lf 7969822190145161560200) (lf 3219847) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 62126769446953) (lf 132506252353681) (lf 1007715))) (node (node (node (lf 13221568645) (lf 3227913) (lf 13221568645) (lf 13221568645)) (node (lf 87045020344130017658339344) (lf 1597492) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 35738222026805) (lf 140202833862875)) (node (node (lf 385041) (lf 3473717) (lf 385041) (lf 385041)) (node (lf 88858040197222780681601030) (lf 983124) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 581699) (lf 130857454854310)) (node (node (lf 47830433718291) (lf 3277151) (lf 47830433718291) (lf 47830433718291)) (lf 90671650296583557193433100) (lf 5436448837) (lf 62129856897071)) (node (node (lf 102815008776339) (lf 13422878792) (lf 102815008776339) (lf 102815008776339)) (lf 132503030833297) (lf 12544200348022960848916) (lf 7986667575))) (node (node (node (lf 1122313) (lf 3211543) (lf 1122313) (lf 1122313)) (node (lf 123705863905425) (lf 12214501430) (lf 123705863905425) (lf 123705863905425)) (lf 12685107357) (lf 53332689952801)) (node (node (lf 82209907429036952849055752) (lf 3244351) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 57727112241189) (lf 112163609419970) (lf 8121098345)) (node (node (lf 118208171532435) (lf 3359079) (lf 118208171532435) (lf 118208171532435)) (lf 3288719403) (lf 15906611405) (lf 8855513644349823500462)) (node (node (lf 88521223397517) (lf 13087473688) (lf 88521223397517) (lf 88521223397517)) (lf 33538661720085) (lf 999917878962077846) (lf 1810621))) (node (node (node (lf 110511187370117) (lf 3490077) (lf 110511187370117) (lf 110511187370117)) (node (lf 93469629776035) (lf 13893107776) (lf 93469629776035) (lf 93469629776035)) (lf 34638576148511) (lf 9445746397716005191888)) (node (node (lf 1812127763) (lf 3408201) (lf 1812127763) (lf 1812127763)) (lf 128105521160357) (lf 44535120437257) (lf 1925227)) (node (node (lf 84122774184073) (lf 3309935) (lf 84122774184073) (lf 84122774184073)) (lf 16040452263) (lf 62128917192777) (lf 13577312605488242360368)) (node (node (lf 4228128799) (lf 131951865233436) (lf 4228128799) (lf 4228128799)) (lf 11437512784544503480342) (lf 104576584825608357357961242) (lf 140754603065566)))) (node (node (node (node (lf 872488965) (lf 3293443) (lf 872488965) (lf 872488965)) (node (lf 53328528793625) (lf 102266124582956) (lf 53328528793625) (lf 53328528793625)) (lf 94902964506261946789871642) (lf 14832738461)) (node (node (lf 95117487743109) (lf 3309867) (lf 95117487743109) (lf 95117487743109)) (node (lf 92370051022980) (lf 13422755912) (lf 92370051022980) (lf 92370051022980)) (lf 106115557171361) (lf 1603340847951675428)) (node (node (lf 46731190509573) (lf 3359063) (lf 46731190509573) (lf 46731190509573)) (lf 102815948431523) (lf 8560262142083443753096) (lf 16175177963)) (node (node (lf 50031738724379) (lf 3408255) (lf 50031738724379) (lf 50031738724379)) (lf 91882494582086001678942224) (lf 5839167571) (lf 811059))) (node (node (node (lf 11074183301) (lf 3195149) (lf 11074183301) (lf 11074183301)) (node (lf 106113677910173) (lf 688180) (lf 106113677910173) (lf 106113677910173)) (lf 33539064504349) (lf 140202833862815)) (node (node (lf 1433745) (lf 3408183) (lf 1433745) (lf 1433745)) (node (lf 127004935774371) (lf 14362280022) (lf 127004935774371) (lf 127004935774371)) (lf 1630403) (lf 130857387475110)) (node (node (lf 30238650327059) (lf 3408225) (lf 30238650327059) (lf 30238650327059)) (lf 90673421238059478307602444) (lf 7315497029) (lf 110620845065368920025317422)) (node (node (lf 837756402579759250) (lf 15436144742) (lf 837756402579759250) (lf 837756402579759250)) (lf 132504104607889) (lf 12618104422856248672326) (lf 8121139304))) (node (node (node (lf 40134925950981) (lf 3375385) (lf 40134925950981) (lf 40134925950981)) (node (lf 8264866511433774596240) (lf 131953610063926) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 12684992669) (lf 1585320401457348640)) (node (node (lf 14026940557) (lf 3408193) (lf 14026940557) (lf 14026940557)) (lf 57727649128457) (lf 98530627489893313900199942) (lf 8121032745)) (node (node (lf 7895918115861830975622) (lf 3506535) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3154468903) (lf 663631) (lf 1974385)) (node (node (lf 121506840682637) (lf 126454038577176) (lf 121506840682637) (lf 121506840682637)) (lf 1387137825643986964) (lf 119311441666201) (lf 69827243663423))) (node (node (node (lf 110512261177481) (lf 3178785) (lf 110512261177481) (lf 110512261177481)) (node (lf 2751766563) (lf 131954281152576) (lf 2751766563) (lf 2751766563)) (lf 69823216672815) (lf 9445746397715736690848)) (node (node (lf 10403094675) (lf 3162443) (lf 10403094675) (lf 10403094675)) (lf 8560118009301034123428) (lf 12101424440460528091144) (lf 7449960491)) (node (node (lf 119307817394327) (lf 3441009) (lf 119307817394327) (lf 119307817394327)) (lf 35737416622125) (lf 101553310987325458780586000) (lf 132507191877809)) (node (node (lf 6375596059) (lf 11274715176) (lf 6375596059) (lf 6375596059)) (lf 12349530278) (lf 122060556427418) (lf 17249067201))))) (node (node (node (node (node (lf 1106053) (lf 17248952513) (lf 1106053) (lf 1106053)) (node (lf 10805829787) (lf 109962437656616) (lf 10805829787) (lf 10805829787)) (lf 106115288719529) (lf 53332555767885)) (node (node (lf 1155085) (lf 3260711) (lf 1155085) (lf 1155085)) (node (lf 3020234789) (lf 1597524) (lf 3020234789) (lf 3020234789)) (lf 1581121) (lf 7181492323)) (node (node (lf 46730922074131) (lf 3342667) (lf 46730922074131) (lf 46730922074131)) (lf 1400875) (lf 119311039013063) (lf 16040943787)) (node (node (lf 119309428072601) (lf 3359091) (lf 119309428072601) (lf 119309428072601)) (lf 35737416605737) (lf 114912724066449) (lf 9445818464107209818288))) (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (node (lf 35736342732817) (lf 126455380754476) (lf 35736342732817) (lf 35736342732817)) (lf 94905178124557991190806554) (lf 69825498701911)) (node (node (lf 112711552966797) (lf 3359023) (lf 112711552966797) (lf 112711552966797)) (node (lf 56627600613411) (lf 16107823216) (lf 56627600613411) (lf 56627600613411)) (lf 869298094524989600) (lf 108203214782563847118798886)) (node (node (lf 85772108734610) (lf 3539287) (lf 85772108734610) (lf 85772108734610)) (lf 129205167022243) (lf 1925325) (lf 132507057627309)) (node (node (lf 10404369013426501148690) (lf 10201653272) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 132503030849705) (lf 51132995625029) (lf 8121147479))) (node (node (node (lf 188423) (lf 3260687) (lf 188423) (lf 188423)) (node (lf 88521223381137) (lf 983092) (lf 88521223381137) (lf 88521223381137)) (lf 33538661785629) (lf 8265145767599913156766)) (node (node (lf 3288473613) (lf 3359035) (lf 3288473613) (lf 3288473613)) (node (lf 127005875298467) (lf 139653010145376) (lf 127005875298467) (lf 127005875298467)) (lf 4899512325) (lf 7047274537)) (node (node (lf 84023517546408279781031942) (lf 3539297) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 130303739125901) (lf 14027432133) (lf 132507192090799)) (node (node (lf 15944730714125) (lf 85772107743256) (lf 15944730714125) (lf 15944730714125)) (lf 3557187619) (lf 122610110881991) (lf 8255266875))) (node (node (node (lf 79790579942186610048679940) (lf 3522841) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 2886000675) (lf 117660227125306) (lf 2886000675) (lf 2886000675)) (lf 69823350956091) (lf 123710025212113)) (node (node (lf 14027071633) (lf 3547567) (lf 14027071633) (lf 14027071633)) (lf 101716168335525) (lf 8486430125394151096454) (lf 132506789404841)) (node (node (lf 13745439023113) (lf 3539307) (lf 13745439023113) (lf 13745439023113)) (lf 7449600047) (lf 1695943) (lf 62129856716849)) (node (node (lf 8117414157133615939732) (lf 10469408796) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 65425170161703) (lf 123159866572952) (lf 14093884496544365527102)))) (node (node (node (node (lf 1204359) (lf 3162371) (lf 1204359) (lf 1204359)) (node (lf 14966579355) (lf 123156577386536) (lf 14966579355) (lf 14966579355)) (lf 105565532897448) (lf 12839366271999406604316)) (node (node (lf 24740957888517) (lf 3408169) (lf 24740957888517) (lf 24740957888517)) (node (lf 29140078338053) (lf 16107724912) (lf 29140078338053) (lf 29140078338053)) (lf 35738221944865) (lf 7315726405)) (node (node (lf 15944596496389) (lf 3342673) (lf 15944596496389) (lf 15944596496389)) (lf 58827831877675) (lf 128107668906181) (lf 62129722712109)) (node (node (lf 7969822190145161576596) (lf 3252619) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 62126769446957) (lf 132506252353737) (lf 974947))) (node (node (node (lf 9463472261) (lf 3547567) (lf 9463472261) (lf 9463472261)) (node (lf 53328528744465) (lf 12214255668) (lf 53328528744465) (lf 53328528744465)) (lf 103366643761306) (lf 105784551419033653416149022)) (node (node (lf 918828892453732493) (lf 3375413) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 30239724199971) (lf 14362001492) (lf 30239724199971) (lf 30239724199971)) (lf 1153027619828400288) (lf 131407277777095)) (node (node (lf 1237015) (lf 3277149) (lf 1237015) (lf 1237015)) (lf 1053944579064422562) (lf 1925339) (lf 62129856929895)) (node (node (lf 102814874558611) (lf 12214255623) (lf 102814874558611) (lf 102814874558611)) (lf 132503030833321) (lf 1531274456545771588) (lf 8523800631))) (node (node (node (lf 1237127) (lf 3457297) (lf 1237127) (lf 1237127)) (node (lf 123705863938193) (lf 13087719478) (lf 123705863938193) (lf 123705863938193)) (lf 12953559227) (lf 1843297)) (node (node (lf 3288604689) (lf 3522875) (lf 3288604689) (lf 3288604689)) (node (lf 8486322024707295297670) (lf 16107110512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 5704818693) (lf 66527500755017)) (node (node (lf 118208171548823) (lf 3457381) (lf 118208171548823) (lf 118208171548823)) (lf 8707709974640019669132) (lf 14832738501) (lf 140203773485287)) (node (node (lf 85837127663781805736280084) (lf 102264782405656) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 3691405331) (lf 999917878962077846) (lf 2105533))) (node (node (node (lf 92918464454789) (lf 3326235) (lf 92918464454789) (lf 92918464454789)) (node (lf 11208532131) (lf 139650460008506) (lf 11208532131) (lf 11208532131)) (lf 69823350956079) (lf 141302345490641)) (node (node (lf 1543675923) (lf 3260743) (lf 1543675923) (lf 1543675923)) (lf 128104984289447) (lf 40136939708425) (lf 131957033582760)) (node (node (lf 1261025489527685140) (lf 3211631) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 16040468655) (lf 53331750395977) (lf 13577312605488510992432)) (node (node (lf 1302559) (lf 109961632350236) (lf 1302559) (lf 1302559)) (lf 11437512784544503578662) (lf 6376087579) (lf 140754603065566)))) (node (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (node (lf 35736342749213) (lf 139649252048936) (lf 35736342749213) (lf 35736342749213)) (lf 1531963) (lf 15101305037)) (node (node (lf 9887797112474236461060) (lf 3522857) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 95119098552483) (lf 117661166649416) (lf 95119098552483) (lf 95119098552483)) (lf 1441187619047604256) (lf 1603340847951921188)) (node (node (lf 46730922074117) (lf 3473749) (lf 46730922074117) (lf 46730922074117)) (lf 96218878664867) (lf 8560226109437932765320) (lf 62129722466349)) (node (node (lf 1269787) (lf 3416479) (lf 1269787) (lf 1269787)) (lf 62125695639569) (lf 8265082710607389065360) (lf 1007699))) (node (node (node (lf 10000375941) (lf 3293449) (lf 10000375941) (lf 10000375941)) (node (lf 87046200935750735069642768) (lf 13422362676) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 35738222026797) (lf 123710025195679)) (node (node (lf 385055) (lf 3506485) (lf 385055) (lf 385055)) (node (lf 88859811084653856798556166) (lf 17046683732) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 680003) (lf 1071984270166769830)) (node (node (lf 30238650343447) (lf 3318163) (lf 30238650343447) (lf 30238650343447)) (lf 90673421238059478307651620) (lf 6241787981) (lf 69826572574767)) (node (node (lf 120407194820755) (lf 1106004) (lf 120407194820755) (lf 120407194820755)) (lf 106114751733905) (lf 1531274456545656852) (lf 8121139304))) (node (node (node (lf 13745036271621) (lf 3227927) (lf 13745036271621) (lf 13745036271621)) (node (lf 123708011454617) (lf 117659958689846) (lf 123708011454617) (lf 123708011454617)) (lf 106115557073053) (lf 53332555735073)) (node (node (lf 9731940489) (lf 3277119) (lf 9731940489) (lf 9731940489)) (lf 26940786663433) (lf 112163408068740) (lf 7584161865)) (node (node (lf 118209782145171) (lf 3408231) (lf 118209782145171) (lf 118209782145171)) (lf 3288719399) (lf 14832738445) (lf 9372026984762365821102)) (node (node (lf 121506840682651) (lf 109961363914776) (lf 121506840682651) (lf 121506840682651)) (lf 11363464594523139899412) (lf 122060220711062) (lf 140753327849660))) (node (node (node (lf 110512261111941) (lf 3522845) (lf 110512261111941) (lf 110512261111941)) (node (lf 1351717) (lf 12885590080) (lf 1351717) (lf 1351717)) (lf 69823216705591) (lf 8302034753247350751392)) (node (node (lf 3422740499) (lf 3424585) (lf 3422740499) (lf 3422740499)) (lf 128105521225897) (lf 57729259970569) (lf 7449976939)) (node (node (lf 101715094462613) (lf 3342703) (lf 101715094462613) (lf 101715094462613)) (lf 1071953480082866342) (lf 53331750363153) (lf 13577312604388730732592)) (node (node (lf 6375612447) (lf 10469965852) (lf 6375612447) (lf 6375612447)) (lf 93696104730988573316399126) (lf 14967087323) (lf 17114710238)))) (node (node (node (node (lf 1409359877) (lf 3326211) (lf 1409359877) (lf 1409359877)) (node (lf 53330676293663) (lf 105564659515436) (lf 53330676293663) (lf 53330676293663)) (lf 94905178124558541550665770) (lf 1008927827197264028)) (node (node (lf 95118293082253) (lf 3391789) (lf 95118293082253) (lf 95118293082253)) (node (lf 94569074278532) (lf 139651399532616) (lf 94569074278532) (lf 94569074278532)) (lf 106115557105825) (lf 1892455)) (node (node (lf 46732801187861) (lf 3408215) (lf 46732801187861) (lf 46732801187861)) (lf 129204227498147) (lf 876635) (lf 132507057873069)) (node (node (lf 32437673615379) (lf 3441023) (lf 32437673615379) (lf 32437673615379)) (lf 97318524526761) (lf 6107603027) (lf 679987))) (node (node (node (lf 13221666949) (lf 3326221) (lf 13221666949) (lf 13221666949)) (node (lf 123705863954589) (lf 14362001460) (lf 123705863954589) (lf 123705863954589)) (lf 33539064438813) (lf 140202699612375)) (node (node (lf 1433759) (lf 3424567) (lf 1433759) (lf 1433759)) (node (lf 100617059377319) (lf 139652339056726) (lf 100617059377319) (lf 100617059377319)) (lf 1613893) (lf 1908841)) (node (node (lf 47832446984211) (lf 3440993) (lf 47832446984211) (lf 47832446984211)) (lf 97318390292645) (lf 5167947789) (lf 110621361578709332567638062)) (node (node (lf 981871590655615122) (lf 16107233392) (lf 981871590655615122) (lf 981871590655615122)) (lf 8855234388183685070992) (lf 12617996332616565440534) (lf 991336))) (node (node (node (lf 22541666230281) (lf 3408153) (lf 22541666230281) (lf 22541666230281)) (node (lf 1335331) (lf 12214796342) (lf 1335331) (lf 1335331)) (lf 864795044787617948) (lf 12986944728738600452128)) (node (node (lf 10805715081) (lf 3440961) (lf 10805715081) (lf 10805715081)) (lf 10920940892388331929636) (lf 98531217785703672605851654) (lf 7047028777)) (node (node (lf 7896026205551489900678) (lf 3539303) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 4228243499) (lf 647239) (lf 62129856946257)) (node (node (lf 103914386137229) (lf 131951596797976) (lf 103914386137229) (lf 103914386137229)) (lf 11363464594523139899412) (lf 123709622395033) (lf 69826438225983))) (node (node (node (lf 110512261243017) (lf 3359011) (lf 110512261243017) (lf 110512261243017)) (node (lf 29140078338083) (lf 12885884992) (lf 29140078338083) (lf 29140078338083)) (lf 69823216672799) (lf 9445746396616225063072)) (node (node (lf 10403111059) (lf 3195211) (lf 10403111059) (lf 10403111059)) (lf 8560081976655523119240) (lf 99135754491495030974873608) (lf 7181459499)) (node (node (lf 101715094462601) (lf 3457393) (lf 101715094462601) (lf 101715094462601)) (lf 62125695688749) (lf 101553901283135817486237712) (lf 132507057856721)) (node (node (lf 4228112407) (lf 100066832859176) (lf 4228112407) (lf 4228112407)) (lf 12349530262) (lf 1810525) (lf 141304358904033))))) (node (node (node (node (node (lf 1204357) (lf 17248821441) (lf 1204357) (lf 1204357)) (node (lf 10805829783) (lf 13892911144) (lf 10805829783) (lf 10805829783)) (lf 106115288719513) (lf 53332555767837)) (node (node (lf 24740152582149) (lf 3309863) (lf 24740152582149) (lf 24740152582149)) (node (lf 29139809902597) (lf 14362894422) (lf 29139809902597) (lf 29139809902597)) (lf 35738356260913) (lf 6913024035)) (node (node (lf 29139004465171) (lf 3440973) (lf 29139004465171) (lf 29139004465171)) (lf 32438747504683) (lf 128107132035271) (lf 130857723322538)) (node (node (lf 119309428007049) (lf 3391859) (lf 119309428007049) (lf 119309428007049)) (lf 26941055115281) (lf 132506252353741) (lf 9445818464106941382832))) (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (node (lf 53328528777233) (lf 131952938975276) (lf 53328528777233) (lf 53328528777233)) (lf 12617998506) (lf 69825498701855)) (node (node (lf 774704907479523460) (lf 3178801) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 30239724216359) (lf 983119) (lf 30239724216359) (lf 30239724216359)) (lf 1153027620096901296) (lf 108202919607636519910162470)) (node (node (lf 83572884127876) (lf 3359067) (lf 83572884127876) (lf 83572884127876)) (lf 837765199746654370) (lf 1794255) (lf 15906480301)) (node (node (lf 87421711769747) (lf 11275395112) (lf 87421711769747) (lf 87421711769747)) (lf 132504104607919) (lf 51132995624981) (lf 8121147447))) (node (node (node (lf 319495) (lf 3293455) (lf 319495) (lf 319495)) (node (lf 106113677893785) (lf 17046683700) (lf 106113677893785) (lf 106113677893785)) (lf 11658630518499585654812) (lf 9371954918371161129118)) (node (node (lf 2214731785) (lf 3391803) (lf 2214731785) (lf 2214731785)) (node (lf 127005875364007) (lf 131956831289446) (lf 127005875364007) (lf 127005875364007)) (lf 5704884293) (lf 66528037642343)) (node (node (lf 100615582834835) (lf 3375461) (lf 100615582834835) (lf 100615582834835)) (lf 6936768500368374268044) (lf 14832771277) (lf 140203907735783)) (node (node (lf 51129505521677) (lf 92369177608216) (lf 51129505521677) (lf 51129505521677)) (lf 3557187603) (lf 122610110881943) (lf 8255135803))) (node (node (node (lf 79791760533807327459983364) (lf 3195163) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 6644097059) (lf 123157785346106) (lf 6644097059) (lf 6644097059)) (lf 35738356211759) (lf 123710025212065)) (node (node (lf 14027202705) (lf 3227973) (lf 14027202705) (lf 14027202705)) (lf 92919941079177) (lf 8486466157489704943750) (lf 128108608430249)) (node (node (lf 18143619768329) (lf 3178861) (lf 18143619768329) (lf 18143619768329)) (lf 91277957943850287122169894) (lf 1827023) (lf 62129722499121)) (node (node (lf 8117414157133615939724) (lf 100066027552796) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 65425170161687) (lf 1794139) (lf 14093884494345342271550)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 14966579351) (lf 126455112319016) (lf 14966579351) (lf 14966579351)) (lf 105565532897432) (lf 15101305051)) (node (node (lf 42333143932933) (lf 3424553) (lf 42333143932933) (lf 42333143932933)) (node (lf 3557138469) (lf 983107) (lf 3557138469) (lf 3557138469)) (lf 11806208975238779502624) (lf 7046996005)) (node (node (lf 29139004497941) (lf 3375445) (lf 29139004497941) (lf 29139004497941)) (lf 10994520702001000833058) (lf 119310502109321) (lf 7315742765)) (node (node (lf 7969822186296669536392) (lf 3449251) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 62125695672337) (lf 123709085524113) (lf 974931))) (node (node (node (lf 10000343173) (lf 3178761) (lf 10000343173) (lf 10000343173)) (node (lf 53330676293657) (lf 12482723892) (lf 53330676293657) (lf 53330676293657)) (lf 12550750362) (lf 105785658223678075989245982)) (node (node (lf 918828892453707908) (lf 3391797) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 56628540137507) (lf 15435874388) (lf 56628540137507) (lf 56628540137507)) (lf 9445602263833815416992) (lf 131407143297191)) (node (node (lf 17044108140563) (lf 3211615) (lf 17044108140563) (lf 17044108140563)) (lf 1417261) (lf 1053962173398220994) (lf 69826572574827)) (node (node (lf 120407060603027) (lf 12214919222) (lf 120407060603027) (lf 120407060603027)) (lf 106114751766673) (lf 1531274456545771540) (lf 7986798679))) (node (node (node (lf 1368199) (lf 3358995) (lf 1368199) (lf 1368199)) (node (lf 123708011454621) (lf 109963377180726) (lf 123708011454621) (lf 123708011454621)) (lf 103916399599773) (lf 53332690051153)) (node (node (lf 5436088337) (lf 3244349) (lf 5436088337) (lf 5436088337)) (node (lf 1384489) (lf 139654083887216) (lf 1384489) (lf 1384489)) (lf 97926090784102505085681668) (lf 66527500754985)) (node (node (lf 118209782161559) (lf 3506533) (lf 118209782161559) (lf 118209782161559)) (lf 8707709976289488437388) (lf 15906480325) (lf 140203773485231)) (node (node (lf 85837127663780156267462668) (lf 105563317338136) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 3959840803) (lf 122060287959190) (lf 1941725))) (node (node (node (lf 110510650499205) (lf 3391773) (lf 110510650499205) (lf 110510650499205)) (node (lf 11476967587) (lf 13087801408) (lf 11476967587) (lf 11476967587)) (lf 69823350956063) (lf 123710025113761)) (node (node (lf 1812111379) (lf 3342663) (lf 1812111379) (lf 1812111379)) (lf 101716168335497) (lf 44535120453641) (lf 128108541313192)) (node (node (lf 1261021641035644936) (lf 3260783) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 11745452199) (lf 62128917192781) (lf 111225344864161882050265136)) (node (node (lf 2214846491) (lf 117658213859356) (lf 2214846491) (lf 2214846491)) (lf 11437512784544503578646) (lf 6107586587) (lf 17181958382)))) (node (node (node (node (lf 873787397950718084) (lf 3260675) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 53328528793629) (lf 11543150636) (lf 53328528793629) (lf 53328528793629)) (lf 34638576050203) (lf 123709890863261)) (node (node (lf 9887797121270329483268) (lf 3195179) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 95119098552453) (lf 126457259802696) (lf 95119098552453) (lf 95119098552453)) (lf 1441187618913386528) (lf 1603338648525766692)) (node (node (lf 46732801155093) (lf 3490133) (lf 46732801155093) (lf 46732801155093)) (lf 102816082665643) (lf 8560262138234951729288) (lf 7315497005)) (node (node (lf 32437673631771) (lf 3359103) (lf 32437673631771) (lf 32437673631771)) (lf 62126769446929) (lf 8855378520966094717072) (lf 1007667))) (node (node (node (lf 11074117765) (lf 3326217) (lf 11074117765) (lf 11074117765)) (node (lf 87046201075363972919820304) (lf 647220) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 35738222026781) (lf 140202833862871)) (node (node (lf 9961593105864873607174) (lf 3522869) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 88859811120685952352403462) (lf 126458199326806) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 811075) (lf 127558852591782)) (node (node (lf 47830836387863) (lf 3342687) (lf 47830836387863) (lf 47830836387863)) (lf 90673421184014633310388236) (lf 7315529805) (lf 69826438324327)) (node (node (lf 120409073901723) (lf 14362001415) (lf 120409073901723) (lf 120409073901723)) (lf 132504104607913) (lf 1761367) (lf 8121139304))) (node (node (node (lf 22541666164741) (lf 3277079) (lf 22541666164741) (lf 22541666164741)) (node (lf 123708011454609) (lf 123157516910646) (lf 123708011454609) (lf 123708011454609)) (lf 12953559213) (lf 1585320401457348688)) (node (node (lf 10805715085) (lf 3350935) (lf 10805715085) (lf 10805715085)) (lf 57727112241161) (lf 1630279) (lf 7584161833)) (node (node (lf 118209782210711) (lf 3424615) (lf 118209782210711) (lf 118209782210711)) (lf 4228259887) (lf 15906480269) (lf 9372026984762097385646)) (node (node (lf 103914386186381) (lf 10201235480) (lf 103914386186381) (lf 103914386186381)) (lf 1387141674136125476) (lf 123709622509769) (lf 2089087))) (node (node (node (lf 92919001391241) (lf 3440927) (lf 92919001391241) (lf 92919001391241)) (node (lf 24741763391523) (lf 117660629778496) (lf 24741763391523) (lf 24741763391523)) (lf 69823216705583) (lf 9445746397716005191840)) (node (node (lf 82814444134824463330082835) (lf 3457353) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 128105521160329) (lf 57729796874249) (lf 7315742763)) (node (node (lf 119307280507029) (lf 3375473) (lf 119307280507029) (lf 119307280507029)) (lf 1450033) (lf 62127843385361) (lf 132507192107217)) (node (node (lf 2080595991) (lf 139648446742556) (lf 2080595991) (lf 2080595991)) (lf 101717107859607) (lf 14832853147) (lf 17249067249)))) (node (node (node (node (lf 2483101701) (lf 3350935) (lf 2483101701) (lf 2483101701)) (node (lf 18143888220177) (lf 13087637548) (lf 18143888220177) (lf 18143888220177)) (lf 94905178124558541550665754) (lf 1826911)) (node (node (lf 112710479126669) (lf 3440941) (lf 112710479126669) (lf 112710479126669)) (node (lf 94569275629700) (lf 1695828) (lf 94569275629700) (lf 94569275629700)) (lf 141300197728433) (lf 61029808365639)) (node (node (lf 46732801122309) (lf 3424599) (lf 46732801122309) (lf 46732801122309)) (lf 129205167038635) (lf 12175328519692063703106) (lf 15906726061)) (node (node (lf 50029859659795) (lf 3473791) (lf 50029859659795) (lf 50029859659795)) (lf 106114751783085) (lf 5704933395) (lf 13651140118577370775602))) (node (node (node (lf 13221798021) (lf 3162383) (lf 13221798021) (lf 13221798021)) (node (lf 106113677910169) (lf 15033172020) (lf 106113677910169) (lf 106113677910169)) (lf 35738221977645) (lf 122610245099679)) (node (node (lf 927837191354318982) (lf 3473719) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 127005338443943) (lf 126458870415456) (lf 127005338443943) (lf 127005338443943)) (lf 46734412161093) (lf 7584161895)) (node (node (lf 47832447049751) (lf 3473761) (lf 47832447049751) (lf 47832447049751)) (lf 130304007577771) (lf 7315628109) (lf 110621361574202983892762670)) (node (node (lf 981886983952629915) (lf 983047) (lf 981886983952629915) (lf 981886983952629915)) (lf 8855301943827497320592) (lf 12618104422856248672278) (lf 8523833451))) (node (node (node (lf 40133852274697) (lf 3424537) (lf 40133852274697) (lf 40133852274697)) (node (lf 2617548835) (lf 139650191573046) (lf 2617548835) (lf 2617548835)) (lf 35738356244535) (lf 1585320401457250336)) (node (node (lf 11879456905) (lf 3473729) (lf 11879456905) (lf 11879456905)) (lf 10920940888539839889416) (lf 98531217821735768159698950) (lf 66528037642281)) (node (node (lf 7896026205551422750854) (lf 3359083) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 7449468971) (lf 778319) (lf 62129856946225)) (node (node (lf 121506572181645) (lf 10201530392) (lf 121506572181645) (lf 121506572181645)) (lf 1387141674136010772) (lf 123159866687688) (lf 14093884496544902529118))) (node (node (node (lf 6198790635083801870468) (lf 3457315) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3557072931) (lf 139650862661696) (lf 3557072931) (lf 3557072931)) (lf 96111964126363120197550110) (lf 843875)) (node (node (lf 84672462880915) (lf 3244363) (lf 84672462880915) (lf 84672462880915)) (lf 8560118005452542083208) (lf 12101532526851584983048) (lf 109412288176133265261609002)) (node (node (lf 119307280507017) (lf 3482023) (lf 119307280507017) (lf 119307280507017)) (lf 35737416622121) (lf 101553901350691461298487312) (lf 132507057660081)) (node (node (lf 6375596055) (lf 102265856147496) (lf 6375596055) (lf 6375596055)) (lf 101167352037526) (lf 53332555817045) (lf 141304358904001))))))
set_option maxRecDepth 524288 in
private def p2287719 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x32361448b8698d7130c6354c8b87b632263ce85ae9163187c2ea489191622242643c1390f660fba642c4d90d510ebe1d7839f017d0e661cc8adf95be02da432c2230cc1217e4c7885e905b20b44324841908202da641cb2302e1320633f86a298ff2bbc1ee4c7d81f60702413c827112131ee3938c4298f30b041fd4c778f4a1eea447c98f111d31560888c5498eb2cf43304c738ae61982638c7bb0f1a1e3c34b894d0b6131be21b8c6e94bf1e9c52f48ff91fe147a637c221092531b64a4888c98d719fc3494c69829e1742633c65102d9319626186d50d35318e117816c987b03f461e4c61823a317e3038c5898bb1a5c3cc85b098b7130c5aa4c59898616d262bc14f07f93156111806302e12b2e3d18aca98a7053c628c40907f9313e08b85b08d9b1e8c36687ba989b116412387d50aae07aa625c3b70f1131263748788988f0ae41fd4c4585060b82480c4350921206628f88191201310e052834e98830a9c23883ec987f0dbc138832c987b082c0e04c3b8e260cda431c94310c52bde57b885e98731cac26b86ba986b10e461a4c3788a20c7c1a64c3587862c4a58ec241163930ce0a783fe98631ec415583ec985f011402383f0985b1b1415582dc964f1e5c3c88b2695fb0f0421f8afc98570aac36882de91f715bc2bc851f012a23ec4c888389237045c1ef429f9332246a14cc29900120a7a614c5f70379309e12883b5081612b2612c0b70906308e422897111a930861048c1f81c602fa60ec6370fd9306e3d287b898331c6c3c04c178f421ee260ac7410d61304e31885ca9823052c05f4997932e266445643a5874a02fa605cc0f181627ca607c6d30f79303616086b698171ef45f089ed0f721af43d087a30f4a27dc4f889ef0e8e302627086b0980f0eec1d380be980b1e843db4c0381c60db405f480f901e23ec28f4c01829e2e3a5ffc7310c4a1f925fec3c308660f5a5fdc67f0d292fe64c9881097ef0e5c5fac5790ee92fce27386e709c52fc621485f90fe92fbe06480c709292fb637a86f90d252fae10685f90c8d2fa62cd85be97cf13fc06584f88fcf045c1ec879d0b611f963f3878b0fc92f963e1841c97c71e443cb87e297c31b643de4bdf813a2f425eec7930f2e2f6e34b8bd995de0f5a5ebc2891489244e4c7891297ab1eb423a83ee97a70e7417c4bd197722c6405f4bcf874612925e6c7310ed52f2e27085d497932ddc3ba487391fa147a414c82910e52e462198b90978f292421c8a18978b246445b8b8697871fe45e0c6370fe12efe3698a7a977b0a5417c4bbb8f221ee240fc8590a3e207c4824baf975e07225dcc317084d2ede31287e2976b08142144bb38d7a1eda5d8c74b0fdd2ebe5718870975b11045224bab8b0219f25d4c7a515592e9e2c685dd0cf9286e21f843314352e963fd84a897470c04136830297430af405f4b9f964216c25cec45308512e6e1d2830097332c841ee486f932a21ba5cbcb6107bd2db61d68b6c84b319cc33e820904b122be1ef8821915e208446d8496972b1d1c3f74b9384121fc2476c97111d92e4622f848e971f13842e84b8d8f4e1ee25c5c2b907fd2e263d387ba970f0f041ed4b578f462d5a5c2c017170712e425d851697032bbc34b4b7f87820fb24a6c94d12fe24525bec2bd07f122c641388b2904b181c0e88871104a22c448983dd0f3a16ca43ac82d10e922864bf88a096f70e8c05f4b798eea1a6c5bbc979129326544a44b7586060c04136829c96e7146428b854509a92dc63038b3a96df209449e4b6d8e461e225b5c6d30f752da627086b696cf214c5b2c99310cd22764ca889c96c722c44c7889e96771984488cb3b1221287650e83a9075a29ea50eca1d076e289a5afc44116be0f545b0cae111b52d7e220848e96bb264c44b4b09961221ba542ca85002d2d6e2c6851896b3102c53e4b578d8e1eda5aac59b0b612d4e19d8699113e252e4c7894a96a30edc3c14b4f8bb62aea5a6c3b70f0d22164b88884964f2c9c2484b4b966e24e25a4c20d03792d1e23a87e2968b05b445cc8b91332216a5a1c0b70a3e21044c988fc9683065407f4b3f88ea293a57ec46b15fa124259ec8e11283250c4a04b3b932a24ea593c7e1164e265a4abc98f12ad230e41688c29673181c114865a966f26644cb4b3592ae263c4ce4b33841603f40ac4b318c4a196a597c221092d2cb64ce88bd931e22f2595c99d1653263c48f4b279332236245bc82d116d2c960b78b23915e265442e4b21922e22d258fc27506052c7612980be930b26143cf4b1b816e01a441f8991105d2c660d48428962f02741a74b1591de212605b881f10912c4e14083d6962302740744b0f851e0f5a586c28907ad245e414891696170d3c1a5826f06592c264ca88da960f2c0c54d4b058d821eea581c6c116031e8c3dd496792ce1c6257fc94712a726644a94afd87da2bee46c8af9933222e257bc98f11b92bd60e881cd011a2bce0cc819715e3000c05b88111326210240ac003102720544094aef91662bb64bf894c95d70f041ec48e3905a238a574c4910b5a236c573c99512212b96001851f1026263447f4ae3904a22c2570c995115d2b7e41f8991114d08f6126823d017d2b7637282c106012b6e26185ac8a5714ac00b4ad985621ccc35246098ade18243304ad78da61b045634ad58da6296a569c38d0921) (ReplayFast.packedGroup 6 0x258e4d2896292c327044b0495f935e257a4acc9b112b1250e4d5894292cb26d45424935937224d2495c9bb125524a64e18928924f269c49349239352248a46bc9b311ad14be2b28bf28977014425d44e78aca139a271c56509c513962b284e489bf157426f44dd8aba137226dc55d09b5137e25984de89bb12cc26e44db8966136a00ac0150a5d002e005852e8027004c2974017951a005a4b1c9d3002d2586548801692bf293400b495994de005a4a1ca33002d24d6543801692572a2c00b49299526005a493ca03002d248e50f801691af2a0400b45298a52005a25dc4bb002d14862908016897312e400b481d91ae2072468c8d711a1222646b888890db235c436485991ae216241ec8d7107920de46b88368a3f24d428f40b7926a02da001c9350005242e49a890a906b24d441a481792e2205a483c97112dd220e4c6888290ab263442a48eb931a23aa439c99310e520464c9881091cb264c495483b932620ea415c9911055080e472820280572394015489591ca2252451c8e5114521f64c7887c9037263c40d48f5931e23d243cc99510f121364ca884c918f265446348439286210a481c943124523e64a188f8909725fc42540d392fe034a47bc97f12f922964bf895890ff25fc47b4851933221422f9c9990be50d9e4cc836684d7266413540f7933203da3cfc98b0f3d21f64c4879e90f3261c3cf46ff92c21bfa43bc9630dfd21464af86fe909f259437f45f3924e17ca426c9290be5150e48385428a3f240c28f4367914a0d9a135c87d04d5212e43f826a840721e4101484790ee080a07bc84f01ed210e42880f681a72134069483f9096034a05bc847016d20ae41f80b69047210c05b402b905600aa40dc8230055000e40d8002902f205c001481d903a000a57ac43d15e932fe2278cbe974310245d04c9399ba338a647c045191d23ee2ad88fa95fb1eb457e4825823a209247ec56111f92f7e25b8c929707113c5ef4b7397062dca58dc0431635313630d8c4c95b31ec456c4cc18dd2330261bc71f186d352e3608bfa97e712ec5f94bd587922f5215bc047056d0ace02382b2828301140a042b5808e0ad239ec5610e7915f62ad857c8e77158439d473f8ac21cfa317c55f0c5d18b62af862c899f12c42674069808601a2033c04300cd0196021806489bf012426f44dd8092137226dc04909b515ee2ad857a8aff156c2bf4145808a05120a1c0450285330e3728cc2980715a46014c218ace308203fc04b00fd020602580808107012c04145978ac6165a2cac5630b2916662b1859882b701340ad415f809a057a0acc04d02b10576026815c8597013c16547538ad21d4a164c04f05910b3602782cc8c8f159c32344d38972134a3aac5690ea91d5e2b487568c97159c32546458ace1912324c5670c91139e25d84e689c712ec27147598ad21d62272c4bb09c9331e1b88cc697d7159c5f54b33809a2cca6a4c58f017d351e3ff84ac9a8b1cc46a1c67f0d4935062cd81390b7d32562708c949a7f215c422c845016d34f60a18bf980062fe44294c23878e0f14143881488ff308c23f4d3b857e0dd2408c811000534e603682f89a6f231c4ca899a9a6b130c27f4d338ed61dd439783951685233647288cc918b26644624d318f361a52697c15507f934b631987f09a571a54694c79b07b5349e2eb8672930b26644c243a187660e8405f4d2582162bc2691c31b084d2c4603c8b109a430c7413948138346000c40988689a3f163c33a48fd8a3e1cec47e899312d9225e30f85ca90cf264c4338897034600041884d1d82ae0ff2644cc8907b1154e2a985550695346e026804f080534662ec85ce9a2f1d2c3c24d15809a013c1fc4d13889e344618f84269a1f0a244e34d0d8a8e154c3c24d0b822e1ee43c8878f195e0f6a684c6d90f75341e0de84289a0b16a42d6487b90f602da681c72b0d7508ce05b823310f720fc4c8887a85ef0bdc2894d018e9a1fba67fc56b0e561dca67ec5670ac619ea2e9c4e10ba512062408c23984602da422c9711089297e3d08a5e99f70f046184cf98bee10a2676c7a50f4e2952588c5911621338e6718cec89ab12e426a4cf78db61eea67ac3db11220b722d4c7990b521a5a679c1490b9d33c62cd85ae97430ff41fd814b174133be15e83fa99db1e1c3c485530e0214ba675c03b025133a62fa85ca95971e845654ce78a9a151c2884ce587822c4a671c4b9097614425bdc3b516f533860a7819099bf01dc0744ccd999a1a6266ec5690ac61e1a66dc44b085133663ca85ac99af1e3c2d74cd58b361702669c6df0f6d33463c8878f1961333e09685ce999b12f428d4ccb825a332630f85ce998f1c141944cc5852a0aec18d827299870afc3a486b299830ee403d83008c43168431085ba997b027465e4cbf97a22f7c65ec24503d520364c8880d0005239e4c688e699770d543b64cb98f4a2daa65bc2c1196b01f41804833931a20ca5b7c7470d61247e5b7891e96fb10145be4cb38752129a658c3d9195f2c842d74cad8aaa02a2482c9050a3d32ae57d84929953045c64f4ca785121b5c1704ca58542100a651c329085d328633f86c5185a31b434a4c9f82e22c8c1ec4c9d878610cc1ec4c9b87820fc264cc36f0805325e2cd84c30b6225343494c9580fa145a649c6850d0e2b92648c7950b5d323e09a813115e1)) (q (ReplayFast.packedGroup 6 0xf564b78c670b5d071e36e84c318b9023e01b81ea810f29ac6b283e1079229f45478ab313be26fc553808708ea11cc2388ad10ff6150c51482d908621164522841113ea045c1408c35095a105c45688b511662b0c57c8863122e22845e08abb0b3604e40e38d79189e16bc0b68603043e21241bb83330dee14ec482408793be2acc53e83c907c2021c0478ad10a8628a41ea8acd05b210c422c8a4513ea30d44568af9118a321c6188a6f15762b2457a8747183a2b0a1eac3e10a8628a44ef8aa7137e2a3c1c484c90862116452289f5050230d44568af9118a29bc38983d489930f84264454388ae13262088ba4811f277c55987ad0f86023c56682d31452291461a88ad116a2be44628b3710c6245c4a087e3120e1f8216cc41109510b4e22b82838e461f52047c7ad13be2a9c5598a8f011e28a41c48a45022e10e461a89a7115a22cc5f98827194d034e0058d40811f0f2422b87d5148a2f5c08b82d9011726941ed408793be2a9c4df8ab3151e29f41e487fb100e20145688ac3159a1eb43e18d69148a045c047808b186a27d445688b508b2021c59b88630e1a1c543f1809102c5023e08b83c90f8635a43d68aa7137e2a3c1418af9118a2cdc5ea8b7f0fc61f8409882a30c461cbc047805d072a08b42bc809105a621744308ae101a60f6c2a0802315c9023e31187ad16fe0a8c5ea813502621f0c1e48cd702c61094143808f099210ec111882485a70e542bc809110ba218457088f707b60b4c3ba4425816e211444d886b0622068c21242d9822e2a9c1e4870917ae0f6c459882715da35ca141c117079222b40b2cbd707b5058e31186271685024602e822d02e1022e3e187ad079210f408882230c0e2a24671816d17e605c2043c38907921f0c6b487ad154e26fc54782d915f22cdc5ea83ed0fc61f8409882a30c461cbc0438101022a058c0b281eb19ae20740428579120a034c302893f0cc1021e5ea8131010e335c1418090810f0e2402e822d0af205c443080d30116021c572409197aa04d466b884900ae24142b786050122132440d854285b30e241e487c31ad21eb455389bf151e0b640808105022a07ac0f28085032a20fc45d88c7084a0c24186881d102a2c5a41fcbd519ae058c0b28579107d2c5e45f88bd133a1f8c3118627120a208c2b7805d045a034a16cc97710b60e241e487c31ad21eb45538a8f1a660a0c13b8d7b045a335c64788bd162e267416c87e30ca61dd2699caa7137e2a3c6994d7d80c61b841704a898c0e088c6b487ad10b6243c49c8a890c12196c33088bd0c4626743f0872f0c4e15e45a14d7b82e205b402e8c8e9a6725dc4a3890f11161b5c1e487c31ad21eb46b9869b0d2a22f42638799133a16bc3f185ff0c4e193c6994d798f6604e40e383f102de0b5419d45f186121a1c135441785020f246af88b51282245c4148863115a231408b82230c0e32a40b681cd0b5e015c02e83e30be2105c3cc826a838f166c09c85af038e05b2579c59f026203da1eac3c9021e0f5445988a1115a231419d8335011202341848c8f12fe1e2c579841e9aef0e1c044833a95eb357c45a8941122e045c11186071952196c2d780430abe12d457a49078f5a2dfc1538bd5026a04c41e48c31190e1f0c3eb843917ca107c186873b120e17b4499886b0c5a2a240d14d759442289c3908922951319341118a889247002c4914d738dae1a6c25884cd19ae01741ca82e09ae3167c2d74d6f802a004c00589429adb0054009800b12b135ae2f681a29ad31eb4153873507da359e59687e095eb22d441488ad118a07340e8819703360224049884915ea241418487c50839359655989df14d6117c52281170866327457088db18de2404248849313ea28a41c9822f08b62b34561872310061f526b1c03712c1358646d8ae11625357e08b83d89abb1c4c63246fb8f861f84212835f0df602dc4b9873a9ab721fc4304d59825a2f526abc56f168534d636e8d348b9b187c26b85cc9aab000c44d83109247004c00a892296cf068c5b381429aa7021419d4901870a240266bc4750f5a0f245ea8bd107d92a865c78a9a951304440b8816d00ae017454486070cc216d42ad84b117a2335c1f64a8995122a845628bd1150125f600a897c97a30a9c5e84d5192de187c3f84d4f8bfe18ba6a6c5ed1025350600a801312c1338e1e4885b10ba2be4462886f07da29bc0e882a301122bd266dc30715e12fce02e805707922be446283ed14de2f461518c8e962f05bc45c8bd4951b0e243ba45f18222181c2da84b10cc2156c0228a8d08e217c2549c55d162a137a548c7090d292a3608886070cc216d42ad84b1191d17c60988111079220746478307083610742f887950f8a16bc305890495172bdc0b84a8781720ef2542c28505c12a063d683ec94df0f24153830707da1e2c20e4a4d8e9a1ac2519c6db1419057e10580fd02bd287e227809d068d280e2c987fd0f11274e2278b16937b1d3438349bb86360a5415c82729373112420384a5075e26d60a583fc93670ea420584a49353344400949a7878225fc1ec89a595c222ea4ccc6310bf5265603c859101d1264e0d88cda93230f141e38814931f06dc214498d837210a24c5c06d01d126263408984930f1a0c4c2497f87820fba0dcc1b90a5125f6009896492e3113c5e8496f8f66350200bc9bd002d) (ReplayFast.packedGroup 6 0x210213dc27b0d2937b640a8d829bd7089c3304de99b8e16bc6f3c92d1031240623289009bcb17fc32d4de38ff6201c5624de18ff21fdc5604ddf87021dcc3ba83630d220b724c3c905103a0f3c4c34ddd8ab6157c32f4ddb8ade181432b492d8b5e14e42d84819903224b43064dd98052375e40888809bab16740cd86031b8e17ca6e9cdc70c59374625a84b10b61373e36f87bc9b9b0dfc23084909b97372c53f87f714f5372e3fd8805159d36c63e18dc11b6205b26e4c21903fe05b26e3c59d0bd216ba6e2c1171939370e2ce85ff0c4617ca5fccbf9028936c63e181ff1b6137060f981f50fc508de43d82369b7f15842af87de9b7b12d425b89849b6b0f3c6da4db98f86189c6d84db584f61a0c2d489849b5b1f0c23b8dab8e6a1f826c6c5b1099a20426c5cdbb0d36131c4394087810e284a485ca07121535f643e899c99af0a846814c6f822e31562198d8a924f1c4447f490b80160054009892690b3115c254481f8012049a304c883056d021e0438ab313be29ac52e8a45022e0f0c40f8609159a21645688c5508620f6445a8863121629f42098c6f070a28a422d89f5044236e41fe4c6f822e0f0c1ec88b5122e27045548d8f045e088456189f50fe21fbc5e086330c761d0c3a58abb01a602fc2cd87210b0e027c6d58c4e9217045c21883d9115a254c14f89c115521fc43f7861f0e561d1c3a1874b12162b245618bc10c6618ec55d80d3180e02fc3d7872114062fa435e812d08060a846a14c55948a2aa43ea87230e361c845eb8a2901a610e462a8a7d070a22bc1178d2d1585315625587790fdd21663048acd103e29141e189df1566045c62a8cd708620f6457088db10b229f4232838518de28a422d89f499af0ddc3ea872314520e142558a7c98ab1824566881f148a0f0c4ef8ab3022e335c21883d915c2236c62a8a7d08ca124262ac9df1566216608b83c308620f6456682d308b228a44fa828110b22b0c4598aed116a245c4568b37116e1f0c56683c3022e2a3c0e38a9b0b1a19e433e861f0bae2aec2cd87ab189e16bc3cf87e30fbe14e4301867f0d0211dc47e485988b227d408b843107b222d44a089171052218c485809118aa2edc11186070c4a189c2cf816d03a221643304cd78f8629141e1811713822aa455389bf151e1f5438487230e361c845eb8a2901a60f6c21c85e7115a22cc42188c5114227d419d808503ce06540d5841f08ca29f460384aa8c13207c4ef8ab3148a045c55389bf0c1229f42198393193a363c45a88b315c208bc10c822b0442245c45088db158636b44fa849108b611942308a2915a221041408bc110762aec2cd8d910e260cea485c117086211641ec89f5116a088c66b4609903e277c55986091b1a29141e181171b5a10c422b845907b228a44fa88b30502209c6be890a9b5f1cc43d487de92170f6445988f715da228414086d70e261a6c34a87751aee242a6d6ca450786045c3ea870917ae1b5c1ed88b3104e2bb447b8ca71afa1a6c34a877500ba242e263867f0d0636bc2bd890b110d182640f86091b1b0ddc1c48a2908ae12aa304cab313be29141e18117154e26fc5478d8d0862115c22c83d9145227d430488b49b1b2acc4ef881f148a0f0c08b8aa7151e1f543848bd70dae0f6c45a88b3122e2bb462e8db71b761a5426389050cfe1a0c4448dae903f277c5598a45022e36b4566880510061fdc53e8ac31b1a2b42304c2230c0e218c4148917128218240b681cd0b5e36dc0cb81990b36210c0a2870d103d36b655989df14ba291408b8dad14fa201c56187fb15a20f0c55389bf151e2f5c36b83db115a22d44598b3710c6245c4a08aed012231742638db71b6a0e046dd890502c6212410d84790cbe1d943f24dbb8e161a0434a4db587b622d44318091116623dc4568b370dae33d46d982a1120a100c6da8db9825a05b26dbc59d0bfe16ba6dac21b10920d8439a87730ca61f926d9c72f0e161db26d8c4790fc536be1ed88b311ee1db467a8363056d36b62198393193a363c570822f11b62b0c24887f908ca2b426d5c4bd0ab12166049857d028a21644864da98f562aea6d3c1950c3e17ea6d2c6a10ed9368e02981709b431fe45614d9f96c20f5a4bec00b12f9367634b8951129e22dc48b83db0f3a313a6cdc1990845210e140891b1166228445a8d7706760cd4049808d1085366619d8335012a0c3440788389b2f0a846cac12d0805210e08b83c306120c1c18688ff120a2054424859f033204bc4214d6d94e635b26c5cc9d08ca362a6c9c045008605ba6c8cc4f004a14f404a4d8f993a10cc4104d8d88ca3274219822f1b172d842494d8991d6264426d83db0d46361e45288b29b0b0a044574d8388da11bc4114d818cfe1b1434a4d7f8afa203c4844d798d2e35ce4a488f29adf254434b4d658f8611942a14d41947235ba699c2850d29349607c815a99c7294400a800b0026257a66bc6071282196a633c59b18c616fc60ec29f10b52fce5bb876c930325044c04bb78222181c2d74ba58f86150a5bcc7c30a752c5e25e869695eb042c08f8ae495131f7c59585ba94df0e24389857316f124fe1b68752920f130c34b483f903a20962ff86051209206e1188279050e34922a1c7ab176d14ee3d487310fc1132641188eb09b90f5609c859b115a22d414f8863122e0f5220bc67f0d51))) (q (q (ReplayFast.packedGroup 6 0x39b62198e6c9e8b047408789d69e873acc32b4f4187261242747c4d90f56189474787930f322a225a6c8051699307e1028c1e9e7f2aa4390871b01a51ae637384e10d713cf621e841e8acf15a42b387ec9ddb3bb41f8410385120f1c08183da9e7716c479cc7990d253cde3488e090b3a16c279ac6010c46196a799c2c107fd3cc60a383fe9e5f15cc32b4e258d023892796c7310d4910060a584009e571fec3f84f298c02188c32b4f1b898631c2694cd290d2d3c0e3a887ee94c729ac5318b0314d1298e5358a6313fe1b6c78d4a6394c61b9c5358f030f4a1e9c5328a4909c230325ddc8db15c22eec1ec4f2785420bf2792c40902960642791c3570cc2196c068820110453c8644188229e3f0d641aa86a494c7298c53586d91e353c76160840918653c6e3de8a6a9e331fdc5ca4f1784fe0a4c4c888111e2b041c1ec4f1185123c42789c27f10293c46147839a9e1f0a2434d4f0584963c12786c74118113c2e3a086b29e13135c7584f07875a310a782c23b017d3c0e3dc8a6a9e031b4c5354eff8192032c3ba4efd8952129c76b8c029df7032c063865e9df31e8c77bc6cf0f6d3bd661882ab0f361a92779c3c107ad3bc61d68782964b04e41e08117164a357a777c2a705462bc2776c2d102dd3bae31b85ca9dd325743544b4b8fc62d2c32d4ee782de3b96082811510213b8e72483f09acf1eb435b86b105421cac6b38b7e9ae71a4c6b984f89dc30e4476fc231092d3b7645289149c8b187c7224edb821e0884641cc8307bd3b6669883d69daf081c1fe4ed589863672769c3931da31b5c14482dc9d9f2e7c1ef45a18b4218a43d5873109b22a22766c46d08de2d0a765c7350e5e2d0a611c3df18460f62764c02f00760bfa763c5730d922f32762c29701420d3c1a38703065938f671e85009d873a5449d4b358e6211b4154853b166a1aaa076c0ed0281320635f87a90e6232026a2c6bf1a893b06096821103213afe16284029cef39dc2e14ebd8ae6197a5a2cb4512fd3aee29d87930d453ae63b28d570f7e1f8274ec8c1117a240c4ce8e9c9d6f181c5db89119222196a75ac82b10720252759c9110b593a9e3df8ea69d63166c2dd4eaf89f21a8c4a988f09d5b11b41c18494924f1c2c4934eab825a064207ac0f502813aa6398853b0fca1efc0b14ea78f822d0a752c7c10fbd355e2bc8d56963f2c7c34b4ea38272321c3ce85be9d431e6434c4e9f8f121e041b687589b030a246c04e9d8b7e1e542a14af58bfe181457a4e918d8619fc7484e9b8ae61b843b94e998452047424b8b6107b13a5e389876c961b0f045864e9595ce16ba749c11f15e13a4648e8921129221fc452869709fe0b443544e8f8d46256c4ab8903133a16ec746c7951c8504ae5908c58824b0494003812a9d17166c2d785bb1d132b9c48e4e87822e0f546464e85920622d2741cae11abd3a0608b89a69cff25342d64d9d822e367273ec985115939ee2df8c1d02d939e6111816c9c8f13647234e779206256a722ce450fd939d62348e73843a124a738cb2107b139be1178ca89cdb124c5b08df29cd7160c2ac4a8b89861b7462c894d0d35044e08988af092e007c5454e6386de398a734c1131cb605c442e8ae115ce0f6c0148c4e9ccf0a4c1ed4e5b803e008472d4e65835a10a2720cc871c8225ba730c7ad023a3982731c27106510e961dc83a49cc3110423589a69cbf0f0423583ee9cbb130c33f87af09b2325c5aa890f122a254c43f86a30eba13e23f3cae115ce1f9a6cec2891b3a1e6c3cc8e5b973e0f6a72cc1cd03a207e404b883b1081395e15083fa9cab136c47588fe9b3b0a246ce4b158d4a1a8c1548b1509b5394e2c6851a9a9319dc33e863b1a913946087843b07b1393e3cb87e09823101c1fd83fd058e304271bc70f1c6d393609b813315e1392e14283890e263282724c3cb079a2042723c7b10da2391c3cd8799186239042dd4e478f620aac354895d12b6230c4818c310f3a16ea722c72b0d45390e3d586250fbd21b634987990b59068e20f80f3083a107c37b81a310da2412720c903118138fe0aa8b8e9c7b21fc48a4b2f87262cba596c3c908ea30c45968b789c77066c6e14e398b3e16c271bc6811a6538d60f881ff0cb507be23181ef092538ce1e8859f10f138c61b1835905b938be2bd877283df07bc20f4e2d86b223f2715c6810d2538a6342898498830f246204e0b879204d47054e278f321aa2712c8ff0d0620526d5c8731bde36ac5a14e2386fe11b42484e2196ba210270fc2c50d650d7620f835d0621387623a87e09c3707dc20f4e198ab615843b5427b8d0609ea70bcd931ba22d0a043c0871c0a27fc3de8a09138e385c70c8a110f721e843d18a15172a283a70ccc0f010d385e70c8a01100a385a70cce1710061fdc5068a15045e31bc4fd4e178da62842622c72d0d45015e02b8c449c2b09dc15182dc97a30fb45e883ee9c2708ac4114e1180ae0a2c1704e0f8f2a1f143e38e0d925a2412705c47307dd362e6dd8d8b0e2221ca704c7110e161a44482881d0b3e04142d84e07845e124a54fc465072610cc248497d953e25f2702cdf5010d380e1c382e09c0335b43908a7a9bff017410f81709bfb1c8c3938dfb954a00540058013002d37e63d28be89bef163433c4df58db61ef26f9c3c31abd37c650b87270e3e35026f7c47d08f6) (ReplayFast.packedGroup 6 0x288655285630ad2288453983b70f0e1b948014a21954a40145548a210ace2bf451c45678ace2aaa57ec2a10f422c1455186e505823374528837715f92a061e0846b1501401655290052007400c5514fbd9f7a22ca2b3c7f70acd401e5ec8694a00b1b946df500396062aa2800cb6306693ffe1c2828106693ff61448d8115de2ff27fdc28917b236025e4c6d50ae62f227fcc38d17e53fde21f83c11feb3ddc1478bd897e71c4c7bb86bf17e53fce63286d5129625ec2b9876a9fe3284436d8acc9fdf27ec36d8a449fdb07f40b64a1994323d6a7f5c009002205d409343f396c22baa1f5c3f30f220faa7f4c2c500223afc1fd817902b53f9e1628ebf02ea0fea7f2ca090db62aca7f1cc8d14b93f86591816c9fbf1eac51e4fdd8dae28646c04fdb8f361e341f64ccb95f22cdc72f8ccb0fc53f66406882e9faf045c4ef46098c12360a7eac6d318093f4e1e08a5c9fa3141c35984e686370c6c22784269f9f0f046434ac79f9e1b1436b8ac69f9f284435f8a0e9f9b043c11088ae9f9712445b08b0c9f8f11d45404fc5823226427d8cb2307bd3cde08b8e671e6e0f6a5e3c1170b5d04160828d708ebb1f0431187df0eba195a537c881056d28663988bf292bf130c53744a392be3f2c2518fc7048e29444d78f051f6228b47e68a19178e292451683c314ba10443ea8709051e0f5c4598cc31f893f367d882d29f8f10a44af8fb11f8e3f2c25187d49f97257c4d78a510476301c7e4c805094d3f1e0d88fa90e42338a4afcfb105a6257a7e2ca591f7b2bb46a5428d851a26424afc80512be0eec255495f900a3ec44d78a510956301c4af80090faa3eec3908ce3015606ac0f3495f876e3ef47e08fc512be048c2084fc5824210427e1c1b103cd3f0640284a89f7b3ec40f58fbd0aae20147bc4fbd935e29447de8c071f7f20142554fbd9f6207940d58ce3100a3eee38d87d49f7302841a74fb78fc60d943ef4973816e25ca7dac323084d3ec652e88050c26186c6718fb11f671d0c3f74fb194be1ee27d7cae719150bce17987829f5b0c5c1a34fab836210a27d4c703084d3e9e38d8ce29f4b211442b8144867b310c2c5833c9f470a1c13c88149f43101c1fe487b8c6e176433b423590f608d245cc8b907dd3e7e5f18c30950b1b745424d878d8a361a72fc7ad1cbd361e33f87b1055632346c386a88e3b0c7c38e87410e0d3e76303811d0b3632c27a8c1b10bf53ae62ad8eb89b571eb46d54de99ba237a2537c28514dd39562598e5495e70414579498d801a26326dfc5650ad21ad24c3c4b1130d36ae6df8daa9e47156c7a84843888a210a6f4c55f1bd13a363d78e8c9727159c5c94ef59bba3c8a59ac7a916693a662208e989bbf1b5c6ef4a6f8dc229ba2e0c7af0b8135f63d58d7c898312c42604e3d8daa38f2765c5611d95355e2ad8d569ddf011c7774ea38f663a8a72dc7b11de939360228e4c9a93047c72d4cfd99fa35226eac7c71ba92a263d58a8882c7157c0b14e558abe39520a8c00d02a13dd62028f749d8b00247624edb88823b6a2d0c7c10b4139763648e5c9c0b0b3c7024c018bb63002783c7251e0d39461e18e509c771f1c71d45f1879e17c2579c3cd15e534e61d58d3898d71b0c63543f58f5a0fd27cdc7ff1761370e3e08dc2952701245494d759bfa35d2786c6e31e1937f638f8dfc85a7201416949239442248a069caa901a514be028852e89cf014427344e580a213927ccc491092e118411888229f0b2aac0058f84988b16742cf881d18893e5e13882ca988b23bc48284db18893e56365839305b9022e1e0811701160fc27c9c8c30f3d3e462fa864a9f1f22441eb4edd8cfe166c26c84c30d523b742d845c189b2166c33f86c309861a5c4a3894f053e23e448b85c109fe16c409680530202063a657c11d0c0e32bc1ee4f8d863e10b27c5c43308be269a7c4c1391cf132ae6558b7e95ef2bdc0b64f87898a0a4c34b4f859556005400989289ea31d9c7a8434391ba12521a0c67f0d861a5219ec09b000e00fc0188341067a0d0c21480e90ab207540de498d8022001c4c64f8389862aca7c0c28f14513dfe26185b09a730a5c69c45098baa14242e74f7d85822da63738b689cab18943118e5496f3255c4ce8b789e6f09fc79b4f7b8e263ddc5bb8bcc89c701442714d1d9a3a02fa7bcc4590c361f527bbc28f0e263d6a659c45719653dd625384a907463c12747c6c90e623a3a59dc2230c0e2cec0888c5e882f1b0c20b4f7382aa17522bac57504621982642c6c30cfe3212260c4c1098a2b9271ec4c30ae638f462c466b8cd619a40744f719206253a63fc713051e31fc7ad4f6f875601b47b6c2970605389e71385c09ed712f42b580530a293d3e07e8f4e9ed31ea423687390fc13b0e11486071d8535f63e18d65079235f27b3c54f09a93d9639586b49ec3395c7b04f6388963c142524f618f563a347afc12d07f93d763d68def1082189c3f14f5b8cfe1afc34a4ec39d86196a7acc7a91a8905460a880be972702fc5c984ac9d1b18943988f5712b6255c481899d1d1a16fa1fac3c908ea0fd27abc67f0d7e1a920a8c15107f93d5603e83029ea701ec1814f519aae1d963b28850891708c4245841d04c20d4c5784f4f8416056a7a6c6b30a121aea7a5c7410d753d2616283fe9e8f34c41ee40338066135276ac6dd1da9)) (q (ReplayFast.packedGroup 6 0x40ee81d8a9c9dfb3bf43f7503b942a3b5455a4ac5958a18644fb503985420fe281bcf4f085140b614083851f1d3fae3a386b29eeb1e446af8ae311ba22d443181170f1e08bc7378c631cd2124c81084971ec707f41ab8b1a9e0b0a944254b7b8f621ebc52a49f9851e0a244fc45278a4e2dea6efc5271ec5307e2938c1e82a3149c0a84d1d8a4e347265fc5271ee930462938f04981b149c60843a58a4e0e92005c5270015004e29380129353149c4d443af8a4e0eba00ac527002926e629389b89743149c5d043a18a4e0e82603c527197d2fae2938c069707149c5c14b1d8a4e2c724b8c52712e102fe29380be847b149c11e4a9797d6173a027c04f152d0bd608b8c62824f187c3f2404f8a4e377c3d0804f14261eb452e840514fa1ea456487ab15763df454d81610f1e1e343c88ab3022e15942618919122a22dc5768d5f07b63274218843f088209d45358a2913ea331430c81270d7a0bd4349870913a60d3c4b880a1001a2582093c52717720b046068051170625c411e83ab03ce07ac17e80fb005e049a6efc7a1009e284c3d68a5d080a29f43d48ac90f562aec7be8a9b05821e3c5618ab3022e159448c882d1b2a318a6c8c4d10a212aa65908564952f1eb43d08a5d0f522b240278c7914252a5622c84ae904310fc1c688211abd038607080e706011d9e54a8ed51559128676a8a9682cb40b454c404f95521eac3d487a10f1e1e4453e8ac915762acc08b816509422b0c3b38a2905020f6c45a88b3122e2bb45db89f508b23b5454d883d159a201429386e309c2302435b8749009e3c14255483d8f1a20f23b3c7a117ae1e845548a7d1566045c3c7879107b622d448b8bc70bfa0b4c56687a1156605942508ac30f1e1e4408b83db116a245c5e3892d189e22cc47b8aed104e250443187ad14ba1eac55d87a915922a9c3c68ed50dae2a6c34a8dbb1b2205b40968bcb0806187c150865f0ece3b426c8cdb70122086c32a8ddf1c2d30ee3c687d50e122eae36b869489431e8408b87ab15761ea45648aa914fa0b3c0b0878d0f22201c2508a2908ae2f5c1ed8ed511662a6c57684e10bae2eac2e58acd0dae1a5438487d50cce12aa250c1170f2230ea0b2c7a11566045c3d68a5d0f562aec3d48ac9155229f43c88165158612845148c3b85020f6c3d08aa914fa201c3d58abb0f522b244598aed059e05843c68ed515362eac566883d8e261b5c69944a18a4e3b5454d85d7171e01340ab83ae82cb1e8455981170f5a29745548a7d059e05843c78791107a29ac61d8a29094205945e344a18a4e0e7c55985fd0c0e021c4fa84a11a2a3c1261dc3770f42045c5548a7d0f1e0a0421c8c3519a222d445985fd0c0a181c2ff8863122e22840488c4f13ea11645478aa7099a366438487130faa2014566483d8f422acc1bb8117155229f45478aa70f1e1e442268427060a3fac3798d111f5228a414083db116a22cc4318917114202445e38bb70bfa20943ea883d100a364461d8acc9fd71eb43d08a5d155229f455981170f1e1e447f589f5176e059648c88b702c93fae293844d084e0da421489931cca06a4069861b206e398c19483fb0806003c7f584a1017e03640f550378a4e0c6c4b08005075d2eae27085d70dc63c342c68c13206a034c28c84d10a9a2eac819c0dd00fd40c6384902ba01229aa554c7a11566149c81887ad0f4229740b082cf090a104c3d58abb0f522b245548ac3205640cc2188441086610fc4fa8a6b14522ee418d8ed51a2a08f454d89711c7e13842c7809d12c207ac037803d0a2540ce3c787911abe22d448b9033097a313a819c7911abe22cc41387ad0f4229740b082cf090a104c3d58abb0f522b245548ac31daa2a6c270903520662b3281ac6e30b1a1442819c3931cae3b42818c7a10f562aec5548ac30bae2acc817ced5153540ae81585fd0c321e8455989f5022e1104668502d9daa2ac27c7c7911f1e0b82815caa90f422b0a554c289155140a640587d4a04f2fac2144aa99552409a6cfc7911b3e125a813c22f090a0b3c3d687a102c21e441ed88b510c605b40968413204b0ff452e45358cb614d432f4aa98f42045c5594a078a4e01340aa897112c20a5c4e9456788ca40922b2c4c3189d149e5548527140e159c2b250258866124a293caa90a4e1b4c3da8aa89d3b189474e4b7798d62ddc3b55023897a1452569c43f15a540861188397092d37ae2bc8deaa03f1114575501d91a2111a80dc81d11dd40662268426a02f1134214500d880a0fea740c1391d01281e8068a06a02b1b4c5c4501389b216ea097c0a103d103de09780f6a02314d45a14d4585563512807c407048e12927e2cfc507bd3c8679082b6a01b2aa46e785269b7f1e546d74b2782de2c8c6464aa584e20b22551c43f164e35842484a51887e1c547ff4a3990221cd45374569825a170a2b2c7a3147236fc551456385020f7a293caa90aca149c55285630ad229443c0500b8812311a804c61908a61f52802c6250a862f8c3c983db0b561a5a801c0671f8f20cc4114cdd852e3ee257ec297006a0d3a555c3c91f8d29ce7a784028acf1af43de45278a4e15965528aa917661e842b345279552149c2b28ef9154515962b285690d61288614482de8a4f149c6fe8a2094731e8c3d38a389443281c5528aa9144229463fb8c17155528e655182c114a1) (q (ReplayFast.packedGroup 6 0x340b2804f02c209343fc83e717821732494cc71088210cc4f443e7982229f2126c4310c9a270c53f8441087e10cc4fb8ac5145629b46628971049a0eac04e81e7036206b44948297131630dc2c48f84801b05941f483e70f461e9c51289af155e296455f8117080a311c006892b19a2181c4f88459094124ae2028c47001a10c4250400d801a001449549af944a0f9c3d38165135e29a452b49af944a0f9c3d389af1582294c08b8cd10c0e279c22c8a72958328945348164935f0f9c3d3816507d228945348a53086226ba539c4a3197d26be3fd8f030f4e26bc676878f0fe2187c3218527017e12ac12582111d6e279a534c2c1201928961f387a70f460fa40b28a25157e295c1608a690dca3faa534cc0f158128961f387a3144a29a45578a7314f129a651283e70f2229a46af8a73116a245c7b18e1f14e13d8e3c785649c3f3d8c1f38a69144a1e945398e1f14ed29a61f48f6302ca0b041f387bd0d7a3fac5344f63944a0f9c3d38a4b14a629ce3c787911abe22d448b8c4f15c623744a0886302ca0b3c1178e6f05ea1ef424b8e691bba124c27a80c91ec529a63698ab0944b0f9c3d387a302ca10c45398a7914b2110421f843313e22894534831b1a22399468d8429125625c40d88297075631ec0054e1f9efa0592539c3e70f4e0fa478c8a73197f2b543de4a7387d23c640b0816507ce17341608b6914e531c6530843b13d529ce1f389ef94ca1ef22e6c7a513de29da1f3c3e902ca2b0c4e08ab3022e0f9c56487b114ba29cc53e85cd19a2181c4fa87fb1877116465f4a7395862acc3c8816507d20f9c6088d5f116a218c17a812d1532058453984e50bca1742539c1651822270455382cf09d23dd456687f7207e0ee42c886e90fe229cc3c44c11938210c4220843f086627d45148a6b1a220c6c4b88e6508520eac4b081b1052e034c39389d287cf0fa45598117158627040b2878f0f220f9c6088d5f19a222d4303891713ea15943fd845915363c0c65f86e714ba1ecc61d8aba982305941f48ab3022e2b0c1f385cd14ba1ecc55d84310f1e1e446388a9b0aca246448988b7127a0f6c1478a2907521fec78189c11e321fc42558acd0c3e0844608857313ea181c32c4c718ff63c0c21886e71877138452687f11382190c31e80bf01a601ec2c285150a9e15343ea45cd8862270420284a18ff63bf21f3c3e915862acc3c88a7d045e128452e85cd1abe22d4571886311ba0bd41f384928b9b0fa45618ab314fa128452e87b31576058420781650f1e10fc514843314d6331422089f508622b0c1178ab31382058478c8e65159a258461d8a9b0bca1b542b985650986246448a8913105a21fc49e82f509f23af409685cc98770a5c37380751ede0c0c17f836b175302fc0d48b9c940f184c30d80d289432a9c0b282cf02c21e3c3c884a11abe22d448b85651eea3b4a250c2c1138210c4220843f086612844fa8a2914d634446628971080610a41d58a0703622ade39380d295332a643d187a5156d2a6655d87af159129ce31e8f3e93df1e943d18ced156e0b044f74a658da61b6454c49ef888210cc4f78a6514e62e72511c2bd017d1d9e147838d1b3d1286218843314d629cc21443e9809e2b441f48be115390fa60278ad1159605943d28abd1efa297a0b2c1651426013c50a87a3209505961f4816518e230ec4008bc10f4a1e8c400878d0f222adc5d484a105121b6c30a8aad022e0f6c4598aed107a1a543b38a22987720045eb8c3b17822aea61dc8010f221ebc56487ef1e3234b43a68acd01a61854559811707b622cc576883d1452115c61d4c7182ca0fa4027878f0f1a1e445688acb0f4a201c14486db157a2ad481d811718e213842eb83db097a22d44599035122e2bb45678bc7107a1a542fe876714552ea640087a50f462adc3f78d2d0e9a24d60058013002a24d23b3c70908ae1f521f4cdf507d112863d28f1915710fa65618ab3022e013c56881650f1e1e343c88bd707b622d4459891715da2edc5e389f50bfa1fec22c87d50e121a546c086d71fe23c64564416587d2059482190410f4a2f0c5054165a0860fa45d48dcf0f4a1e8c82087f91c3e1d9c31b81650fda1d1c2504e1fa082410c1f48dcf0ff2387c8218bc12081387e3fc87a50f4633b455b8ab90dc61d1c2c68e1f18321fb482686330e42004c00589349753414c1f4904320821fe43d18ba90c6e1fb455787471561414e6e783e89dd7175c2708eeaa0a3161c069504f8c2a349e30780d287d31e445098bd7208641043fc8ab3022e0f6c4598aed116a245c76a8a9b0f1e1e345e385fd07d22b342c690490d2a1c248268ac90f5e2aec31b8d26a09b1d1c3718780a0931fe435e86c515921d1c3f687810c663cfa1f4ca1314fa410c82087f917ae1e44559811707b622cc576878f116a245c5e385fd104e218c76a8a9b02c2104c1c9883d1da228a41508c3b08b627d4110816d07f60fa2821d0430f464104824904b941e3c646078a10a09337d4821d04102c2104c3c88a1314fa2b0c559811717ae3b541ed8a9b116a22cc431882705ea04b41fe83e89da73c6456643e9942629743d887b307d22b2455d84e120863b4c5665047802a235a700ca7b0e363802822c7210b061e02821c6e316dd41060278a15009e37d4568503f8fe21fbc321903d8e9602fa41fc70b107d) (ReplayFast.packedGroup 6 0x93453e80e103f11a9e0c485bd824604844b040e1801a277c2048c5701c105fe3c7878d0d2625342d940e181c22b0c00689df153205fc1608abb081227043c68c1113d2052c0a38a57018201dc129898b119628a4566838d0b7a17740bb8ab31536138c4e186d50e26130c64b8b53023a02143c589f48b7b270400689df08122a644f4814b14ae01dc4658acd0582051c4c58a2904a602ec0bf8791032604041ee88b315da16f454d8d5d156516f63fc86e719fa3b2430c812881c300344ef8a9901c205fe160840907fe0b04204814714ae01dc4c58f8081c300344ef8a9918220b0420489c101c227a40a5814702fe295c4c58a290b7a1a9c56688cb874a2b722dec00d13be1024160814702fe262c51480c102f605dc608878f0f221b9c55985bd19820c045668377119527a64008a9881c32a64160800d13be10243c6879114ae038403b8a9b09c627a455984c30d2e25444a788b7122e0f746308101155e27d2070c00d13be2a641608a5708121e3c3c886e700fa0c0407080e30a36064c25e810107ba2e7c5594bbd88120ffa465c0d90e261e2c65789f48f1726fc5478aa70f161e440e18a0703c607ac0ca845314d630f42f38bbd07ba047c08588cb083e108c230846306122bc2465c78d1192232c4a588a10d32131c6cc4bbd8f1a1e2c3c888ad116623144508aed083e0cec34c846108c62b2e29e80251d691a9e54d85730daa1c4c3534a5788122b2a4c5cd3907562ef44b046a795321e3434a894b12f61dac395852e83f329f4126898b14ae00344ef814f142630cc65f81f917822b0a0fccac9001a277c0a789c1137e2a9c3c88bd70d8a2afc7fd83d718e212f445688b511662b344a98829104e2bb481f80c1156628ac2668a9b0bb6164403c851309ae33144fa82290c0e04740e686a714520e1481682dd16be019c15481f91f8d1a9e384878d07661e143958ca50d4d331600689df15361e441eb88b3104e31c45668b1114520e1465282dc96230ecc1228b10997f00344ef814f18662b2450987f7159a2f5c638c79107ae22cc4138ca51f2930ce2188441087e10cc4fa8a2914d60c6c5dc82cb0805295e4c58a1314fa093400689df029e295c56186371a312a460738782931729f41268b8314262f5c54c800d13be1e343c88c3315862acc60883d711662bb44c58a2b159a2a6c2c69049152241324c5c00d13be304455983930dae2afc7c784bd0986014c54d85dd1316144c28d86ad0fdd262e2c0898a9823110460889f49867284c54c8a5794ae3b4a54ec3770921295e5eb800d13be26fc553879107261b5c52b89f515662a74608c431087e10cc5b48a2914d62f6e6888a06931734b44c587ee970729f4509824d17ae00344ef89bf154e1e443fc87f715862b341c986d714ae27d43e58ab3153a2da621f843307ce28a4535812302420c6c4b04a9d87ae2afc6cf8f8f11662b8c26684c3043a08c454e43e7938210c421f843314520f9c5354adb858a1ada565cd1517412b162728c68958301ac5574abf8f1a1e445ed448b843a122a55cc079017d2abe1228192953b209c46e80671da23d044178361105509361268ad10f5a2972539c78f15b5295e22082291b3d0936006824d15a2277c3d487ab08122b2455d82c1186520062048f32849b29f4509824d001a277c56887ab157617640a787a915921e4452b8bd707ae22cc576880094db2a84515c78d1455295e4e08431088210fc21989f5145229ac5c182490c320c6c0f381eb035a048c4b0424d95a21eac53e8a13001a277c3c68791049a0fa45eb83d711662bb452b800d13be1eac55d814f0f522b24400c78d171e2002126cad115861eac3d48ac9142600344ef878d159a0e4c5eb86d7049a2d3c54d86f1156615cc261869712a2253c4a5889511f225ec76884f91d3629a615084d71ec9093656686d717ae2b0c00689df15a21eac55d814f0f522b243c68ab30ba2135c2708a9b0ae6093252bcb4f100128ae36e890690032a6c36e8f830d2d1626229845b14d6240451443e9938210c4220843f086627d45148a6b06361c8c4b883b3013a274c1a5831f140e32f4091829a87cf32f44b8424d898635e427c41658ff62b42027cd2f12c10036006824d07d220045158165001a093402783e90b1229a4676404f849a00340278ad110020f9c515cbc115310f9e126800d009e05941f38ad10b1320045e043e795761ecc5348a5c849b0934006804f12562f0c54c424d849a00340b2804f0f1e1e442c483e714561e9c6768a531abe22d448b8c4f097a159452785d70dce13846098a4d0a2216046714a2b8b12093400687911566357c45a891714ba1ecc55d804f07ce1e3c2b28eeb153528963fc87ec8a5f1aec29786b293df1b943a386b493171d340694589931616244fb8165001a0b0431b8b690ff21fb43a389ee93ef1e9478c8c0f15711626006898b0ff22f042c445bd8e9a3d322c4c78f157609344c58ab30f22357c45a8917189e12f4456829f138200343fc816505821fc43f78d2d0c3e18ec3a6875101a602fc2c484c315361b9c03d851509ae36542de49e98d7a1b5435a87471599270e3a686ba935f1c7c069498b809e2b443d28abd02ca09343c78791156a357c45a89171efa159454e424d809e09344958a9917860032495cacb15a117363938f5101a50f9e52f8ad0849b))))) (q (q (q (ReplayFast.packedGroup 6 0x42c24540ef948a29f450985db15362acc56180ef084b27dc4fa40ef95662a6c2618a130dba2f5c5228ad1158626fc553814f0386109414c832f149a29ac3e183c3086611945fe88ad116a22cc57188c5166e245c4138aed11ba07bc5f2841f0fc21f8c71881c71b6a03bc34b4a4d93821e365ed8c06884b2a6c55989bf154e29343c68a6b0f860f0c219846517fa24044568a29118a109420f8b4112c11e3675f878d12c129364e0806b145629ac1e1843308ca2ff448088ad15c628a446288dd01422f94248830506ee0d1a035c24500d524065fe8b61120128ae5078b19017d01ae0358099142b07ac020861b09a5283e163840293ef11044edca45023a2f5c6308b2107bd21ee0c283fc907b11041ef442589861b745ee832f04ba070c18d8a6b07862ff445688b511662b8c4628b37122e2bb446e841f03de2f943f181c70d2e388c077c4930bda03bc37e82310849068e70d81a29003055454b80fe806300c401f851482ff36a45684025801a3f7c523400d82fe00943d18a99001a276c3d38a5918a600943d1817f1bea283a3c8cc2714ad1e360d680fe87cb13fc5f3806482ff1e3401287a702fe33b41f289fd001a272c3c88a4f17c200923c8c5db09c201f43738c95149a14642a28ce30c7a172a3c6c791107a053c400817f107a0f94012887b14221d1c3c686bd0db23024502487b804a1b4c3c6483f823a3b0a41ec17f13ee00923c8c00d07ca271c16080250f4a27640bf878d0db21b4c4ea89dd0e8e1ae23c6c7bd00491e2e04f81ea8e2b002c00a8c108b93011c79045c7824601ac122818a82ff00943d0800d13c21e9455e8a5f029e05fc1f2cdf5004905fe4008a14804b003401289df02fe2a6456487b103f229720bfc025138200344ef83e50f163c0c0708acb14ba1ecc2e48ab30e2a2d3c54d84c3157621ec56184a91e321fc422b8459159a190c2e38a2913ea1c4c36a80bf107e181c0bf47158b922b2c52e87b3157600944e0800d13be0f943c58f0301c212a42568f190fe21c5422b8acd0c86064c51485270202284c41e8c8c8b9300344ef83e50f162b2c52e87b3157600944e08f0301c212143c88b5914262f5c2e48b4f15362acc51584c30dba25444a78abf116e245c21883db14e62e0c2fe87d50fde3c643f884ab0e9a1ca432183ae8b932acc01289c1001a277c1f2878b1e0612145ac8a1317ae2b2c52e87b315761e343f78f190fe21d34566863d0c861b5c06980bf170632344598aed14561a5c5368a9b097a05f42e485850a252e0e080811d189a27d2565c025138200344ef83e50f163c0c070840710b228a41478efd08b227d42188f19159a12b43c88fa102962acc293811d14260f7441ecaef10792a5608e89f48e2b12b43f880df0c8602fa049c71501260cea4dec3bb0f1120fe080811d031227d406f8a948f1700943fd83e48ecf258416283fa87cb009400689df15a21eb452e87ab049b2aec0fcc14f1f410386128823f017d0096006824d0fae03845538a8f137e277c53e8a5d0f621ecc5648abb03f200942ed85d915662a6c561876709861ecc3d8878d0f2215cc36a83e50f162b845738949137a3bcc1ec883f14e500960fc80e114ba1ecc55d87b1159200344ef824d004a2b0c43dc637138228943a68751163a413c43d4aaf8dca3bc2498c63d0fd900960fc80e114ba1ec4564824d004a1d9e5ca8acc804b2acc49881f901c229743d98abb0f622b2453e89bf154e09343b38a29004a340464b89f508b6281c3ea49e9940e27d2498c1f901c229743d98abb0f622b2453e824d0862110421f843313ea28a45358ab312621c8c64b8acc926330cc3ea41f981c229743d98abb14fa1ec400689df137e2a3c553824d0fae1e3c3c6879117060b3c0fc85db0bb22acc54d8ac309861fdc56686d50ae61e2c5708ae7129226f477983d90b5a20fe3498f8704fe042c41f478b801a1e3c3c888f3127613e428084df1a9223bc47588371262019405885751a9e3bea0fcc24d03f23682176c4d101a507e60708a5d14fa26fc553824d0fee2b340fc8a29087e1d9a0fccab3049a1fdc56687c90f9a2e0c0708a5d0f662aec3d88ac914fa00344ef89bf154e0cbc3c5802513ea27a42e885cb03f205243f586bb05760bb41748fb912c127a60708a5d0f662aec3d88ac9137e2a3c553878d09ae138454d86d50ae6130c55f89e909f235cc149827f021623cc385881d155d1e2e559824d0fee2b343e487cd1706038452e87b315761ec45648a7d001a277c220843313ea29ac18d878b159617442e581f9029218f43f5896101a61aec176829718852b2e0708a5d0f662aec3d88ac909ae138454d86d50ae6130c4de88f309f11d9e3c68791051e1c4c3b3838d07ae0874118822911662b8c4508aed11ba0cec34c8add159500963c7879104523a6408e8607072e0e0c1ec88b515c620a448b88dd03a216cc249853d004a396264bc78d0e121c9c38f80d30c7a172c26b84e115361b542b98c71898635ca619c78b140d3046009896296a706340c9814d00ee02fa56ec46707061242557c82515ce29ca4f4c78f0f222e7c1ec49c3848a02fa0fcc1f90d6126f63c7878d15ce25242d883d30d2d1e2e18f89bc87cb15cc14483930dc2130c5158951129e238c44a88f91da2329c27c83e5054e0184549821d092907e63f585ca81c3) (ReplayFast.packedGroup 6 0x74c3dc826d942627d41148441023a181c62a889d14d6236c64c81d9945211446c241d3811e053c0e989f903b2014c28187b91426100c1508bd70cfe1b141368ee88a1721f44644503811e1a7456281d900e620040a787b9058736a44b0426d916e142a0ecc26d011e1a745628801029e062c11c82450ba2014405f81d90a062e120ecc5d100a202fc10887b91426076420182a106d60dbc4ff82c3145127fe1088281070a326446e888f0d8a0b72161c0a1089e0d1a136c08f0d3a2b14400814f058601cc63484bb04da100a161c2750d3a2b14400814f0316084411c8245149e174402880bf0f72284c5358403058612ec4ff894511c632644b88a28993310fc68c49ff807e146c2b58cc90cbd27e626b8c688a172ff44fc86c513fd074e047869d158a074c2858c6893f3225445b8bfd05be27fa0e9c08f0d3a2b14400814f031608e412285d100a202fc0e984bb0a070b0c20141d994d62f5c52741d38ba2014405f8503042239f402081d903a602844fc8a4f0f7229ac64c842a9cfb09d414c87b9149e25c45354a4f949e159a047c08f1c371ee45684d9f852a0be46b1c39d075602fa5d0c14b00fa10241d28303006216445d04abf8c0e2afc6304b119aca13644d089030ab929e615e82f8811f023c353c7b91585098e13186a681df0a7c4a985bb0f3240e4354408f811e29f407789c3960a29e24cac0710246098c0c486a7847202fa047c08f07ff1ee4559426380ee09140c441818472270a047c181081203bc588807d04c604b40268147029605dc0bd87b915922d3c31282c517d227d414f8b29127226746b28a6b08a60ffc05f82bd084e0c841b4832312c20be4503808e87ff18944df8a8f154e03043538acd17fe36bc6ed83fe8d4f01f437483a5132a2e8c6b1830287ff1efc3e08ecc84c70604588807d0f722d3c31282c513ea10241ff826305721a9a511cd1514460fe2588cb11030132263f08f690e6e058a588cc530bbd297e33f84c31cfe1a5a0c0c7b914fa1ee40c08ac2916339f45fe41818f720604522487b89863a420c0c7b915a21ee450987b901de0604559887b13ea08a4303811d18aa29ac44e88db1276125c32d8385145222c43128b4e9163177c0a78a5f1c3522765708ae7191121ee22089f483031ee455988b10f723b3c2ef8b4f154e2a3c4df883f030229ac3e18465078621ea0c0c0ef030103d63128b1108da11bc1c2859b11b6247424b8be9046203c46c1884910aa264407a80ed104a32c22a0c281070a189444e8ae1066636d458980850a821e5c1e283c703d6390c40e85fd0e6e21344824181859606047754b11870a124477888d88eaf2b244e0897117722c44566875707263f743848d9f20513bc646d8b3715c22f8c5894eeb884e0fec76fc36f1f2d22c63dc80ef1566297c76f8a6b08ca1f0c2ed8a9b15662b2436884e5137e2a3c553814f1dd622c43f14eeb9436266a76fc14f05953b4e408862710813b3e077880b959210cc535843f08620fa45148acd10162ee41c987571fba1c243ea8d9f9b3e281a764c4890cb53ade77d82e09d27031c11a4e218f860f0c21985671b9a07bc11a8465019a124270fc453059736a41654d859b0a0b2a2e1c0450092170a70dcd23059536d621f8ffe9b53114c6c24d9f863e1c1a6cac3f906de109a55cc4950a6a197c1c88d7e8097012c55c4d85880609c42134a2f925228ba6bcc44113c5353e30981e49a5f10fc1c284908597100c213836f059534661c284969a0b181c08e8cf099fb1b645384ced9c420c42668c3911b05331610a8225104532fe7d18bda994b196c29a85ff10e503d659b87bf1c86150c37c846f01ea261264bc46f1ce515763128eb0899315742644c438e4e40a2619c045009233544db4c11878e05025edcfc507ad2e0e4118d8306fe12524fbcbfd193a124414389f681df1ee40774af5823e0f7a50dc4c312922b9c1448af49037206c64e4435943628bc21a8a1696d3122c2484b41814607aa57ac6971682071c340868315e92d06261894915ce341462c4ae9843a196a077cabd01dd2b2e16086e50d6d2afe489893d18e52af62048c7894e70a242618ece94db2a7c527cb6117f921ee6b289a311c622dc4668567092232745fe810b023e122a131c17b07f903be0778ac314fa2b445098abb0c4a098c3c6883f949e2912131cac315a203bc55d862514fa098c3c6c9f5058b2914559859b107d098e131818302ee29b2131ca4514fa284c5688ac301de2aec4df8a8f154e2acc2cd82c514d61f0c1e184331aca268c4cd88e3116e233443c8e230ace32741eb81ef04c608c40858e92858b177c5618a7d15a2284c162843f16d22f6c51442c5858a13a44e0887b0f1a28a243dcab3157618944df8a8f154e0e1443d812d17d2249414f88e31dbe03c243dc38515762acc2cd8625138226fc5478aa70d3a21ec51580c1013203c40f581e1053e17f450381950b761bcc6e184dd11d223ac4398d83098e2ba2212c9c1063625c44b08245013a06b40f042c5858a39944b040f185020e1445688d916260f7c24880f1078a047c6f642c5858a0fec0c08ebe81df053c2ed8a45158629f45688a1315662a6c52f80ef03061094536c12102463d244b04a5f8862293c4fa8229023a31545358451145229661c28d84949f116c2298a2914d62406140890093ef)) (q (ReplayFast.packedGroup 6 0x11ac06a845b0f72291451483c113fd035639c856d0f722a9c54789bf156629145eb812709d20f2c56484e101aa29ac81385ca81ab0f0423587c308662ff45278a6d01aa3f2c456821d0462268c1bf8af9118a211437d83eb0fc621ac0798d6a879711ac15586c519f619fc45d88bf11822be445e8ae7129222944a088d9133a360434b86a90d4a14cc37a84c71ca9049e559846b00a2049c1e543eb87d60fbc15087971a061f82097c123025d27e61508c388e7301444fc45338fc61f943ca87bf0f821ce43988ab9043a14ca517c11d15d528360288a0c8adb15b43534a0f8a7e17a4712483f808a3a74617456d920203d42b6805108d627e22b6c0f5107e15b45078a2b982e2aca507c4e90d3a014460b8a8f137e2d3c5228a5d0c4a2f5c50788bb117e230445e8e9d15c2252441389031282267409f855d0fca135c39586b10d7a285631287e5200a38c432d82310991283e31284e90d3a25fc5bf813d05420a8c7a6872b0fca268c4d088b7120632342ae811f0cab406c26e456d87fe177c41f8c17024f2a6c0288a5d148a26fc5478aa70b6e1a7436e84c31436236c45d88f31276266c4bf8b7f025a0a84153856d0caa135c35d85d50e56049a32ac4ff09f20b5432a84948adb15d471a8a9309fe13e416a856d092a3a9c32987e293ff10fc6b08d2e907f01444ff84e9107e22c61ff8625141a166c60b8aa7151e26fc5228ac919f622c445e8e9d11b2243c49c899d027e150c5ff87e50f7e1f0439c8ab90a6708c44248ea7104a195c29985ac941b1ee452e49ff80a20f2e3dc8bd715920f2c54d49f9982e29724fbc53f0d35276e0d88d4e93870fb41f7813d1ddd26d60508a149363133434b4959906613340334901982e284a458caf9166e3e7a41fc81b182e2d3a40dcc1715350f2e36887bd154e2a3c4df8ab314ba130c33f8697128e254457c8953166e22546188e5b18560f2c1e68be30e72016c0308ed28f170a3c1ef405180a2386a2e3c409136a0e922c4c229157d15a635e8302811f36fc2df405180a2305c561405180a21024047856914fa28c44e18f1d14ee18943da8cfd00fa16244f585c714e916264d884090b12052c4658bbe8b8f181c682890f12260a7c49e8df91d82196a2c4c4090b122e2c0c7812312b115a60288abd00a2023c3dc8a450ad2314c2e345699592102468a8c5309ce2aec7b08acd0ad201f437483fd17422dca2b4c40915663d845668d15153615a42e08cef08a61e2a3c6c7311ff10b2e37482ca8f1709d41478b19074a28a405f872313a5171e4fc86250f1916260a38121031d15a654d8ab3162229aa2a0cbfd115a2b8c46288dd1c4110de1e188b0884b1e5c3c9900681df0a7c2b480ee864b321426c8e768597164428c405180a20b165618a330f6d014602880f58f7229f2078c8e3116e0b0a028cc17142603c456480f513ea014409181211fce25820e9c43f05022e5c69740f5948a110407a8c01084903d655989db1535014660b8ab3142629144df8a8f154e023c0288a6b0f86119440d82cb1576268c0a781d280a3305c5098a45138203c4564808f00a2114c58c80f5173a399421381b112c20c841928fe9017e281c3c580d281eb2acc55d862508a6270400c82c501ea236414f8be9025a171c51540f595662aec4df8a8f154e0f840b084370a8228a464c80f504622b846c18991162515062298a4c886f27046978f4114522b34603871d140d0b161f3843f140e344c51440d588ca0b2a028c4531632053c70f85d1141e014405f82450316035454b81e081e303c45618ef914190b0e220826d197e0f1c78a426d9c4633142498cd1092d07661c38eb681e303c42a04179886e28ba078c0f103b2040460b8a6b02f22aec6b289a3116e3274522417981e2076460b8a6b1566053c23287c3142626fc5478aa702021a745228589193a0b2c1e1890118aa09b445689a3043a08c40918121118a1f847b480b712c22f9439b889b04ba0c42078c1d902f21a7462b8c1715762acc3128a13137e2a3c5538a45058a16244fa812302420b0c4b0812d06362fa45148925053e238c07841d983b2202e5228ef913f507660bc81d9182e2a9c54789bf14262acc535881b0eaf315c55d41d982f2315c0ec87b9084b2aec31282c483b30ffc047817918ae1a7460b8aa7151e26fc50989c10b1227d455d8453163218940ec812d17d2249414f88e301e228a44b88ac1084903c664c823101e107660c7818d1b2a037405f417982f2076455945899426110440589f483b305e477c8a0882f315040bc8175011e1ee45538a8f137e284c52281d914d61f0c232881b05962aec4d181d283b31ee45228a1302f205d4080869d058627d4114844103b10b0e0918121058505e60bc854194023bdc53e41d994b20762165c4330786238c45b88cd13ee124a0e9ccc90fc505e634e81d30c4a166c165812d02f216fc492891d053e2ca447188b71272267459c87b91aca2a9c54789bf142629144fa8a6b101616242138429060a065441f8a9b0eae28a41408af50a8120fe4df8a8f154e1b4450d42cb83a61894165878d8f721e32165c1d30d3a1ee45538a8f137e284c41f8a4510360b2c535481b886635944d188e3116e159c7118c9710362ff20e9c1d313f31ee455d41d383a6259e3dc8a449003203c4b345038c4637920e9c14f0d3a) (ReplayFast.packedGroup 6 0x2a3c553846b04fa2be414f8b3711562a042ae87e50d422b2437386e515362934566450b88661f0c1e0846b15f2231459b8e5f083e36e43f180f30bda2d9a068c8ad11b22bac73a810b04f901ae60b873908d60f2c4fa89bf151e2a9c1e0800300a205842b48a2900d617f430285ff01a222b446c82ed07a629ac64e85a702160fce3e18e250a160fca1e9c185063621ac4b08071052e048c050804109a63c1c62140d195f2397c09688fd0f8629ac18d886b01a104be08f84cd173e0bb2068c961152e04ba035ca290b6e11ac1e589f5137e2a3c55383c107d601ac45688d911e2243c49c89b109f6034445d83d3118e06141f98a6a81a311ac72f80d1150113ee3138ae887e71f0c219856716d22ff21e9c8bd133a22ec46389b107820fac514846b079627d44df8a8f154e0b3c54d84c318b215d42d681010f2a16743f187e10c3e173c0a4814304220f4c4b0825d0636204440a8a6b1eba10cc20e83531f310f4e03882971369050e24a866106b20fca035c3c107d628a42db846b079627d457c8b371cbe2a040358945127624f447188b715ce23d44d880d10c4e08746dc890114d6130c0c28a9a81a326fc5478aa702c2050c429885710aa204447682ad04be0abc4118bfd09be08c45f78a6b092a06140688a9b098613ea035caf91502397c59b83c107d605841e9806a87d7047c26682ed164216d21e9caf91cbe38d45408b37145211ac1e589f5137e2a3c55383c1059e03ac08580f31362122c6e18919086622dc5358b87030a0c6c13a896100e2048c4da82110cc20fac1aa83f280d738d409685b7137e2a3c553806b07a60abc2ba8aa1159115a62db89bf151e2a9c235843f051e3bcc45688b515c62be459b891711ba397c24884931cea15a41c5837b0216167c4d8892d142915a62488e7507160dec69f81428917042c37a43d380d6050c1568d3e85db047c73340038006098e60b8a44800728ac00180f4816b042c71c406b903a205c4088857028602d40588e351eba1efc412400394d21ce41e0805108d6000c2ef883f182e2a9c5478b4f0796166c4e1813d027e27d40c28a6b0f8610cc6be8d6500d61a0c4d18293102a238c4668f990916159a0c2c45b00fa0c6c4358961052e028461b8a07025e06c409182ed008101ae5fe89971ac9000e39c846b14d201440b085b70bb6305c54789bf04c60f2c4fa827f052606140018a8111762be40358ae111b22bac73a810b1a79000e0968a9b098626fc5478aa708d60b3c0b082a1157e000c57588ad116a2b8c59b891711ba31642d884930ca21e543f1400388d60f040858003103a205c4438857028602d43138e75043a0ad448088dd0cfe169c41287bf10f90616149827f1536130c23583cb13ea26fc5478aa712fe22ec57c88bd15ce23644ce806b134e39d42488493021608c440a882306b21f9453687e080d722f44ce88bb12922b9c149827f1536130c22d8275138226fc5478aa708660f4c5358db718b216c418d886b0bfa18143ca859f12c204bc3f0881500e2048c03581a911fe26d405f8bed030a0e742b443cb84520f2a131c5db182e2a6c4e085b70e7211ac53483c100a22b040968ab9150222ec5708ae71de60f6c5fe8c610862040453589f5063621ac4b08071052e02844da826300812ae60968a9b098626fc553816105422afc77988b515c6245c46e8e750922124c1aa823115712afe4e08431088210cc4fa8a6b063621ac4b08071052e048c55f4ac1938211ac1e08e6112fe27d445d845b15c20f6c5fe810114d60c6c435896100e20a5c05089b5008205ec131c18504c6134c1ce8c7a957f26d40c28bd304c529a6515873900a229a407a83c108d62afc2ef883f182e2a9c5478b4f0c4a270c09f813d04fa2be414f8b3711562a042ae87e50dce2b0213ec43f115a23645758ef30922047c13e838b06f62bc2455c62508d62be414f8b3711562a042ae87e515831a845644abf887e11ac0b085b70bb6206c60b8aa7137e0a3c2618ef3115a22d45718af9122e237472f8a811cea12441c583551573211442b8143136e042c2d84a6d8ca23362534cc171451276e22989da949f1cc45f94a4d851e1c4c1c68bc91ab928ce1ce8fac942b194475387e2858b10fc589405180a20b12506c5f519e527e63128f2e91fb11ac66545719aae1cec47e89750ae22122400c5371001270e74e897e91572be414f8b37115526de2cd859f028526c60858d709207243c2d6428388b60a0a480cb4b0cb61e5475948c18e3625f2458c7270ab122ae5bf855d14d21f92435c4531cc920fe41f89b68df706b47c680128deb167c658456d814230da028c05101e914ce1558d42881b393c1f643f381a202dc75c88ab07350fae471849480a3305c0288229141a11ac1e5cab3148a0a2e220811d07e6124a028c051182e27d2093cb73007e145a06ac28b1361014648080d50e720144206846b0ada1ee45538a8f137e2acc55d8a450c4a049c34e8bd7079613a41f5888b115a236449c8947191a040408f8533118222f474e8903133a04b409f855d0a86063450a87bf0f82084436b8ab88a670f042358e5f025a04fc0c689c304220e4424a43eb8c4a2be414f8b3716fe15744fc87e487972aec31289bf151e2a9c2718a9b0dba286c45d899b16fe335c3f24127957618942358ac91c8e22c206ac9010e72))) (q (q (ReplayFast.packedGroup 6 0xace2cd83d907be1e6c1e283c70d4a0acc6ec85b08c2f37246e38e16847b0c6c4e08fab084e399418b831f12c208f406980a10c2d23d63df87c10f2a23d259dc0431d252ce60f580a112c12cd65758b219642316a4e8c21913a12c4e1e08d5e962304741f98919134614ec3cb87950f7e1f041ec8ae311ba12442498397070608545a184c70c1616ca1f9c8e3116e1244249839707060fca585c0130016411a584c6150e4e1f5257ac4c3070a2a1438b848f00c207c411a8b43023a2bd257bc61908b61f5257ac6030b652bc60fa823486870a2436b81170726222c446888f166e2b844a4810307b61e5c3cd83c50fc2035440a8735068608647094ae99e822d8448d4adf883a099415a4ac58052264250ac6cb14292b061c98e231e82125c23782348c2f185c0f542918f0e1e2438d8758805702341488059005635ba55fc6e9074a294415e82fa94a31ba41d28f53017d013e623804e831f177403e8a51031e053c27345c78b8e2dd255ccf390b652a5e0a68190877f163c1df4a6980ee064a442c67f09b2166c1f08953166e261454b84171ed20f1442b8885056503be3c9895314d203ba550c6c315912a5e2cd83e1053e03bc4c28cd50c563042541c56b0a2529b62ee8b1d031a064c0a5804a94d31f643514a518dd22d6a29bc39309b215dc3158b350a6d168625984b70d4515de2cd90128a6f136439886c90b421dcc3b686a30a6e15dc3428b42949b1b0c76e4a1f8a5a341a50ac2850e2628624fbc67f0d8a34ca017c02f007a394a2f7c5ef0b3e06924e8c22b108122f611781110c0e22f2455c7d7090a22aa4e1c0451f4926d62688558928b2cac5f1415582aa173a2a9c5530aaa3434486c3711615240666a8c1d02dd23f657b849491eb379c64848cd8ae62cea463c3970af231d424a44bf896200841c98ecb097e01a200dc01b1d6922f62218497161207320e5c097039522c63dc89be915f2cf424948ab81ea259a23fcb4308fe2f146db487d86c21a9241bc837121903d608280f490ef25c41d989d290a7014c17e483f91b2236c59b8ae117c60f6a39cc59f13091bd61c28281172e123a350cdc508ca2b8c46e8ad2851b357c146891a8b9b1c7c18f83488aeb184c7e1439b95be0e6a2b8c4c70b690b16140838d08da11bc6c18991058a22cc450833314a23ad22b4c3930dae125446d8ae1129234aa19ecae11f5d041600187b913be2b0c559822f18de29ac08285fd0c0e18142ff89f50ae20cf41478568867b2b0c1178c6f14d627d42298117137e2a3c55383df115e22d44598ae310c6228446e8c6302e2325c703812d019211ac2368e6514ba2d0c19e8da9084e28a44b083050e1e006475a83388ae31ee400189df15662b0c1178c6f14d604142fe860713ea10fc2b4ca29067b27044b8845316320c6c7328d13173a109c4b081b100161c9c81483a1067913ee2668c4e85eb1e741e283c70aca0516408883100d1041600187b913be2b0c5598117045e26fc082889d11b6217449d8c971c0e125c631865b08d63bd43128855028a050e1e3848a820b1ee400189df15662b0c1178c6f14d62704220843f13ea28a40a1827517ae284c0828913127a196c30f8971013a0eac61b89d3140e1732082c29304fe09d400189df158608bc6378a6b022e26fc5478aa71b6e04145e38cf10b6a316440a88110f2a1e6455d84bd098e1a4454d883111fe1bcc50382f514ba11ac5a28b4b025a187c7a885d50b9e034c28280a511610bd654d8a13138225c47be80c107562b240348a1f0e6e05c4182886310ed050e3dc844113ea10fc00189df15862acc08b822f137e2a3c5538571121e24644898b3711c622dc416893d0ad22e1c1ed8c6302e213ec330865b14ba1e5c1e380cb0c4a0bd40a288551b06050c3f04571822e08bc4df8a8f154e2f1c67885b518b2322c3ca8abb099a131c54d88ad116a2b8c59b886312822374631817109f6198432d812d0196187c5e58ac91ed2322458d846b0ae10bd600182cf082610cc21f87b913be2a9c54789bf156627045148a6b045e045c5eb897101820bd442d885d166e2b8457383db0f3a313c26689911706360c3138be285eb3d7c17a44b5896a12c45418c4f13a114e629c89f68ae3045c11784fb0cb62e0c31288550ae224640828c8b028a22d443182f48ae322dc4168103028a0bd22b4c7c10c463b243f14543821639c405a450b97023bca1ffc2ab1f290fd60308eee8007000c70d43f3842a06121e9c73112a62cdc75d43cb852a0aec17e400380061a9a13ec31f0695061642088231e2e2f6a068c18f025a0fd2001c3ff000603d2035c1b10c2617ea028c25f0569000e13180030e7201440b0846b00d6116c60b83cb13e901ae218846b00d6181c60b8aa7151e26fc51489f508a629ac3e180d1166e150c285406b878210c4235848b00d6270c09f8c1704fa28a2035c43108d61ee41e58a2913ea0a3c2298ef314d6142c456400384c61ce4235800300a20f0460b8aa7151e26fc1e589f500d62aec312859b138604f409f812d04fa28a40978185115a236448789390ad217f430285ff07a60fcc53545698b5e16b432d81010986084454d807d03150616028859b0c4a26fc5478aa70e7211ac57c829f166e2a042ae87e30fca2e9435087bf0f820d8c5358571030a0f4c54d85fd09863d0a13ec625137e) (ReplayFast.packedGroup 6 0x360c21483fd018201347a74261948a284c2208b2e83df0334088822108a2074e5228a1314b228a20a0c8b9167903c6318806a819b033400687a11489012e0258512819b1d6c07881d3077e033446c88db118a2cdc5708141202a099a0a0ca6b148a10cc13040cd877e074c0a088ab0c9a1d6c07880cd0da61d6c07888ab0c9a05040e983bf180a033652e8a6b148a10cc2b3849115ba03340f7486b981627d21dfc1d302821d6c07888ab0f7229744ef89f50492186452283bf1452215656988db15c21e3e21f828f1de50efe22983be881b24a44f243d383e237043cb83ee877f21ac18d83238b7a2ce2159c3c90f862b7c55541d396d6074a133c1410eb60c8a0e9c1d311b62b840a08a5d148a097e08e844115d508d659b8af90e6a0a9c2064215966e2be40fd81f717c60fba0e9c75b01e208d4220849109263d04447821507060e5c220811d028222ac326875b01e229744df8a8f154e0f047308aeb198a210442488ad116a22cc45b8855110624dc57c8b37122e2bb44db8a8103a61d8c29b87e083a72cdc5538a8f03a60ad412f82671b161f043cf4287898e1c4455c42359faa29120e9caf90e620f4c29d41418eb603c40a0823503a6236446d88c5166e2b844b382b30f7209861f38a6b137e2a3c3e183c3193a2ff43f1841d083e047c13089ba83a708d414381d3056710cc1598a6a83a71d6c0788287046a1e3c0e98141115619342488377072e0e0c0f78ac10eb603c4455864d028208d41438491072e0e0c3db81ef892629ac4df8aa703dd0a1e5b58a44846b1e3c0e981410eb603c445587b9046909e6229845113c508d64fa861908a629141df8a2915a6236c4a48abd1eee2b220e9c7b903a507be11a8a150f860f0c3f18d3703dd074e0e98141115619343ad80f114d6284c4df8a8f154e1f0c5228433153e15041e188d911b609e414388c5166e2b8420f87e307ce26ee0fd8d4c83a71d6c4dd81d282831d6c0a04a15892612440668af08f1f2dac4ef43f38b361e3a086c44107e500ae086802a918f0e2450a455f8462231a25bc55f096d297e3618a5e8037010c00d45338f6214ca56ac6e715a905e624281788a93151c2a487d48f1f1e3c6224a1b801a362217ac04305e9131636e8a1a858b12c4162423d889e08f2015c4c5005528666ee8ca4941f1afc50c46f5887e1bd221bc00d086d12de25b8a0e96cf1b245bb4b61801a32aa400c47b1ad1156e2ad88008037030c00d4b4b896e389252cc43f14b10c963d78324968b11047e64b418d7e3dea588c00d1689269e00689a68a870f1c2a14995800a2652299c6c50a6515763d5855c801f003c6cf4ad58bb63252552c7b31d012a8e1448ca094db1ea46a24a4d801a3e2a51cc7af1499022e006808a93ff3f44271457588a615d22e6c4510b9915de3d785768993012426442cb80f60b2a4bfc7af190905e60e181788df7113c37d488f801a1ee243ac00d12fd1b1e0068b7e89170dbc55241d3828203c4455848b0f6e0f8454789bf142627d430c8453148a0efc514843f03a50efe4e0831b12e216f465e41d38726124446d8ae107ce2374447828103a627fc55182dd023e0f143988a388283050443a8441077e272452286c7157a29021dfc3bf148921d60a080f1137629b436988749583102435e8ad7196e2992536c6d313bd26ee36986e18dae284a0a0c6e101e2122c0a087b710e9260e3cc85b290eb2a3c4df8aa7148a2af45888ac88f1b2b4c46d8ae10f1505060a086e188821b7e3db8a4482831edc50983930922236c5708a45023a0502245c7b713bd0f9e08583c707b10efe36f89fa86472b543db42b39e021eda078cb6b01e101360268157017d03c623584651156277c5358a5d148a03c4509840918f22b2415989f508a6122c11e89bb0b790ace509846514d611ac52e840918f22b243988c5309ce2aec52289bf151e270423688ab090a070c220811d0646236446d895315c22b9c1ef827505661af45508a9b0bba01f41f382ff0a320c0c15e83be864711ac52e8a450882102463c8ac918a62aec19184eb872e089424b448b8f1a28a21f3c07d081211445dc8429163a29b479280fb037a02fc61485f91a3d0c8e4df8aa71b060474220859b151e11bc23683230f2e3a9c3058cb0864726fc553859b151e0c8c48c88b703090c8e08e8aa7137e2a3c49685af0b62180c5a18685058a22b44c284cd13210b165ed8ac507b10b0e45b887517b60f640e48023132103c64ef846514d6291455389bf151e2704455864d01e227d430c8b9d0492114c0d681a90362109c18282c3017e03046c183231582236c5708c230202047c65e82c514510c8e21f83e71452348c2de42c386420c8c2de89611682034a078ca45023a110407888db15c205065eb83de81e326fc55389df08d6291454780f112320474220839308de11b4161826d092e22b442a82250a6e13ac0a089b7078e122c49689850c061a045a145378f2a2d2a275c9bf154e0e4c2358a5d148a110424b8225151e0b0c459882701e204742758abb029e100c1508ed089d72a9c4df846f08da20ac4848983124a24641c9859b19aa16fc49685b10fba14dc26486e109d61dca29bc98312ba24941c98aa7137e2a3c455864d0d9614dc7174b5b9c920fba5a5c92d1d4d2cf6110811102d90f4e3f283d30f2e1f041f785b90c59)) (q (ReplayFast.packedGroup 6 0x183c5148ba704223262032c80313821d043a48b1d209e19f202dca4513be00343eb848500062acc0118acd0512063c1618ae311ba22cc5768827116a245c45688c515f200bc564864d154e26fc54786dd09862f7434d826d0e121e6c3cc86810d06016c52e846b0d8e397c1538af514520724535841f083a03cc0fb826680b729144ef800d0fae12140018ab300462b3436e8289031e130c13686830d021e643cd82c311662bb434d870917ba2b8c46e8827116a245c47c88ad166e0a7c4628803005e2b244e08aa7137e2a3c1f0806501da053c0668a29039229ac232841f18d2135c1c886810f32130c14486dd0d3604740cd81990b66156c29c84fd00b62d2a0e4c8030e3a114458480ef9a4e1f52066c4c30dba008c1c28a8505ba014c03080ef091e08440c581010b6617f433e86770b26187c31c80bf0fd20d4439d80cd056d03be236860881db1a0c34087990f36130c34d800d154e26fc4ef8a8f1576316c2a185ad025e047440a88170bfa14e425b89f511fe215c5f482490bce03b433b81ed0c9501964ef8acd0dba0a240c784c304da1a0c34087990f360b0c4598aed0d362b8c46e88b5122e22b414f800d137e2a3c2ec85430b6216b40978abb102a205c29c84b712d2215c5f4871901da0e140fe81f1091d00be5598023159a291400687d7090a277c00189c10d3a19fc0e4880300ca29740c7827d01de01f4374858d1ca62db425e8a29051e3bcc45688b315f22bb472f8699025a1c243c08e9f0a4a1d1426a8b1d005e062a077c7d7148a277c0068ab300462b3434e867f04fa1214001818f10062a6c2728aa1098603bc2858abb051e28a43918343115a2bac08e839195ee27d21a1ca4515f2397c09685d0851b11443ea427d801a1214001818f156617742ec8a9b15762a84077418f900610cc21f844114d628a44fa8723201103be26188030a162cd4147811d145227d43918af680cb2acc0118acd148a00343eb848513be000c40181c90d3a2704204806501de01f4374858d031e2db401785c681df01944ef81c908120b3c34e8ab3148a26fc5478a9b09ca2a842618c691576170426c80ef052609fc478890f07ca02d47ec406593be072420482cf0cfe1a745598a45001a1f5c2428003137e2a3c2ee85d915362aec55084c309b203bc478890f128e13fc5f380b51f0e1a5c032827f1fb103be26c800d01de2212136c69715de0b0a0e4c9df148a00343eb848500062acc5098289051a1b1433f869d00462b341f482c31166209c57680d51b021a5c38484bd09862a6c13e85b7148a00343eb848513be000c5598023159a2a6c2c682c315c6237445988271006193455389bf151e07244fa85412055072608e826d1066286c395878506ee072424b427d948a00343eb848513be000c5598023159a16344018abb09ce166c289805300e601e41708377070a28a41628a6b201211443ea8b090c1e32b413e80d2858b1f0c21b42c390062ff41ef8a6b020204744fa82492012276c79f428d8d8a19fc55389bf151e17742ec8a9b15761364261859b10f61a5c52f8577128e253c314862b12a623e44bf86a309f22f9c15487372021099e13182e1070a0e44676426380b60fd2130c7211f4d08f658689a519f5089633f8f9318610866279877483df012402386a883930b841128066819b22244ba4023982e098c00681c90046033453589bf154e371463787c308661a841e188ad044208644628b3717ca107c6d687e10fc617b44e8872f10cd07260118465182e29aa011cc170045059e16084028047099c0e48023019a22ac52289f5022e059c0f78a29087e1e320b3c8ab0046033452281170c9a0724509839317ae059c24a856911b620fc3858ae115ce0f6c3ce8de882cf284c5228393019a045c0e489bf151e2a9c1a18ca702ce08f452e8875134a323211ec0cd148a07245098393137e2a3c55383431da20a84242816108260fea0e4c267004603340b088ab148a27d408b8453163239942138305039209840f78a29087e0a3c389900107bd07be2298fab1cca27044b8831b047a34441d581ee84c3114c7d58e6506ee0e34514831b047a34440f7c961156e2bf20e4c46b14ba2a9c54789c1137e29142428a1308260e4c5eb86d707f60a8476f836f19ea1d9c05f83c5078e00640608dec8047305c0f780cd022229140068441137e2a3c553826111b2236c59b8ae115ce246c1ec83e715d61e5c3ce83c514ba008c5f1853b0fc22b24397856505262a6c40e8f7d157618a47064023948a0334088844104c2236c57083d9078a1e6c3cb83e7123621bc4718aa7151e26fc1108415051a28a4228842708520c140ca81c9039a008c3058603103a2414397870b109d0a36237844107ce0444110828d10d2360c04481c903a2180c0d24261948a1104066822109260984133c00d1489098623780cd04423ab452289bf151e2a9c2208497072e0e345148451085206540c288b510c60e5c6c180cd0222110411082c3134624642378849126e210441d8833071a22ac326846b0a6e05c40b682611ba6270c3ef81430a86180c25f42618222166c5aa892d058a008404b8bae83df07bc4478dcf13f507be0f780cd148a284c2208bd715d107be60b80cd04c2236c57081ef08d60334088822102c212145228413137e2a3c5538a1314ba074c2208c231772) (q (ReplayFast.packedGroup 6 0x398a0b5c5b10686120c05881fd02d6008403484f504310d0e05983650ee21db4278857a858b3a842d9428d958a246a12ccb4b0d2d074e1e7830917c9005e03d80e8800b0c6c0d481ad002e00146b18cdc831f1e846844141911e290a09bc11d10790416374878681e31e8467b40ef84f23eec3ea87231aea3eac4f14065982e008a017c3ed07de0ac41578c8e80472acc0118acd01de00bc0328a5d08d61eb445588030b1a03c44fa8619050628a452283f5031e2a947798abb15c6175c46e867d0ce60844318848f1e7e074a078c023159a03bc52e87ad11561634401846b005e058424281c304420444522840f07ea0f040c78ef316be03c4456837715f2254c1f682a1020a28a439187890f0a1ba4371872b142614cc56441058b1a200c0b084850dea074c5098f3f1982183c12c40f18bae050409c8aba80cb2acc0118acd154e2a3c077802f0fae121403280f1148a00340828117031e1934401858d07ea246c45688b515c62cdc48b88dd026e27d430c82830cfa19cc51482110c3e1bd42478a1306ee1ba43c3872b11ea1fa209bc02f1566291400684850fae04140118acd031e03bc401858d07ea246c57188dd11662bb44568953022e03c40328221091e04dc55d834315923b6c33f8377001a014c1468a290e461e243c286bd0dd21cac35282d514250a3637a81d314261c243748ccc83a70ddc1c287890dd2284a078c02f01de2acc0118acd00ca11945358a45001a12143eb8105022e200c2c683f503a603c44fa41d390060fa2078c3d90b1a200c5228161090a070c1108b4503a60ddc37487891e7e1c6c307867301e219f412c86310bf218d42738fe90176328a09bc59b005e246c45a8917189e13345e385fd022e24b457188dd10c6008c5668aa7137e03bc27482211db62cf4301848f026604dc5a582c514d60efc514872305190efe06486f506f62c6a032c065148a2acc0118acd0fae1214006818f020901965598023159a2a9c54780ef005e1f5c2428a45001a041408b864d100616342eb8abb0b360efc1fa8065123627d445688b515c6186459b891711ba23d424987e30422187c6fb43f5948a2f5c1478a1314521ba45b643bf80462b344018aa701de13a4017846508de11b453583d914520efc4fa83e988a640247d58f3e87b3200c39184511a222c243ea8cf901a50efe1108117051e296448d8b451db622d41c5891709f62c6a1c8c1111d850d4e15c89608687138471f86e315b6144428c896109a200ca17ac1390c4a0efa0e4c28907bd05fe58c815a81eb2c5c28b40f18b1a0b2c12c40ef85ea291400680ef153600bc3eb8485156603d40118117159a063c40184c301e229ac23287c30786371445688b5118a245c20f85b5032a17f43ea89991e7d03c6522800d0fae121407a8ab300462b340c7802f15360bd426187e710ba3b5440180ef154e26fc54780f113ea2cf40bf812d14521c8c3ea81c909ca174433185d481e3200c80480f11e7d0bd6218802f148a003454d8aa7137e1f5c2428ab301ea008c08b834305ea29ac23287c30786371445688b511662b8c462891715da237420f841d072228a422d89f50442065c64f848f00be0d4c1cd439194d619345228ab315362a9c547832f061a11740e18117051e130c2b285b50f32167434c871710310bd61a18a45156610c454d8aa7137e2a3c017845108a628a44fa817f8442045c011800d051e130c76d83df0fce016402f88b5116621744cd891715da15942da82f518ba1e543cc859d0c161b0c34c870f1d9a2d7c1bd8e2d0c2e1fa2077c0ef0fae05fc24280f5148903be522802f15762a6c0778a6b1566166c5548dc481df29141c88abb156600bc54d80230b362b342b28803031e246445b891b04ea0a3c51483ad0e46114458485cd01dd0efe74e8c87128a3a8a1c8ca1306872a6c0178ab31daa2912161c28917f909f60878c8284db1754133cb330bf507de2278d131f56034a0f8c00d01e903ce08789a681db236424940cd8e4a1e22032c221021e2e5c249405b8e621b24351402f9566008c5668a45001a1f5c24289df000627040178ac900b6284c3728803019a17742c680650f021e1c79f83a50c1e09045d340cd948a00343eb848513be000c5598023159a063c401802f1592016c50986e513822a6c0668a5d01da0a3c514872316da2abc2c985870e821d2405f80d3163a183c31a87d50cee116c2ec89f51576047459a40ed93be291400687d7090a000c5598023159a00bc02d8a13019a2974235818f10062b2437289c1058622b457c8b370d8e0a8407980ed0f263c2c359872b0e9201943f48b1d0b0e187c069860f0ced03b60798a4513be00343eb848500062acc0118acd031e0b0c4568af9005e016c50980cd14ba397c096846b0d8e0a8456486e501da2aec78586b30b9e0194318905081db277c522800d0fae12140018ab300462b34017805b1426033452e8a9b0986063c2cd8b3501da2a52079ca45001a2acc4ef87d7090a000c0118acd005e016c50980cd14ba11ac0c782c3115a2be436382a115921b942ec84e30d6d03b652289df001a1f5c24280031566008c566818f058622cc57688030d320b1481840cd957a2b2202dc02f15922acc0118acd148a00343eb848513be000c1448803031e0b0c57188dd00b62a6c2ee858d0dc601943c08f3f0e46) (ReplayFast.packedGroup 6 0x1a9a243ca67045e121a25bc28f18c912d6302857089130f041e18a4887230e4455d4487822e00042498e6d177629aa1b3c30706cd120e52287b918361ef43d18a3d0d7a29043a389311fde35041608f0a88d72eec249446180f61452217c7b907b32e340068a2c876729145898a5c872329145528a5c80b329145538a8f14ba2a6c564800d022e2c4c1e088ad193e2be402f8059005d0c5e4578c7285e33b946c642698d321334409422b878632c2000c00100ca044e5688075911e291a000c4f1111e044c03a8489045e08ac11084f1022e0004006859b08d612dc2428aa7151e27d456187f90fe21fbc30f863b05e229ac2308dc50786274442488ad116a32c447288c5053e245c5f4892d1c1e18344c285eb084609a40978e4c85e316dc0b084531cca056c0b5411389e2223c03a8489045e00042788ac314ba1fe458988ad053e354203ac4f1000200340898431090e110421f84330f7201d2146c5b702c2059c20181f709ce0a8414682e513e627c472e8f5713da1cac28a85170fea1fbc33685e0851b1d6c3fb80ee82ff1fdc14140758b6e12140b089f5145229ac732831b12c201d40bf831680eb045c006816114ba103c1e0813902da216c42e886115f20a7c5708ae711ee0fc466a8b87191a2d5462d82a104ea1a443478a13153601d417f86e90dce2b346d28ac8822713c4447811283ef0ff420182f1082505ae4e085b702c2059c1fe84031592139c20982ef05e20af4175816b08a6114410c842f0bf208341e780bf0c8a001c1d98acd0ea61494057866b16e6397454d416b884e07dc382875282272a3c278800108ca045c006859b08d612dc032811310ba217c5708ae711ba357c6e28b55092e0a341ab88d30905044e5478aa709e2045c000800d0b3611ac25b816d02e2044c53584611b8a0f0c6c788ad116a39a465880c9118a245c7268849125a383c4c2868904d2385c2f5842282270004278811702da04cc096846514ba2a3c553800d096e166c2db8065090a058420a83fd0806104c17882eb059e0c5c229845113ea28a41c88acd10420e341e28113092e205c40688db11be2354417890915ce227447b892d176e180c0b5870d15c90e464e087f70fe21fbc30f8219072210bc56185f903c60ece79f8a02862f12140b083fd0826100c15e8167084e10a40ca81f7159a0b944fa83b31a221d4c3fa87ef17e2083418b43b3945208641c688bd1b421fba172c42707fa104c20182bd16323eac17282190fea1fbc18bc7f90c8907de21484270fee1fc43f785f9041a08641ec8644800313c40008bc3111e2aea000c001045e15a200cc00d0d4d0006000855b1575000603284f1022e0034242857b000210c42438441087e10cc45880190f7207da172c427063e10a40d4816707fa100c6c28d1b0ea60b9417580bf0fde1f244e941f782c227045538a5d13ea28a4535831b03ee25c41e38e6512c2186c39380a501822b3418b812d02da218442f8827127a0ecc1008c2506c23b4450983ab19b90ece75e865f153615ac4da431782ce0ff42018d8505d6337200cc4f1001a000408b83b30f720062002ca27142237f40024019890a05841f0840f078210cc21f8441086200344e089f5145229ac732831b12c2028400c816d10b6217457c8ae107e22e1c64682a104ea284c69c8a331751006621f8a29086629ac22089f50862399418d896100322a3c4e083e30782119c214842703520c1418b80bf0182323c13f868307b6212c45943c78fee1fbc1418743140d00062bd84b5000101564e0903f0fe218f43f7874301a6162c79f81610acd0006278800d0f7213c400688b100ca045c5538a8f0002216c42e885f15c22b9c44e88dd127a0f9c48d8d5f1b8a36dc3028607092e1e5c3cd879d078a29ac4fa8357189e114c014828d084e2b9445488d3060a120c05882010cbe3c44385876480032a3c55384f1001a22c408b806508de05b40b8805506ae032400088491386309456683e7078e167c0a18f19115a209456487c51c510156089849711b62b841f385391abd000608b817102da11bc00680551b8a0f0c6c788ad116a20840648917108221244e184f51c1e2d74000859f06221bf44c2405580ca3094241902100aa234c2a088da896b15ec278845f08ce11a408b8b13116a218c0b68131122e36dc0b084b515c623744a088290782327c0218065001a1ee424b83b314d60324420884916ca24dc0d2862f09e6197c29a8a1913ea114c02180c9105624244538b13084e0c1427a857d1e221a0426184f70a1515ee5e185698ab62b0a2b3c16d025a0ff4201841305e20bac3c4455b911e13c22a0c9911d0514e61e28bf889eb08bc45a8941122e218c456811700ca0e4c27a4537981e290a27fc70506e21d4a27ec59d0b5d13ee36b828505b909de13b82a50be113c62788c0f148901ae31e806a89eb21144998db702e23744317865f1d7a2c6c01085b10f2a1e6479144f189e2290a279c607039913c652284bf9e322c0c52043b3971a2a9a066c58b0766033225bc5b7186630746c9416782ce104c1fe446b840211aa237c1f31fd911b662d8e890aed11ae0f981fd1cf5119608b8b1308bb04e47f04437915a0a7c4b743e990ba318a0f1c7fd0fe21fbc31d903c813f027c0f14017874a005a1e7c5f916910efe0298a8286871cac3fa42198e0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ad635a827c8d671acc13e46b78d6e09f2358c6b104f91bae34e8ad68d931d1c13e44e78d3a139a355c69d0eb11aa634e86ec8d4f1a7437544e58d3a1392350c3c1161e0a3c7de4691895612a41d484108b2f10ec517454b8a96165a344c9c1111e26aa336c40b089a12a2335c407095117c603e814f0be22df4070462988ae26e45dc80e08c2f2c3c14787131a61183603b8a5682f703840bd8b7c8af70e4c2bd460b80fa102c18146099d960b943b645f18bb633822f6c40b094d17ae3ff87908b8f116480745c58786108a13ec5c51591018e031827c8b8b223c52040578712015a11ac47b046917063e18b468b570664579458b826a084c0b6457d8c0e2192241c913090515ee1148441092d15c62df85bb026619522b6c22304f915a637187410f050bfe03e86e705fd159e36c8a7c8ac300342e58c130c7a000a2a8c18302ea1742028c0390aa2135200fc139022e0f04006890f12322be414f88b7105a3f3c1f88cd507b605bc0b6846f06c23bb400f80c7163602dc26c888700a1156e00683c30f8626122a0c28107120f745b1833a8a7b05242e845398f86107c5f281970332336a1a0c97f15fe0d0229bc00d0f750bde17b851081e704e4079453585421b1a284c00d0f4a28f2168c717067614f434d405185a20142047c7ab053e2cdc04744fb88620f5c1ef83c3021e298422989ea89eb1ccc15486aa89931f0c70e44bf85020b72246c10f1f11121e2e284e2890724f4598446b991a22cc57688270dba0a2433f8d87185613b434b445d97020f72221c1f114fd10d607d8428882f0e541c08b42882716443c3440f83e62cea206c479083e07ec3f143f587860a3c21c83d686bf11dc20e835f0fc10f3e1ee894b0f362eaa1e3c5230a5a1ca21d9c5bf0b7604fc2644391871213ea178c9531cae3d62172c7df0fca0d5c753400f8572003a165cc6d0d350a36103815a850707fc43a425985120b82117c56112e61cf2106c727135d07de7f08aea82ff0b044f7417987c6105a077c001156501ae22e8aea80ab124c57d8874800301940008112800b0a4c789400180aa1214002800102f21032000c001181e01aa066c00d16d501ae02a8005086a01ac2198a430fee0a0c30d86131f663502035ca63000b096402a84311a3600042428161000a0a340358c0f059501ae5dc84290fee1fc42fc820d079e02fc4d480fd03ee0332002c001181e015421882591f5610a468d800105ca01ac0778d11045e05fc6fa8004845f17f430d8d411bf6342c13a887681df10c47d581c3045e1fdc07787ef0c361d0c49142e5865e10fc25f822e8597290c22089f2851b0a346bc8a16851b110c21f89e484b310bc000422f948610fc51342218c0a17fc2d5825880d737f46ba871b144d000602a8001175a27d2000c06b00aa10c42428161148a10cc2098a6b00022aec1108a5d206e0ff2000ca4500d6284c02a843f145212140b08413022e00045e18ac3045e0f1c566422f845e0e4c24a88fd11b604b457083fd1fc501ae02a8431090a05845228441087e10cc4fa8a2914d601ac55d82cb0443166c02a844113ea045c00083c11f9e0b9472088bb117e0844117848d0c3e2b8457388f715862e1c62782f10ff2289430c86790d1e33fc566406b938201ac110872706360a32172c13916210b2e52e8b191cca0f1c0ad82e4851b25c473283ab19ba1482110c31b1382034c37d852b052e15b204fc275170d01b60368297008101d60068cf680ab019402a8075013d07260068d08813f01945688055813e223c02a416b8f4a2c1202ac09f1836015451e4167971a28b204fc00100aa29141c88117001a121455d809f07662b0c24388d911b62374117895315c22b9c44e885f02e205b448d8d0516aa17f4029812d051e09e425e828c813f01540e48acd000229141c887f91576166c4e08117001a12140b08d2d0fe2187c31d816b1592340427a904f01a6059c55d8161025a3d3c6928e7b0422088404f89f482d71fbc3f88abb0b36045c006848502c219fc35f83f5115a251c6e28f7714d628a40b58451206d078e26b90228393000402a8a450722045c006816115761fdc0e48ac30bc23c642738ac9138212140b087f10fde187c3a5874318ce11b40968a9b03ee0ff4201841305de0b2c28c80bf0b06190406941c99e32015455d859b0fee00045228391022e0034564867f03c6284c36281c9115a0fd63f887ef0c3e1cac1fa41e39382078c08b83b90fee34b43f88f3f0c3e13dc2368a9a87eb0a7c4a985bf1b2e1a92178c7fd0fe1015602a82f107d3223c29b42f180aa0004522811717860ecc46d88dd11be2b84573885f11ee07246af891b07ce1e741e282930aca26fc5478acd1586313c178822f0d221a3c418817117ee01a21d9ce071585015602a888f00aa26ac5c687f70f7228b424187a3207e1c842c58a410e8e1ef435e878080b3003458240559e3227040008a45022e14243ad846b1586016481f822f090a0ecc2c883f5123622d443180548767045c56181610bca139454d85d1098604b43f383e880b308bc5228001090a058452e840f07660f044568ae31cde2be446e80530d8e123c15082d506ee284c18086e90dca0162284c7fd178113de2c88c4889eb3c0c05f44f18baa1424272446b8fee3784566822f08d5121e0068001090e371457188dd1c0e) (ReplayFast.packedGroup 6 0x103e4dc840e950f26e46bf422193720882541c9b915c900be4dc802e821b26e408642639372098a0c2c9b9030911fe4dc847e873726e41cd401b9372006a540c9b91d4d29fe4dc8b4a846726e411943f393720fca539c9b91e6d0e664dc839894d326e47cc44c193721302412c9b91049299e4dc8f5c94c326e47544a5b93723bba0d1c9b9034512064dc848094a326e472c4a4193722c5251fc9b91c1108de4dc8236946f26e45e84a33937237ba421c9b91085289e4dc8b42930f26e44c34a259372362a510c9b91b3128664dc8e168a3f26e428f480f9372203a439c9b910e524164dc8904909326e442448419372210205bc9b9016d23fe4dc88fe904726e44114a15937235ea508c9b917bd281e4dc8c8e940726e461249f393722c6a4f8cfd71565121e33c84870cf927be2c3867c93a3201c4e849ed817a2a1a4f5c0651ad925964b2866a93cf163c28949e5848602fa4f1c58f04ae00624e9c4e10bae14424e8c6150fa9270e2c687888a8b146428b8545001526e64dc8a36938302fc43789378dfa1e1a47ac5dd04aa19f2304ce190c1122fe21e8936881b1b1445f402f8f6200ba159c47505650ece3d983b2844b1ec4112435f8f860d7a1e9c7c3081907ce0f983d2898b23d426242358f5a08d217ac7b305e908563d6821492cb101c4b444f58d9613d225bc713096d005e05c801680b71ea402d41f18dd207c2128c40b04a120662ed896489931eb426445c18f5a17022f8c4070be11a7620284a88cf71ffc34e4003900a000a326c7a91031177e32685de8bcb19342f245e18c9a178212dc64d04b51876326861c8b2b19342ca45998c9a1662323c64d0c8d191632686448c93193432440198cf6006233ac675003119e633c80188cef19dc00c46738ce6006233ec67d0031094e129801884af095c00c424184820062121c243003118c631880188c23184400c460f8c1e006212ac255003117662ec80188baf175c00c45dd8bba0062334c669003119c633880188b27164c00c466f8cde00622c7c58f003116362c680188ccf199c00c46658cca006231cc639003118ee31d80188c6b18d400c46338c66006231bc6370031161e2c380188c2b185400c45818b0200623fec7fd0031092612480188c33186400c46638cc60062404c8090031200e40180188ff31fe400c424f849e0062403c807003126ee3778c1880071fdc40180029373223c55349b7876e12aa4dac4e10d6d23d60068d09154d110e2228b0e83e30edc4b940038886000c00081f11569000e006800300ca2782368cb0d1166209c4568af9051219fc36886c511ea142a368c67f05121b44261850a935f166c53949ab87560e7405f49a9881226660a383fc90431ba47aa425184a229a20bfc40902fe208403e84e2932b101441f49918a9a151c28d497f9f3602fa4b9c40b1969006600c8a3e92e30a146ae4969894e08fc437496589c214f23f6c6c90fd9229e20288a6928b1bbc383493f8dca20141db871b0dde1e0a49bc1d30a7124c603b8190925711ec39a8cbb0d8d24a60b8816f043e323a15acaab17aa0ad40988dd692470f0c21d83d682b30564484c2070955229e2268427085212a42538369114d17b622685ec8f1711143c5470d825a1c3247ec2a10d6d23d626680c891cb0ddc61644bf871212fa46fc40b0802149a46ac409107d185e21f861685ff102416082fe91a72654448c14b017d0ffe44883fe919710ec1ee40b5816a047c5a543f1853e254c713436b89520dac10380e3017d032615583c1001a0fc467d81fd185a28841ab80c9200522fe155867f0782003408b808b170e361c67a8139026a22b445984db12a6209c4778f1f1442017442448bd817e2ed425246898d1230ea2f8c6890be118a6344862882f71a240bd48b98d122ea20c0c6890301005e344801691631a2452848af8d122afa250c6890941038634480e091571a245a948218d122082293c6890a4d22a63448dde914f1a2460f489d8d123472444c68917251cee344873a874b1a241d241b98d1206e21d7c689075d12e634484b88a531a2429448858d122e12295c6890a551486344852091071a244dc43a18d120e8243bc689180521be3448bea90d31a2461040bf8d1202fa433c36b059114e621e85388ac711142b1486585761ad2251ca4b13ce128c52d48618c4e370432d485f821e39e242bc00d1285213e000896488c31ba42c884608d3b1d2c3f945698d3a24fa27fc69d09fd09f62b4827c85ff0bfc13e484b9fd609f2278c69d09e105fe0bf827c908b305413e42918d3a0a4241fcc7904f90f2e1e5827c907b2b2c13e482f8d3a2a62415caaf04f92086465827c90331a744954817a09a09f23b3c76704f9203656d827c8feb2b5413e452f8a5e09f23f3cfe704f91f8e7f4827c8ba7174c13e47a38d3a2b1a3c6cbcb04f91d96600827c8d731ae413e47599e9609f23a9cd6704f91d46604827c8e9b3afc13e47499e1a09f23a3cf0b04f91d065ca827c8e7b3c6413e473b981a09f2399ccc304f91c9669d827c8e3b2dbc13e470d971e09f2163c2c704f90afe15f827c8d5f1abc13e42bb857609f2270c4e104f91bf63a4827c8df71d4413e46f58e9a09f2377c74104f90b06160827c8d5b1ab413e46e58dca09f2373c6e704f91bb634e86ee8dc71b8c13e42cd8d3a0b3235dc6bb04f9)) (q (ReplayFast.packedGroup 6 0x1024389867f0d7e2acc04d80e300da16f40b589f51eee2534682406d80e2059453e840911aa010404c80d900d9038e2cd84bd007a1a4c0c48947129e252c096829f122e25ec2df85ad0c9e1dd204dc16514fa01c420488d5048a038c036c9f505ce0be2007ca13081201b4007809b12c201c414b839d05c62b941a1818115990d0e1d6882083032acc46a806d12c20a5c17182ff001e1024038839d030227d40b28a7d14ae262c173c2a1148a166c2db882f00462b44682811d121e3b0c4a9861f06863d5a171ca9b052e01c40078409073a06044fa88d515660b8c17c82a1058228e408e8a4485c7003c0b28a7d075a26ac56682410b1205aa04dc9a91425003e03689a9001d01b6204860d11a5003e204896100e20a5c1ce800f013627d42de80a1113a064c036850d1edd003e4b080710812295c4c582a105822a6c46a84d90b6e20bc204816514fa295c7b786bd00e205ac0078ab30bbe06440c9812d0b7a0fc417389f48137295c46a829705fe1024038816514fa0eac04d8cdf05c615ac114816b15662dc468248d380220ae44c58a56916318cc3078678801f05ac20488b104a6090405f89ab057a0c0435e85370812003c51148b19162295a007c409028e052c05f800f073a0a5c4b048b19162234c2048a4305823cc44c54a438bba2a6c55984090172003c46a82e312c2051c79881890542040451c48b1881201dc0a380b9001e0eac0b588b1058234e4180852b0a4214a435e853701a522c62048077028e02e400782e316062582171c3ab1ede026c074858f05c505fe03e85dd153d05ae46a8a4502d632e4521416b82d623545228065148e1e940a585b7160a05fa01fc461007e22c2210c19b032e289a0b5cbbd058229140b588d48837106c3cb842094f3223c51d407780ee094c0c848d598a62352498ca31001a237a483c7b514f9237e5828a7c91ab2aec469cb0311a9232e51e80591575227620488d2873b0e7453c47cd80e23db2047c60d011d17c67448d0485c7164c353408f811e1024200852706021af42f8408f8812023c17182bd01c212943e684ac8ceb201c25645f191aa2c040b245eb87862ba22e3c64b0ce90b9e4878d0482cb0594173900b0b790b9e0b282e7153601f4483814b0a4e171a0b2c08f148a0b9c54d85f1157601f413a89f50bd629ac559811d0f2222d448b8d0502c917ae04789a9113a258414b8a2913ea29141738a9b0be22aec03e88d5156633ac48388cb11be341456889150bd62bb47bb8acc920f10245be80e10311237e1738a9b0be22aec559859b148a2354417812d119618946828e890b7d232e03e816584aa17740b2489d811e09bc80c47918786232a173c08f08121e440a78b7d05ce03840c4803b009d1e46047827511aa1e440968abb105e2acc26c8cd51ee2224633f86c3120d059640381648f232df4070840905ce062408088d515762acc1fc82a114710b9e047840905ce0fe229ccb4f1535127e5ab8ace82f7074c29c417380fa17740c8416588122274256408f8f221fec0b98ad1100e05940bd82b9057a127c070889102e62aec46a84090c4a20145228ab30b7a2b344fa8e8f1a0a2a6c487807d1d56023a44ecf250a4d2246204814f126222720b9c16502f60af424f889102e610240a5852706061af458088d4912305940bd82bd01c210243068190893f03842048251112206320bdc40911be183417c416588122bcc03e816511be0be20b2c17b15e62d3c46a85dd08120a8415e8c51025a052c4588acd1d1a05920bdcaf5093e05ec20484a495eb0ed452b449f91aa127c579860b0d7a2c02579c40918ae177c4034af18bea1912574c43918fd2b961298241017d2b7e2c780be8717163c33e437b87160dec411444f889e399256dc2bb13692b5e4da85d3054204b456949b78cf219dc2c685e2920b407448247db901226da063c0c713e5168e2d1813d0b7d1be606782330cb51a7e59b869f09ba390c47487bf10e51a7e3ed89850d3e1be426e88eb11fd0e8e1d180e0806b079401a81e6819f033c32d469f966e0a7c31287990b761e4c34f8e42819f033c32b4ad5880a201c34e82430a4e129a11bc16d046e05ba240c80916a10f8e1f18361021e2bac45a88630b1605bc0fb80c70901260e39f876e836710a40d980be8237046c266898301a92b4e0068c9a9597281c7738840913b33bc44e4a9990122a62563c2bf173521b6573894910d90dfe73a8ee110460dfc2338490958b2b145638ab11593033451d4ac78e82305c55a4ac580b228ea4f1c5d713c525f6307861512f92b0e12186390031278e2c6863713c619ec4f2801895831ba41db8c92833306640cd8a82957f138c3584abd88c639ca55cc63b0fe12ade1d68c48921b24341a54aaf89c21bc2554c5d70ce52a9e1d087849543090c12b80be91831c8446048b9889a3eec30e8fb511712a7e2c68518953319c42564611849e184433c49c38dd2270a54ac07b05f90ffe1ff8ef29383183c30a89ea9373163437185d709c224cc4e9867d0a32339c01949339012095c12189c091db086c50c48e791da24ca267c4cf11ce23fa18ec31d0e3e0d2211bc0c7046d1b464dc86d0917f26e445f4929937224a205ac9b9016903264dc80c8881b26e420645c99372172200fc9b9003d249e4dc8926882f26e420b42e593720b9229cc9b90a71) (ReplayFast.packedGroup 6 0x344e44901902216f23b5c71b0e4227aa156c471055a1b1a365c77506b21daa0b5ca450f7a29144b387a7145a28ec00089c902d63fba342c16b145913d636587310ae615e42b786250c4e290434281631caa13d2469c71b0e021aec55786b285af2e3416b48bd827205ba454c61f08ea1fa2425c6250b362a2216bc84b0d7a0aac1678ad1004629f436b8acd05ae059445488bd13be0ec422b87230f061bf407084aa917b008c53e83b107c205842088457094d22a636b8acd10962b44011880514f90b5e16b8a448cab163447a45a396561fa216bc6dd15361af415582a105ae26d455d42d79566212c568802314fa1b5c56682ab0d7a1b7454d880507822a3c16b82a30542011c2cd88a9025e22f444e89f5048e18942d18925116e0fd46468a6b0202276c626874701a5168e3d6855d0b46195245ec8050b1a09542ee89bb0cfa22be307861501a522a64ef89f102722c9a404c80912661e2433c863510dd229e00a800b002612ea44ec4451f39212e15586bd05421b5c4258acc911304e408b8900891b12340878fb08d1f24446824609878610ec7ce42f5822e18942cd87ab05ea04e44b783c1003e0f5423e8e7b12422ca41ed85b1125a29cc6db822d11ee26743478608859b2e8c16646ad8a9a264435685128f2b18ec00c469f8db228d22ddc625166e0a7c72185e90fca1e5c3ca869f0b7521f61e4847517c91a1e34382a51e59216642c8164906f1eb423e8a3314b63b8a3d7c7af09b20a7c4a98e450aed1f261d88164889311240b2420395ba080c46c473d88922ee239cc81114651bae5c68a7c8d13163437189d28cf7331c193836f0d6519d622b81648cdb19fc26184c707e5193e475892689433944531449f880a127c40283b7094d127e20284a1059e127c007464d880a0b3c453800f0942265432688050c1b1bac3da457f821e1e2a1f2c57f106e0f922f8c70f0e2e21ca2dfc5bf0cc117a63118ea48b7f17a432f45bd843a08c442045ad8bfe16b22c4c5ad0acb167c2ce8a828a1b0d9443e407780ee2972282c43d0f863cf40e981988a072a442ca44eb916e25247a343f9871e2fd21f8c3f1156228ec559800d160a1cf45158ab487df0fbc51d43f195922aca1f7c00d0f762aca1e6cb8d14a5072651d81c915650eae30f867887470a84569439d801e29721b5c28f0d350d4e6db8a82868727cc23d802e86830e8c3364325857e25ca09ac21b08fa04d2181c3c908ea1f0c20f8da70b810bfe55086770cfa18ec56f42e98eb6287437487828407254c57c8ad90562119c7ed418588d20fba09ac135042a189c101410d916e238c220810d09d62b74234818485cf201c3ea42df9666173a00ec01d004e0b7a171c3cd0e710b0612a84a885730dac253429d9012270a148c6f1157d081e3ff867b154219e20bfc6e715b505960b28a1682f7188c3e085031f6e033c430823282cb223c51440fd85562b4a072c01f0ac9013e1e4817a80532014148400f9426003c03b817f02ca0a745598a45057a10144ef802904a6045c00188a714d6013c51480fd0d1227d421d83c3057a10141038d471e56222407280dd0f120c0c79f82750c7a0a360188aba840f045c00188a714d6013c51480fd0d1227d415e8405052212b407280bf040e0824303843b07860a3c3c88031116a2aec48b8c590baa173c2828a9a81fb0f0c35e86e9153619fc261828c809f1014659402993be291408b82b9057a0a842028acd005229ac453844d1152094c3fd84a5117a109c4fa8ad11dae035c303804f065203f43e4834e81fb09d419e89551eb1013e2268429143e03f41fe4029959a277c5228117080a00a43fd8cb30bd628a2014ca4507862b344ef8117001a0ae415e82a1080a26fc56887310f86094c1608961009e03ac55d859b1c86268c4cd88b715ce21e41ed8db7125a2d540148a108583105408b85eb1eb228a44ae84571d8a22dc4fa843b1be5094e403825313ca12b214ec165201a284a146c439051e1172129c2570ce9020620283f9095a0a3412b8207000e004414e82f9115e02020bfc00f13be03bc1bb807714260edc1d48acd145205fc1508a45001a293c7bb8ad1128e1fec4a987ef0e563d5a0c0c20b0bf505fe50980770a4e0ea451483b7159a10141bb83f9041e3cac5688a4f148905de31a867882cb003c4ef80ef81de29f2071c8b51166245c5768f3a80ef284c00789df156600044ca8a7c8063341408e8b98801f284c007803080db1ba40bf4031959a059453e88d50b6e10241fe8cef07f601dc52b812d02960a8416084e7007e2a6c0118ad1064a187c3fb87f0801f003c5148a1302ca29f446a85b708120e34036827507f601dc15082c105d205ac27386bf1eee1c4c4a5834112f62a6c018856b0ee9026e08e8ab280db284c0368077881226641a983fa80db284c52b8a13081220fc50988d50b6e003c0368a9b105e136403b8ab30bbe026c038800902ca29f420488d5032606442de812d02d627d42f88cd480ef094c509800f00da2a6c46a84d90b6e20bc0388a2902ca29f42048077031204b45598cd5123a25247bb816a80ef23542048101156601dc0bb83fc80ef166c26c85b7105e01dc0968cd5123a2b9c7bf406d80e223542db840905fe139c03685dd14ae094c4f3803d032501b652b816514fa23542db82ff105e01c40048a29071a))) (q (q (ReplayFast.packedGroup 6 0x15de31987f088db1c8452188030fda1ff43198f3f002a002c00989350f4a12ec5d9871c804f290c3ad8a4b0c6e18cc01387211c023cfc49a87cd0f4a17746848b0a804f200c52586690c6e009c4b385e3102e20bc180c8df0002291a013c8030e82292c31b88cb1006291c5258637105e17740b0861f0eb62c1c23684d90aee247443d89490602009c4484a578cfe1b0c6384a4b90061fc2523cac51565290e4018fb2947314243dd4a2b8c1e185449a4a2990061fba511c00d0f5a28b250fc9ab052e0d1a427c02314f920fe4da8a0a8d171e6434585b08dd7130c1ee845d116a1e6448b8f7e8813044c03280750dd610222a2c5db00fa1ba43a484e1109e15842a2440980ca292c53d8a01070e10242db8a1f09ce20fa50fc5370d8220f24ccc461017d262608e878a930322dc3c849738a3e226a07cc07d12e60f2c15f80f9110925e67c38a8285ab131447986d7098615cc280806109f2266c49d88bb05aa1cd4397897910922a4c41289f892f3003410081f31d790b5626288f30dae130c2b98501133625e445d8289001a3fcc74d85e90e161c4416a841708fa1b1a37bc6f71aa90926124886a92d7260432b43418c4a1cc46828341044e243c4898217166e24f47218bff1bb611ec540496982be10b24b1c3a90cea12ba00cc67d1f2200621bcc37910d524a62c5828312523bfc4f9494d845a3bfc0b8492b8c1e2662491c31b10d5240e2ed884e91e32dac45548839cea208a07cc0e101f11dd61148a5881270e2414080928827093c435435794c60a244914355875e12aa141c2830eda0d541ab86c6873324ac1cc8774863b1ba420942eb863a0bac4f2484f8dce01f40bf881911091f1612a88828f5f1f144c447198e32147c4b5439f880e19d442c80e1073e129a30bcae11292185a21bc437162514fe33e86790c62178a031c281044611140314185827e0612112c4750f8608921f2c96909510076362801c87631c1c18c80be86031b0c261867f09b20ec43d7894d0a7e23c45f383e509f10b36166830081cb166c072440d822e361c0248289081900fe05c84f708c200fc7b347cd802a1f32084c59f021216ba241c48319e119b6266866c8b1336ec34d8c5d0d2e1c4411086830b110456266811518b91f36009800b109e258a1d8c59b0cfe130c3d7890282cb0ec40b2467b8f9a0592197c32f0cf50f1e19783c681030cbc0404a17954e0592227c44f02c9284655b8164921b24340b2431d863a05924f6c32f13d927d66918164935726ac0b243cb87960592314c62902c920ae41581648d231a440b2473d8e7a05924f2cd2102c90836106816493c33e340b24219865e0862191c32302c917362e6816486370c6c0b249dd95fa05924edccb302c927661978e62936726cc0b243af875e0592169c2d302c9220e441816493af0cbc66343a1874205924eacd1102c9274e6898164939b30dc0b2472997720592393cb6d02c91c8e1978b74813b02740b24319863205921a2c34502c90c5618a8164867f0cfc0b2439f873e0592057c32f015d0c7e18f81648e3f1c7c0b2450d865e1ca2050c0a102c9116e22d816487530ea40b240ad865e02b2053c32f014d02ae19780aa877b0cbc1de4329865e0ca2193c32f064d0d361a6816486970d2c0b240a5814a0592238c72702c90a66197829886570cbc1954349869205921a7c34f02c91156391816488a311440b24297852e059214ac29502c90eb61d6816486f311540b2405d80ba380a1b3c9531c620de4154850d06cd03ce2ec867680d7166c08883c9087601ac0798b25043e084c2388d4913e522ae0a08acc8d1f254448c811d038d193e5bc8f58817b102c05e823f115517b62268321084d0d0630386250d1d0bee1a085ec85f30be417d807d0d4d0a0e1b183650d8d08061008282868f0d1c0b2438794962354500422f87120e1c11740f9832203e40c9401d855614cc144895d116e230c44a8c8d003a03222a9c1111bfe16bc49686031431115e32784de87631c9c22b88050762154c16949119222277a4e5c3891d2d27263898a8c8c9b1134326491192221ee21c1ca690706208a4e2c4e10d7526a61e48984933318c433b46cf9392277c36780cd13b9055631881550bf619dc12181ba9317038c64e494d8cfe262a454c4b715de0fd23c3c4391fe91b3e4ef86cf12991c562c686e312651b3e401896713c201944e786cf13920b4c0b2828f13be1c5422689cd001a0fd445688b3166e2bb43c38be113a91e1e03289cf076e1f0c2c686e9053a1e1c384872b1a9624cc4ca86791152272a38ac9c9001a277c38a858d1a12275238ac8030d9e1f5439089df12ce278403289cf13920b4c0b2828f1f761c5438489991a96254445b89a915aa3be44e349a993960f041fa8443139a3eac4e249999006259c4f08065139e266437283b7126612aa4ccc9df129b37d44e346cf9392277c4cc89d70c3227144a6896713c201944e788031e8a1b3c4dd893f0d7a1b8c6878f1b13a91b3e4ef89a9138e1b3c63b89d91332253438d896713c201944e788030fa61b344ea85d7158621bc3c28745154212aa4d4c9df129a1c6c4b389e100ca273c40183b713861b344ea499993be16344ea8967031e27824c5cc6b0f5e251a4b3c8030e82277c36087bd13bd253630786150e291ff63fe86370fd9248637187509223) (ReplayFast.packedGroup 6 0x866c987a10272162c0b68211043e19e430f896f124a24744618ae71ba22d54010806913e620c423d8b5a802f1ba405d858d169a0edc03688030c1e009436780ab10d6093c1698523147a29542228b89145e0a3c350835f116a22cc38a891715da19e434586350d3202fc25e80170a2a02bc3578037152905be37480bb0b1a2d341db806d1006183c0138113004a1b3c055886b049e1e84169852302e205bc10886790c3e18d420481e3147a29542228b890d420d7c05f801700f601440578515006e1abc17e41e38dd2166c09c8a2d13121ef445688b506be0a7c48b80bf1d62313c03d81e288132ab409c8a52849f04440878a3a8307009c08987a102ef1eec4478fee815701b4401860f0176116412780350b1a19e431a886f095500d6401806d0c1e02ec22c824f0faa009429f877f0955009603688030c1e02ec01382550caa00d42ec802509c602ac22c83f10faa05dc384818303ca17e4308856b0efa1ddc3588b0515762a6c26c8a56815700d42ec880300da183c05d865505a621ac20480aa82ef02ec036860f10061f54257886f0efe05da204c06d1006183c05d8027006a17640128655081100d6401806d0c1e02ec16982550caa24ac33b85230cfa164c2fc803510d602ac01380250813223c14e40ab948a2aec54d8409156500d622c81e7006a02aa204c11d164226221afc6bd0d8224da0ddc5d51ee6055c0dd42619e9e17ea05dc0270226305c427406d804e044c036876b1006291c036802702260194518880304c227043ea843113d6161c42784210eb60d7c50086e50e4e1e2405d828f08120ddc1d285670d9e29c408b84fb116a22cc48b88a108da2d5453b84e10bae18e42e5446d897a1a346a9855886bf01b4013811300ca28c403a884e84c301b4013811308420d7c0328a710ace0982210c027022601b4427826b8d8202ea130c0bb109d01b6401826b0d7a01b479f8261076e11b43c48a9b0b0e034c361893e84c301b479f826b0d7a200c50986c50dba2a6c2c6871506be26e43c48ab301a62aec437861513a2195433c843109321b3c30f820f1fde10dc812406d84d61b04036826b04c2185436d86d912160d7c502426180da09ac7f286bd004e200c36d86d9140a3fbc2c6871506be26e432a86791216282c367861f0c96083c39089d10f1210c424c83fd086e27f2036c26b0d7a108449f84770e42230400a800b002612e425d84550db2235c344883d0b1a01b449a82610a2a1b3c0298943051e0f0408b83db164622f223bc421127e0edc13586bd100611b43c485870db22c2a210c6c104d50d7e401847684d710841af886b0f7a09aa1e9c71b128a122c3ac435f9006186422c8fba84d7200c210871b148a2acc08e89bf04d629ac22687d50bfa0d7c5eb833d117622341e9816112ca29741e08c8d07d622dc3478a9b019211de2c686e313750f4e401871b089a1f542fe8a45156604741af8bd7067a223442e8fb515421bcc36784271daa36746ff8705063e2a6c263878b0956163445a837710de1e0448b82dd03da1b8c27e82a914310d7e2268fb515421f6c509426b88421c6c5228ab30de6009c089843b04d61b3c1af827505120a3c00786750f9229741a48df3060a22b4462887c86bf009c08986cf08760f0c08e800d137e2a3c40183dd0dd622b445a88b31536231459b8863122e2bb46ea8c5d098e21cc1e9835f108211b46ff8a1288db0edc4e1426b88420954379880304d619d43e484aa84d729141e18ab3023a26fc547828f07ba1bac45688b511662a6c48b8aed0b1a177432a8dd518ba17f456084c7099a04242d78a1311fe205453f859b061209ac55d82a51371108640182071e7e034c30a89d11ef20b4c218844d10d629ac522828f0786108432a8a9b156604743754421900618544e88a45089a29ac1e182d3051e3de443584310a6226fc547802702261b3c08783dd115a22d445988c510c6245c5768421156604546ea850510e611d423b847914ba21046ff800e88431a043878694860304446ea42ff883a3cf41838420853b342451a4207804e02ee6028112804f11b433480270176095452188031162081c30a80d3002a002c0098857053a33dc485429d81a6023c3a08ce30d822e22103c803004e0c0405d82070caa18ec43780bf0f0a1e243648c270dd902ee0138803017619a41808aa10d9a081c17f863b10de1e2414e86bd0f7a284a366c6691006009c1808aa1116202ec521861501a6242c1db89c30e821b345854669804e164c40186688177009c40180bb0b2619a63f8863b12fd012e307804a817702ec4b380271486200c1808aa111620bfc30a897d1a823b5458542ff840e19f431b85e281771634401802706022a8445889e3059e02ec17f83bb0f121af433486630faa11340434669804e290c10386150097012c51542ff90062ae405f40bb9006009c2c6830101760bfa180c3a71a2d0bfe05f8aa10f2902ee013880313c6163452180bb0776095c17f87891162185451586bd009731dc06940279006009c025861513de292c5148bb10c6e1b24572882f0602259a2bbca0100022822025c577004e290c4018d6d01a6005400580130f9a12e425d8a4b0c76012c58586d90cd1012e2c68bb1009519a6521857701a6002c00a801310ae1eea2bbc8030aed11b623688030aee3cfa236cb0308d9)) (q (ReplayFast.packedGroup 6 0x1fac08944fd8ffe044a27dc7f7022513de3fd811285ff10f417f40c98512032227ac5c30ae10fce3cc83f2809f10f402742379b2608da278c8b9002d0ee60f78a40807f0ee401f44d98f5213d20f1c1e30cf908961e4822486b3000436842eb852a0baa117c359045d133e144868e8943003444443ff86360ffa0f9c7ad03e5126e18d850a892b0c6c7e5448b87861e1a17ec60705f90b1e1e482c6830b1ecc0c24093888a024a244c4b1099d103676a840c89031b5c4e444778dae272a236c7a90d0d118e2a386ac889f16742d642c1880e0b0202ac31b00a9085623e821488830c6c5b0443f86363d0218ec3b906390596292816488670ee427b442186363bca200c4070801102638d894481071b6c04143fd81b6152a10fc21f14e90fb6006860c87a32b7444143ab8002087a1bac6330225055e0ab86390b9d0c8e2b5865886370c6c190c21f000205ac4ef431b888221ac219843f06ea274c21f8433088221ac1908375048a02742ba831b0c3605ac069431b887e10cc220886b06420dd42278245063610c44478322864310cc190837582d629aa1afc7f902250c86220886b087e10c419081a906571ca405f432188822e74435431f8b72137a181c7990f3610c433a8459051e32bc43541cd839a0744046819885972a6c04184c305960b72140c11d001e0a04535879111662bb400b84b715990bf6088822303a1011e2db84e900fa14e45ac860b0a4e08fc54b4045808a011c56989ac85bf10cc55e416b911e05aa163c45f07d90af610e846309290a7615d86ba8283005c0a0426b9712294a130d0150281087e559806502260fa43fb8ac484170c7c38342078c6e044a0e4c117039107ae087856283c71fe42e341bb948a2bac52e41b99a0a318429c41839046289c40a830d07a2366a04ac83b012905be281878082ab07ac43540ab948a10e40554133955626942cb40f38c4a3a2a05dc591137902be42f89de815b15fc52240ab961a269455540838dba2a6a036c14701fd00d6309886a80530b7c2fd40278022056c3a64025883a107c188819b12e5008631880f2802f009c089806d0c1e02ec16980250d9e005c5228ab3051e00a453584391be622b445988c5166e2bb40108a9b1daa224418180768043009c08980250d9e005c559806d1006183c05d8a4505a600a453584391be622d448b88ad0f8627c42f3858d006a1c5433f855b0b36008455d4035853e0f0c00689bf0cfa19e42eb861f1576166c5aa8be9026624b409787af130d00a6036860f0176005c52282d3156600a44c4899310d500a6401806d0c1e02ec22687d50e1200d42c682d3002e2914147802711662bb40418bfb089a1af43628a13076e2d340148371084d020e401806d0c1e02ec22687d50e1200d42c687150cf202062fc8428806b01b430780bb004a005c52289f105a60a3c5598035153621ac261878b0033038c45a88b3122e2bb43458698802f009c089802500da200c30780bb0f42005c04185e309c6006422687d5085217e4339877d0eee2c143584019802e020c271802702261e8405d80191542020437e8bb30d610206013826a8033200c036860f003202043ea80170106138c01285e3004e044c33e877d0eee05543584019802e009404185e30176009c40180b90b26095c00c40818106020401280bb00da183c401886f093a18d44db40818106009c08980250f4201b4401860f015a02044db8635017e1eec35e86c10dfa1e0a040c43101760844550849b015602ec550806d1006183c0418017004a0ff41fd8261057a19bc04040ad8862020c01381130f4201b430780bb05a614b4056821104862a8424d80ab160a1f8c37e82c706560dd2055c027022600943678017015621ac12787a1053a05542448c9f00a61eec03a86d90d7a2b1c50240ad802e020c27180250bc601b4401860f0176009c089867d136e12b43be87770c6a02fc0aa86b5057e0b1c2084083802e02ac435802702261e8401286cf00da200c30780bb0c6217ec0ca80af02de1dfc0418b330b9e19c405684ab086206ea0aac7a1160902b622684aa810702ac03685230c1e02ec16980af0b2602b431885fb002e134c012812502aa11340db84270c9a02fc1908299010601040dc4155815e02ec0b7877f00da183c013811301561e844018155153210140bb416f802e009c08987a102de1eec36d8be1140905be00b8025015601b4318860f0bf6200c05d87d5089a05bc2728431015e164c0ca886b004e044c3d086cf030612043578733017e082c20181bb8f761a7c2508489115a231453186d90f862cfc20f416f82de17520c1c6e509ca13c40b7c1bb166502be1038803002e01b430780250a7e02ec35e86c1126502063c487850dda1bf200bc06d0c1e200c2c68017004318c45544017804e044c3d08017160a163405d806d0c1e1b8c40440178e12060c00b858d004a01b4401860f01760b4c01383b70dd2265401482bd0101005e036860f0176009c08980250d9e02ac435824f0f420b4c00b885b10ba0a7c57087bb07e200843c58a2c8043163403688030c1e02ec01286cf015621ac12782d3203e28f4360896f0e2a0eaa00bca7902de014c05d83b7059e1634274806d1006183c0138113004a1b3c055886b049e1e841698017004228b44c487bd0d8222b438a829f0cf2187c31a81e31bf1) (q (ReplayFast.packedGroup 6 0x1ee45228ab300ee04cc535403f813e1b8c35b80150d6203740798a230dfa201400b83d30faa17dc2fa803f085217543dc80da81e71bf429188050dc6005c16484110022002426a80f301761f5403f85f50a2e14542f0877b02b21e32079c7790eee12bc819851481bb027c37186b10dfa1adc00a85e70a5a148c402801712ca20f448880f305a61f544ec87090ef21ddc21380330bc2057425585d50422082405f80dd0496145412784bd182e291454789bf1566284c5358445051e320c6ce82db108505761fb82b880671444019851881e7201404f86e30d621bf400a8017006a17dc3e785f5085202ec02680b9982e036a026c04d0f1900fe1db80f3007e242405f403f817200fc205815c81e70edc2918ce90bb60564003815309aa266206dcab3157629ac3048a4480e7129c25580e10821005604f86e3100a0054039800701b6211400985830e42411405d87d50c7a1bf42a6851500fe259416486b681b7005404f86e3100a036c3579045114e1c6c20480bb04fa13c419787c881b70054039809f0dc61d1c0098805013e160c37187210f021e241d387c90faa153431e80bb0c76138400b81b302d2036c3cb818e802b027c40286e3002e03cc26b84e102ca1d1c00a85830e4218ec3ea863d0f121e042a687c90e5605a40c7879704e2059c1e08a5310962952138cfd31489063e270818f148a2acc44e8aba84df0a3c018418f94461edc60d826e82cb1b8c13886af0812411400a40f3813e1b8c358809f0dc6203440286ef002a160c390863d0f121f2435b82a104e2109c07180ab942629ac0558a5c81c7288c3dc40db8e56027c00b84d709c21abc0794073813e1b8c06d80e302ca1d1c039800a81e705a407983cd0f42212c67b8a0a81e72acc55d8a6b14ba1eac312855d08ea168a039c09f0b061b8c40287210f121f243ea85550bfa1e0431e84d10c76005c14c86b709ae05a4511818f00e6118c0208101085e2acc0798b4e831f10bc5228ab31426277c55d8e8714b905a604f88050dc6005c4b2891108061784111824f025a146c029816910ba2b8460b80ac82cb1b8c40281650b22160c00586ef0e361024278878306de0c9c3e441658dc6005c40289bb00161c84268863d0f121e0443386af12ca178428840e3813e201437180170e92138400585830e4218ec26887810a2a18f43c486fd00a601cc3e489b50592305c0078911049e29145eb8223088a320a06dc09f100a1b8c29584bb0972258429080db124226d437e80e3059211841db8903017e05642ea82090955038e41e8df51215036e04f86e3002e20145c68ce312ca20f42f085110a2e164403f409f90360594071818f111e148c40280171566284c03b83b70782006431e83d30b2a047462f80f101b6246433a834f116e027a00cc3c1076e005c55984c3100a11540788459003205bc4f8401988aa0a3c3848019170d03c6147811d18be11145cc40e39036059404180e301e22912071c017100a038c1e984a307de14dc5eb8ed518c2130c267830313bd128e40280e307a614dc04d43d388b200d43ea40e3801a1c2422a80e30f6a040455989f1098604741238f0f08b200d44a881e5116e06c461a8a6a81c711541478709002e201429b8ab309863b540718a8b13be32343038a5d08b22592131c1b1085105be2058247095d05960b2893f02de28d454d8075140905be40281650e36005c29286ef02de1af449f8641148a2a3c4df8ab314263b54261863917ae13144ef888d11e6098c62c89190607245445b8aed191a1a5c52e830312c9098e261871b0dde24fc402875b090a0474085845912ca128c1e984d71a6a13e42b5878506ee21bc16e81ed04c5190640281650e36005c29286ef02de1af4602463d8dca312a0b2c18f02ca223c54d4165831e00340b28d091565059600681651a12034a0b2c4c3002e2014390863b18c2047448c8915116e2bb431e816508a20b4c3e485490aaa1e241a786bd04ea34a231ec017100a1c8431d8c61123222dc4c4463b88b2171c3ea46398bfa181c194c4590fa9063e522818f146909be35e86db107d086610c832904de2a5231bc61f025a1e32319cdf514f918c61448bd91e1d01ee28b851100f6166230ec5d1041e170a30dc72b0b2518660d689e08c2701cc09181928c231c4c14780e3170d183612280be874b02941a7423788f608da082c3a50209182e29f859284b7043c49441c38386096a2f1c1c30c3904a60e181288153070c05440a78386029a0dec1c3037906fe0e181be824b070c09241e183c221aa0f3c1e710d507a60f4886a83cb0794435445b88b621aa2ecc61910d508e611c886a847708ec435409d813a21aa0edc1db10d5077e0ef886a814302844354099813221aa091c12310d507760ee886a8497092c4354245848a21aa123c24710d5114e229886a8897112c435445988b221aa090c12110d50296052886a8147028c43545c78c3621aa0d8c1b110d507560ea886a83af075c43541ab835621aa0d4c1a910d5069e0d3886a835f06bc43541ad835a21aa2e1c7d70c8d16e63eb86488b5f1f5c35545ad8fae1d522cbc7d70c95044e3f881128b271fbc089458d8fe6044a2c3c63b022515d637a81128ae3190408945678e9e044a2b1c63d0225152e32181128a8f1bec089453f8e96044a285c7430225141636481128a07) (ReplayFast.packedGroup 6 0x303c53e41cf9462003453e801711e106ce53e87a50f4e0e1a0cdc5051055010e0218a130283005c1f440438c66087c00080430d9d04de2ee85470aea2b9405f88af0715010e1af82ef043e010c2848140812f0a2409b40438c6606cc522831b0086177418140438c6606cc5228289026e22d448b811d002e0924459882715da2aec62d88a10636000404b838504b20b7402183e1159a3ddc3898db51aee09ec787835b056e133444380f5906a019a021c289026e22cc413838504b2010c16e88b5122e047462d88a1115a2be418d8001159a297438983c1030a0a9c3188d7712b2208a04bc633036629141448137116a245c08e8017049222cc4138aed1576316c2cd8829115a0a7c18d800115362a3c566839304b2014c04b8603144a23a40cd867f09ce1aa407a419b948a003408984dd0c3e3ac204bc053159a291408e828902360a1c2d984bd012e139c3548516812f2a3c52281130b0e0dd416d811d15ca02fc060858f00ce078c418861500961f4c41d8a2513aa025c531819b039d0646228872915ca06440af84288607291455d8a9b023a26ba059c83112da019c05980cb13050bbe1af80e285b7151c2c942b98ace164a0d9c1b3057215dc4e342b983660ae410f80010d9d0ae615c86db059314dc51842bb84f613d215cc1b314fa0eac36741b3802e0fa40d9426f8da614dc4fd414199a605020d9ca1314fa005c15c82490366087a124c6d7159906ce1c28285148a092415d85dd06be09bc53583f51166209c57688f705ba0a84566871303650aee12485d9159a0c6c1c282850e2601fc44f833b010a0aec4a884b715350aee18d8285116e0f7c5fe810114d6114c0aa42b99426005c53e8acd0dae291414482490576058415c41b38dae36042ec867d0cee15ac10381b30edd0aee1448bfd057609e453542bb85120c6c1ef8bfd020229ac39480f3017e02742ec815485730e4c18d88b315c6209c46e82e105ba10fc24b8361081d02a607987290152055213ec40519de2a82138c44b084d09be2ec835f08a61f5412480170bba19f42a48fa90a1909b63808750843311c41d2420f8362079c1a2842a840b164c08984050d3a127c2a38869094d06de08980e909550026004832d143d063608b818c836b186c3b741b38e5627fc35d40218c1e0954010418f8ae20d520c6c01f19e1061e3e4834f03b612aa0c0c5d9065105a62aa834e82cf0dd40894165848e05540c481e1006a30f20aec0bf049612aa0adc429035202fa0a8c4a904760ebc253414d849602fa079c279035210a2054c09d017d00de1a58349006e02a2074c5870a4d038e103811281bb299445586d5153501be037858501d1036e1dd80bb89fa12b205cc50509fa164a053cde30959027e19280e0810f339c019404f88ea013c26582fe80ff2b8c4a58ed880ef29ac21c8a44809b2014009802d8a0a164a00ac3d90f75004e009809f0dc61ac400a809f09c2005c22680b908b1004e01e801508b2113404f80170dde1bf401685910b0602fc00984e1114e1abc026840300ed004e01e802d0dfa027c2c880bf0b061bbc00a8459089a005c009800b009a021c104863f00fd021e01e86fd013e00b42c880bf0b061bbc009800b009a005422c844d002e17542fd820500ff01dc4ca8fa1010d01361078180802700f401686fd013e164405f85830dde005422c844d002e02ec0268013036a17ec10780fe809b005c04f86e3002a113422c803d0dde00b42c885830dfa02fc05380db0a52013435b8b73057601fa053c0a701b7350444780d2814f1cec0538077029a18fc2e940bb824a04a439d881900ed00b600a87d10059013605f85e10c7e0134136402d807a005422c844d013e1b8c00b880501761e2431e8499093a00b406d8033010e029e39d85db00ed00b6402809f0dc6005433a8459007a02ec31e8789093a126437e80bf089a005c06d80dd005a029c73580e30a32176c04340e38a1e01fc29e814d02520632016c4d10ab200b428a40dd80ee1cec0a8880d0bc2364429040db89c21abc06d403d802a17f422c8675089a10c404f86e3002e00f427080dd0bb6305c4ef8ab314d62914111824f1be60f0c1478c9f067a22d4029885d1276245c0b685b5025a12f43c685150c3e0c8a06ecce919ce178a01fcda30a2900f601e803f157500f600a84590cea11342188017182e2acc5358a45078609ba00ac01502b2037422a809f007a138426b801714461ee4079401581ba115404f801501c60edc29688050dc610a40db8733017e0c7410c842681c700544c780dd08aa005429680e313b2109a071c017013e00f427085b902b2037422a80150f9e17ec0d8818f01c609c20acc0dd08aa027c01e84e109ae00542968805002e25940ac8427131e26344ec815b0805056660b80f3948a2acc55d8a6b0aba3a141fa40dd813e00f42708015100a005c1e987d50bee10a405c40db87f601de06d803f171a294c5248609145900fe4478a3c807b0054291809f100a1b8c35b86b10dfa037401e803f08160b2400484d500ee1dec03940778066061c28a403f807a20141f2403d81ba027c37186b10d6e005440280f3076e00f417784a6807b005c04f86e3100a005429186b1007e1ddc01985e10d6e14b422a89d90f9e037407983b7059e288c15085151ece014401e800702b217542fc842d03d2))))) (q (q (q (ReplayFast.packedGroup 6 0x20c16880b480db1f5414280270a6202d405c867f0d8a1a5c16e84bd054239ac04280a303ba075c199830504e601b429040b98a0a1b8c82240b581062a6c26181c7089e02d434b40a78636003438487d11e7e098c53583c305863ff40c888ad0a0a1b8c3a8829f0b1a1ac455d861f1e11025e18d80b914b9006e18d8285070a1b5c389807f11ba25ec44f8d2f092e120423b833b043a15bc1b2801b04b2185c446404b843e18cc013816b148a00340258097115a22d45718953122e23746308d050af62a6c4ef80a90372029c5668abb08aa053c3b28c690b9e19fc36284d70a961a8c1d0872b0f06141c50b40a7937e0c6c52e8acd15760d6428289208097009c319816b014e03a4025891081d3116c0548acd08aa1f5401a85c701cf034c071c50b0b25012e1f0845b004e05ac522828906361b5c1c98a8f137e038c07387cb0096179c1318a6b058622cc57188dd20420af46e6884115da2892025c3930dae0a2418d80e914d60b0c4598ae3104e237416e804b092e0a84108840302ea30f40f240e992462754214804301a606b4091852081cf0e4c36b845b05121f5401a85c701a6275453582c31166209c16e82a10806044c0a5814f15e1038e0b589bf151e0e4c36b8a4505120c6c384820d00fe179c46e897b204210fc24b876d06ca08742de8a03144a2bbc16140a782d6291418d80a7137e02a452e8acd01730d6401640a989f62b32053c16b148a0a2405383ff14b9029e1c986d702d62914144831b151e26fc52e83c1161a12544598ae308ce11a44138aed11ee23741708dbb1dc20dfc4208849106628944ba859d0e7e3a6c0978066810f15d41054043808602a2025ce5705b9010e12280f2804f010c6f18017004e021c455804b08b202e433a844d14c6029c550827d01c60b6c35f8b7b049e17ac36f40a78086009c0438de3014d02e602180870d9e009c6f18255014f03a42564087802e0fa40218de3010e164c092844d08b2298c33a8027002e291414783c3014e1b3c08783fb05420dcc12983771426092467a40a79bc6044c2c3859304aa029c1b680bf01ce005c5668a451bc6164c5318ab30502047405c88f4810f05040218125026e1b3c226845914c619d400b8086824b009c025804280d719b42da404b9bc60c0c2c940278086378c02580e3089a009c167845914c6102c3678405002e01aa025c043004e102c3678405002e0b3c6f180e300960494531806b82ce26fc55d8a4514ba2acc072806a824b378c20981b681d30c94293404b8086378c07180270096102c3678405002e121420a80e9024a059e1868014824b093c4df8abb148a29745598139051e11144d383e3011503a66f182ff01d20ae205cc8af148a17ac2ba404b8086009c6f180e31bc619d420586cf080a005c45586911542012c3ea81130b260dd42a38b570419012e6f186750bfa0ca406f858d0172159c02540df937e2aec5228a5d031a2aca013c0170086378c103840701c61b3c193802708b211345318087061a28e2043ca13151e26fc5668a45156602b41c48713115a22d442189170601009e36783270086378c089858701c6164c0b38017065606f41278a63004e202c2f588aa804f010c6f186cf02ce164c07181130b0e0c9c1958017037a021c3ea87010a1a155c2a7870914c610f40df824f024a0a6430f8547004e2a8405f84ab01be010429080ff025a0bbc284817685df284c55d8a4515662f5c124800d05de2fa2043c0431bc6038c00b8087048222bc186804a810f010c6f181130cca198c19380e3002e1e8c354882f09ce021c3dd8281948a2acc1408a9a8657005c2ec8413030212ac38085690a1a009c2ab89d702aa079c2138c7c864f010c6f1859302ce044c00b8675064e0ca455087d50a8e159c106847107da3502103c20708210ca66f185870cce0d52103c141026d012e30a804a837b10a421381bd0022275a09bc04304aa0c9c00b8de314262b3452e8a4517ae0e243898aa3026e044c378820709c62acc47e82ca864f010c6f1867509560ebc192c58702250c8e00b85d9030219e42a4850c861b1b4c45540b98da602e445543038952129c121887685ff378c08942b98826112c25540b98d8202e213cc14b1f410986389828500fe1094464889f083a024c18682fe848315d42c941cf957626fc54d86f109c6130435b813d0745064654d8083098618c20a8d02f142503361bc8a5d080e0542021c043002e22ac0c881cf019a087c00086cf0d0a005c13041918086073c10f82cf001e29740c880171156291400086cf1fee1e3c4598aed096e04dc54d41918086005c45581cf043e00043678191048232e446a42418086005c45581cf043e06440669015145906461af80e306be000436782790606291452e825f115a26fc547811d06362aec2cd8b351536177403e81370572131c266831d14d606441208112863b00341e0867f130a2be452687af058e1f1c09e82af1505090600086cf04f229741818a450636047455d8b35153604dc273807d0bba0ae425e82408573097c2cd88b5122e04742d8424186ea161c1af82f713ce160405f82b901a504de2ee835f063a163409b8575048222bc33b431d86be161c09b859286070d7c22d85d90faa1c7c238816701a509e6167800e81e709e4079832a859322ac36982c885df2494275891c83c7) (ReplayFast.packedGroup 6 0x2a4078889d15362aec30580358096044a004c9f31595001e0038009059213ec581802c801305ac003ca7d0756277c0008a450036009c0038a7d059e0e743c788ad15f200d443a812d0d8e22cc57689bf151e13ec147821f001213a401682b1055e010c55d8539007214fc2e7804b89f6158c2a58f3f086602fa021c78f115a2be443a8ae311ba0f0418d859b030a04f4097881510220dec2de848e807313ec2c9403589f6117c53584530b26142c4f487d5085206c479f400995362244016400780360b3c1ce8a7d000222ac1c68713148a0a3c18d88550f1e117c4598a6b1142114c19a8305084d000600d802700b200040b580071156115427d819b059e26fc1ce8a4500121144531821f06361ec4114860704be047445688b515c62be441488dd058e13cc0e88b910562065c062839a80130eac4ef82cf073a0f0418d822911560eb422a87d50bfa087c12f811d1f3a22d455d8829122e07440dc8c61010a2a6c1a7807d0dd20a5414b8991110a28342f14007915613ec22a845b0faa171c01a816b01cd0006000805900360b3c0b5839c80030164013800700021144531901508be08a4522828b043d000602c816b00b2002410f800113bd002602c8027000e291418d80090d7e080c10f83c1063608a41f08607023a0a2c12f8e9908be11a445688b511660e5c57c8829122e2bb402284f3050e21045288b65099a17bc2d94009948a0f0402c8027000e006c54789bf021a246410f8a451a0a318474c81b915762a6c1bb890309c21fd414b80390ac208341a7400780b20024190801b0d7e116c02c8027043e05ac522831b0406001c54789bf13d201c40218a6b08be012c05a82af157601540968087014a034c2b185cf0baa176c2724087948a0c6c0438101014e327414a8ae3069e237454e408782aa07a41088239032a124c4d588d906962314182841a8087248c053804280e327a44df8a8f0d7e0c6c101845b0e1211c4069807114d6117c02582af010e2a6c05a8abb169e158c667805588be293402a811f0216240205ac04b055e117c35f831b04060f043d8859b01aa04bc30280b501c620443d785bd01d902d62cd831b07ce042c18e88ac810f15cc043872d16cd01c649180b4800f009c0b58a450d7e0c6c101845b0de61c7c54789bf00e229ac22f804b05420abc0438a9b00fa02e43ea80e914d6117c4df8a8f0de614b405380070a5603ac0718abb169e0524679818b0a06082412283b081c70f042cd80d5025e20744124007800e02840aa81e90472070205cc02702d6116c38f8a45151e26fc0388a6b08be012c15782a10d7e0c6c10185fd01aa2aec3e580e3017203a614a89e481c7028414b834d069e1c144d5854b0b1903561e0831b07d6050c2af88151022208c2de813f00a902e629585fd137e2a3c52283c1063603ac1f5855f102a20441e888230b7a238402a89411c69021e35f831b040619fc261854309360a4c40e8811104a16f418b407188b6248c03886190a5501c605082971399010e22d8042801301640b5800880db158c3c6400980b22914190821f08b60164013801b151e26fc0438a6b0012012c15080e313d21f5403686e7136a1acc35b8abb0a8e140c26b8071013a029405f80d3035617ea038ca6b08be0c6c006890d06ee26ac248823911b2055414f8621017101b64df8a8f0eb62a6c06e8071098601b428e870b1c5603544a885a7116e3272071c027151e26fc02582a10de615d429786b900e1012e22f831b001a1104163823111762be457088d908420f9c0254071937e2a3c1e0831b0eb62a6c06e84c30a8601b42ff860511fe0014375849b023e29fa036c31b0986150c22f83c100da157c04188e3116e012c210400980b2006c0438a6b08be26fc547821f08b6009c3ad870908e21c7c10689e90bce00242cd80710172038c54d80dd01a902e61e0859b025e26fc547831b001a04040538c9d149a08ac12e88ad027a181405c40e38dce01f438f89e9041a116c07489ab01c60f2c4b081af0b2607942a3860c81d308e40d581e481c71b9c03e89ab079625840d781e503d217ec12283450a061c9405f40d5878204bc22f831b001a130c03685430c0a29fc349849b128e09fc05cc7af150501c609180a100e20a5c0aa8041042208e4269844113561b9c79340098bce29ac3ad80271576158c2fd81af0356002448180dd01710026091800881732aec22f89bf151e240c4b08a9b04ba130c2b9806d0c0a262c261811f021620444748a7f09be35ca004c0a100e20a5c50f8009008230fc1b886b909a5021e22d8923010e27a405ac043014f048c090896080b3006c53e81e31156372c22a8a3100b2066a051ca9311d6249c3654097898e21b2043c71f010d020e261891912a2113c49380050dd6047c2c4406d8ae6130c18d886d0abe236c45d88f312760f4443a84f90cae23ac18f404b85be0c6c00283828037012c00d816b1401012e509801b9bea03bc319804b003605ac0138a45043e04743ba401b8c6605ac01386330096291400d80a913be26fc547831b001a0a641428385043e2b3404b80a701c627a43ea845314d60f0c16188ad116a22cc57188b7122e209c4508aed11ba01b406985e7010613a4016867f0d8a27dc13b836701aa096471b82d10be22a0c41885bd0b3e019c247879f018610641994083850a)) (q (ReplayFast.packedGroup 6 0x2acc50989df0752007c54d85e501ca2aec014824113d100a63ea820d0ac600a200fc59314261b9c0078a4513e2277c559839d137e15d44f487d508e2083402a8abb0bc2007c5aa83d5097a01c403d827509ae1abc42984a080ab158c133806c80a30004008801b0072284c0078ab3004e000400883a9148a27c43ad84f706f229742c984ff00a2139454d85e51cba2aec2e58563041a12ac3ea81db06950146274800100220de41d484a713e2277c55989bf151e1d6c013872b09fe010c13a834904320d1c106809d00a2044c2cc856309ce178417b40438d7e19fc5c388b511660f5448b8aed096a36dc6dd8115143623fa00dc4f706f212144558a13143a115425382d313d2061c28582f28023004400d8001005f01341f44011937e2a3c5228011088a010c147801b0002009c0268acd0e260e2436b802f13be088c031810f015a01fc45a88b310e2227c48b882715da0cd4049805704f62eac1b58e37060a1e6402a8bb714c6122430081cc805f0584021801b0002013456686d707121c4c27b89bf151e29140088445051e009c03f897b113e35dc19d8335011a0c1402a8a6306ae0c24183802f1166209c2c98391194e1cac15b876f110e15cc07a4055a0320002017c713051e111467288b315da2eac3cc882707220a9c36b8e370712385445683c100fe227c19d808d012635dc464842504c2066423981130306187c30085f28023000400d804d09ee010c522828f004e2a3c566871307121b5c5598011005e29ac03b83c300aa277c4f8891b00fe18c445a889f098e13344318917012236dc51040558786058402a4011800213dc22c8ab30086006c0268acd0dae2a3c522802700e627c44ef859304820b6c3958d9d13d213343ea850d0aae022c535842702b6275c125801102a9022e36b83890e260a3c21c83c307ea01fc2a088b5116625ec48b8aed0ede36dc71b88fa80e72914000840714ba0f04123816100360134566845909ee010c167828f004e0154535824102260b6c03989e913da0ef413180d90c8a05540808551191a138445a88b31536245c57681c680ab1b5c1c48713051e10e41fa88a900fe18c4459897b113e131c266882715da0cec12c8e37018602540594043808601545228027151e26fc4ef839d156615fc45a8941122e20a443188ad15f21114147848d0782043c111860701e20bf42798ca902860fac2c58db70112012c4f98b6510220ab40d2404394262acc000839d00aa277c22c84f7003601344558713148a0a3c013811700e222cc1ea8aed157631940218a9b0dce26d415082bf011604b43c684ab0a96053202ac01b0002013427b808700aa29ac17d844d094e164c25489ed10ed015602a8a13148a0f0c5598445051e006c0008485004e03c40188a9b157614e403e86e709c2049c02340878816284a015c607022204241a9401b960600ac522801b0002009c043844509ee1b14006867f13be07ac111810f115a22d4459895310522bb471b8d330e121c5c2c9872b0d4a0a9404d8a6b202e06542798ab28137277c0f588b51052043c11189bf151e11140e686391565021e0008a4509ee01643ad848b14d6164c27f827080b3116427b8acd005a164c089850b13d21f5479f87790ae20572015c02b142500be2258593022612a4253820910ed00ae00d8001004e01640438a45088a0a3c006867f15362a3c4ef839d0d8600ac0e482230782110c2b6845d03ee22b402f84ed15f2254c0bc802e810f009c000801b00b213dc522828f08b2127c0438019948a2a6c52e801900e227c455986390255016602c8087915629147bb8951116e0a3c038ca45073a27c45c34059948a0e744ef84f7051e27c45598b8707aa2aec01a802d89ee182a008c011103d006e581802d0d8a291400d8001004e13dc02c8a9b0e263ddc1c48573129625ec0da4059948a2a6c02c8ab300d30a3c30380f10f3a297a02cc459048e26fc54784f7148a0a3c566896515662974262888d11ca12aa02ac001007300e4509402d948a006c00080271536284c1ce83c1007203c4559401b8002006c0168b03148a003402a8f77128e254c5098e4b14ba101c27b85930e56395c7ab4055948a11142748161137e284c02a8a5d159a13f4305840701c2036c13c80be80ab0a3c1e08b0d003a08f445688b31ff62be4413870f01fa30b40fe822e805b006c000805516ae091c0168a5d1c96284a016c40700590156000801b160613a44df8acd142613f4522816108b2259452e861b0039006e00d88ab16ae0152021c4f70086149a02ac01b11560004522808f14ba00e414784451eee0f044a888b701360f7200dc027000200e403e840b011e0edc27e86e9003620841668211047e09d429f81050f0616342b587090c3e01543608d4b129e250432c860704d50156000808f14ba13f429f858d076e1ba43c1840b094e208413a8027148a0f042188f3f0ac60a345594039848e102c016c4f708b212a200dc3b70175001e19c81c50845000601c80070002006c013802d043e29f402a89cf0c0e28c41478d0a80ab29f436982cf0366241a016c8ab00aa13ec0164055807224c2025c831125e01a431780cb0cb1010e2a58112807305ac1d589df000e000400d8027043e29141678039073a0f04078889d15362aec2a288ab071a3a6201cc2cf073a29147fb83c11156) (q (ReplayFast.packedGroup 6 0x33d445688b511660a9c14f8941104e07641d940638002008c53e8459048e007c1c48a45051e16dc27085db1032093452e83c100c601dc034861312c217b40ad8079032604046468cf511660a8447b86bb0e5611da034c01f0002291427085db004629f412385b7049a297403180770782116455989bf151e0a3c034806d0bfa27a43798075031604b41f58fb502b6030403d8947129e2be448b8875136220da03dc001003e1c4c699869b0f2612f426388010a26058c2b5896b090101d62ed817d0ba101b62ed84e1000207940d481b10b86172a034c4e10aa1018e1e08389051e1c4c672863100fe22cc25e897b104e12041df8ca68097000400f88c700e900a64ef8a4509d20b3c000802314fa007403480750dce011c147800d003e023c123807d137e2acc1ce8abb08b2166c1e0862500c600a41ee806d00ed00a60008625051e003400f87130202042c08f8189025a057c5f481e5123a0a7c59485fd1292012c49c899d02f600a203aca45051e0034000801f0e262d04398867f1eb6293c2bc856f128e0df44a98b37190207bc2d085e914c201cc26d862505ca11f41ce407391d223bc43988490f7e189c6d740698002008c53e82cf003a007c35e86bf008e277c00f86bf0d7a0b3c522800d000213a40118a7d011e091c03e8ab3073a2aec22c83c10c4a018c034406d80da0624096815f17d2079448e85fd1d2901b6000802314fa091c5e781230e460ed40ad4069948a0a3c0068713161e0f6c03b8101031204b40af896917d207940f08305124a0a7c2fe8085114624e432b8769066d018e3128a8f004629f412388ad116a0a7c4a0855d17d2376c26b812d0b7606243958865014d011e27089df0b6e00040118a7d169e011c03e812680b31f0c4d44057966e2be42e0863717a9013e02780008097181438b809680770a84200401f803e00e660b8000804f091c20384591f81007e00f8ab2800f0a3c6c0800713022542003c10702320f0c00087c3088a0a3c6c0894712a2231413b88a3000e20546bb8307117e11e4411401f948a009c222828f137e2a3c000802314fa2b3400b804d0c0e19fc01c86c5131222d44598829122e2bb468289f7023638dc55d8717003e277c17e8bb700560cc43ce8f04803f05840fc801f14b900e65668017148a009c000802314fa01340348a9b0c0e0474222828f151e284c1ce83c1170e00c445688b515762be443188290072277c2c582fd07d615b4044834280731ba41db88050002008c20582fb0a7201f40f8804714d61c8c150803b01a100be03c873a804f2acc0258a5d0002008c53e8459004e26fc5478a45159a201402689650d8a277c6ce84c7099a015c2148039005d015e33f8a45000229ac03b8c3507863fec456870f04ee15942ad4055802e2b32025cab3004e29141f08001004629f422c82cf159a2014026802d0556091c05584ab085200e60d4886e804f29141ce8001004629f44558a13076e0a3c4df8a8f002e201422c804d02de19fc4ef8ab313e201c445688b51166245c57684b51b6e009c017c80508b212ac21481d503623cfc3ea4027918a2be452283c1051e00340008a6b00ee1f0c23a8bd5083e068c17181d31c1609a200ec08713bd006e04884b51b6e28645038eed1b7500560b68131140e20544a685790b7e249a008c2ab0cfe0f0436b8289191a33d445688b312a62bb4299875f175500060088001160600ba008c01b0022000400a8027148a007455982891e8a000427b80270c0e244408982230c3e0cf449d865a806b10ec144800d0d8e310416b82a30c621a5421284c70d020092016ca5d081a277a00ec01d001e2acc5098a5d0752181c5228f450cea13dc4ef80df005a09d412081130ac6083406981690fa900b61e0860707d626fc0c68223151e2e1c19e88b510ba24ec48b817102da162c63085b5096a36dc029804b025a2a6c25e88730dce138403686f30a2a1524069401d8cea284c559849f14260e74303801d0eb60ea45228f450cea13dc01682750956164c08984ff04120d1c06b81c2805b1afc33f84f7170e22b445a88b315f2245c576804518c21a5c25889df0c36010a00ec3a90cea13dc45589df08aa0b4c06f801d00321794272827519d20d3c2aa85e2803b00b427b8034803700740008011002a009c522801b00722acc27b839f14ba047427b8675191a22d448b8d0505b6044c07084ab075e152c55d403980360584013803915660146303801e8073000427b8011073e297200fc11d0d8a32342358d87115a22d4459804915f2245c4138aed0236032200dc0110002021c50984f713b5005600d8011000213dc00a80390226090416d801f00ea014200fc4f706f2007a028cdf10c76350201ccef9002900a653f8694802b00040088b03009a22ac186826f09ee0de41028014803b000427b8011073e0f64582804d11e1006e00084f7003629140088001003a0de4089824105b627a43ea820d003f063c2b8814c803b0a24006801100020de401386c5003a2a3c4df8ab313be27c476a80591b3a1d6c2c984cd098e1cac27f842714d60f0c1ed88ad116a22cc4a98863122e2bb47ab80911b6e36ec15482a5144e2a0c1f9819d01ed00760088001004e05840668a8f137e2acc30d8533003a13144aa401b800213dc522801106f2009c00d875b007201444df839d001e) (ReplayFast.packedGroup 6 0x251c4a58953166e25ec64085a103de3c7c2f48bcd09b615bc2bc8072803f29f40038379048e26ca00ec0070012021c35e86bf14260ea433d80f91535002604388ab0f9219d47e44007807229140038a9b003e2acc00e897112a222dc4af80091daa1b3c4c480071536007c000895f004629f412a880708b200a43358a5c8053001c54d801f0002257c2ec802314fa11644b88951116e201c3ad82cf0de20e241428713191a0404165815505420ff424386b6803b0074000802314fa201c1ce8a131566001c54d801f148a0a3c25b83c1128e254446288b700e2095417d8a6b00ee1f0c23a83dd083e040408e819508b217640f2401d9566001c54d801f0ae600041ce800909861d6c06e8a8f004629f43898a4500c60a3c25b83c1003a277c7f9894f129603c4123872b0e6a1cbc47c8917128225ec27c8501089e0fe426b80530052177c2db84df152623a43138ddb10e500a65098193053a029a004c009000e2a6c559801f0e2631ac4a888950712000433f894712a6016c3ad80dd129625ec398876f09de2a12004c01f00022acc3898007153631ac4a389531eb20e741578a13004629f44a5897b1d8e201c4a888b7166e23143d4867f0e6226fc5478a45051e0f0403882fb14d601dc3e185eb08ea156c20f82e3023a047c3f4859d03f6204a003c029148a111400f800907120a14000802314fa1c4c559811d008a227c19a8305000e011c2748029151e26fc08e804f003e1c4c14284450712011444f833b011a0cd46bb88c900020f0c3c88307061222fc4598479104e1724768404f803e1c4c14284450712011444f833b011a0cd46bb809311921b5c0008ce5078233d42128631115a22cc15382a315f2209c5768ca71c6e013c189889911362d744198815016e147c51980670276067c1098201108d001e00f8389050a1c4c522844515660474022889f066a0c144df8a8f0002008c53e8007008f4064535404595c60f3a020c67f00021cc41e487c30f5a23144a98b3700b2107c64087e90b3a065c26d88e70c5900ce27080570063088c303811110b6243c49c81710b6a3dac2be400995660e74014801f148a0a3c22283c1023a0f7445688b315f22bb47bb8033001200040118a7d100e284c3738029088a0e74274803113be010455d85d7008a29ac22683030ea100c60118a7d100e095417d81731ab229aa004ca13003e29140148445073a0f041478ab3023a0f744598aed1eee1b9c0188abb0012011a019ca13003e29140148445073a0f041478ab3023a0f744598aed1eee1b9c4568af909d200040118a7d0eb60074004880700822aec2eb84e1008a29ac226806915ae27443ea8665006501163868bd480830f04000859b086e2a945928465025e18ac23d80c6801329145598009008900a60148041003e1b5c1c48285059e1d6c000802314fa201c0c083c70bb211642098713148a01b403a89df13e201e403d8a6b00ee0f0c61a807f0a8233d4459889f010a209c576833502aa079c02e827b060e03ec0e081ed0b9101ee22c801f0eb6201c0c083c708260004214842705723ea40d48369064627642d689c50b2d01e616783e105b101d600f875b0002008c53e8807058223d42c0850d0e061c0421380ab05421aec46989fe80db007c36b8389050a26fc5478001004629f438987311b02392c4a38951129629744a988b7112a25ec160846d1eb21dbc4ef82a90ad6040c02e8e110cfa19e440885d70b2e07b442040418002008c53e8029100e060422c8413003e1d6c509839d148a0a3c02089df13e201c445688b511662be44318aed1eee1b9c0348abb1f9e04e4237823680d31d4413689b500970dcc2d6404194fa2d64254403f8162299a014c4e9005200fc0204045822e0a3c000801f0e260f845c38611115a22d445984b115f22cdc431891715da23dc022804a8083007c0008161148a0a3c0118a7d0e262a3c4df8ab313e2116402080630712367426684c7003601a448d83db020601dc3cd83c508522eac0ca89471296370c4bd8db3150501a61478713116a22cc48b882715da23dc6db84bf04f611dc512836314dd006e6ce84cd001a0f046468cf5115a22d445982a705462be4431891715da006c10d8a1480c72acc0b08a4513e226fc547801f00020a3c389839d00e222b445a88b315f22cdc431891715da23dc025cdb70d2a25341418a250f26299a020c9bf151e0a3c000801f0e62231c021839c807f00a4004c01f0d7e1b5c35e800102c2291414784e900461c4c54789bf156627c41ce807114260bd445688b511662b8c55d8af9166e218c48b894115da23dc27084b50d16015c34c84bd099a0104004804b0ee215ac329803e8083003402080630ec215e43ef87e50f7e11ec23e847e80c736dc3b8865f0e6a1cbc11688ec80971cac3ee85350d710026313837d071e1d8c0b1800915020c2c37f4041871e1da43b1865f04360b92014c9df003e00040118a7d005213a4370804b14260a64522828f001a1c4c1238a8f137e2acc0318abb0c4a01a452e840700da00bc0c4812d028e2fa448e89490d3612f43b3873b01320102036c7e7014d01a62cd80010c4a007c1c4828f078204bc034810b00da329c70a881111d220c426e80670aba247c0ec406d8b360004312888b111a224c14f8235129225041d98221019d01a61e0828f191a)))) (q (q (ReplayFast.packedGroup 6 0x5040038a4507862a3c0008475006a00ac02a40158282001c005800100ca29f412a8087002a284a00cc15503ca02840d689f512c1002e00586cf004a001c0a0800100ca29f45228117001a104c547839d00320b3c1448ed5002e201c0c08a6b02a20924384820d0786008c1ed8abb115a22d4459859b053e245c576812f0f5e37a46c082ba804b001c0a0800100ca29f41f0800b08260de440386908047175c495400b800201940a08a7d000e002c00cc449100e1ca42138aa10956275419f88af05cd002e0a08a6b004600043e1806514fa001c3678111148a0034144835708763b541e188ad116a22cc4628dbd10c620a448b8aed001619d400b8807049218c434a827b098e13343cc8681003200940148cf1006100a61e1843b0222180c28f8d93113606641ae85c4804b131c00087c300ca050453e800715420d4401284790aa5002e00381410002019453e8a451daa10ec08882cf0e1219d400b880705ce274412485fd0c1e046c6788029001600c60008065028229f40038a9b157629742eb815706a9002e0008065028229f4003821104862a8412b81d1075e00dc042831506320d3c005829a805300341e180010f8636f44628af90876001c0998c2f0b56310443e82a30ded008e00087c302821b3c0888a45001a10ec1e18df3115a22d44598af9118a36f448b8aed002e22ac01485fd19e20e74099887d185e0d6c132802b00460ad414984cd058900ae388870b00330f0c21d80010f86001c23a813310fa0d6c00c4029802e22ac003800100ca050453e8675087637cc4598aed001a0f0c3e188ad1b7a231457c82e7073a1c2423a813310fa2a94617802306b6099415982b511020a4c2668b5d0d321a041884023800211d46358040803f101c4038858803b012c35b401984ca009200ac80712c5003e30e85ca8013001c00087bf0f862412002ca130002019453e80070752002454789bf15660e744ef800f009a22ac00284c30daa23345228117078200542ff860500320074535803904ea1bac01184470e5e007a011c6d5000e1bac7f984470e16007e4688824803b15cc3d68db909921704765865100be05c46ad85008033045c4d1899b116e2b9c4a48a731e75005600082f5022e15cc36a84c30f5a001c62c8e3d121e246448a891300be2be459b813510fe23dc49e839909f21d7422b4005948a2a6c373800100ca29f402688ab156600244ef839d137e2a3c08b83c105ea2aec27080150c0e00cc01883eb003209fc00e84b5000a1cbc015401d84462464489882d127a217c0b88deb02620512002c0010f5a2cdc2f4827f0782181c1f58117000e2edc25a8109192228fc3cc802b000a1f84428889908f60c3a00cc6070446045c19e885d1276217c31b865a802b0e7400489df156600040328a7d009a22ac4df8a8f05ea2aec0bf86e7000e19d400a8a6b00320a5c4b081ad0851006633a83a9005100561ce800913be2acc4df8001151e0bd455d84e10f8611d43a9400f956600244ef800f073a26fc547800100ca001c00c88ab0d7e1cc400a84c30ae623345b3870b148a045c1e0801d104a234400f84470376150c45b8082803f000423a8022803b0004398857316ce1c2c38884c30d7e19fc3d685b51c7a243c48c805f12a62cdc09a8ad90bd2289a00ac001003222ac398800700ca29f400489df073a2acc4df8a8f0752007452286070222088c35f83c100860fac13f8014803b000439889df000e19d41ce89bf151e291408b83c1008609d4149827f0432007400f8a6a802b181c00a8bb70b6a36dc51f866d12ba254c41688c312ee096a00ac6bf0cfe243c48c89151226254c41688f7127a2b6400a401d80021cc435f867f0f5a1f0c264801d1336267c3028879114a0fca01cc6750053086400fc5cd04c6034a00ec0010e621afc33f87ad0f8613244cd899f15ce21e4452806a8033001c000806514fa19d400489df001e2acc1d4845505a6201431c80df003a13942f2801919d209d41a785550bc6061a00ec00100ca29f4402800705a6115433a83a905d210cc5088583003e00744ed401f800e00042f180370a5a0dc42d7401d900a0b4c22a8675075227a417581870e8a1c1414b80bf069614ac0a981a703be03fa004ca1315660024261801d09d22914000806514fa021c547804d115603742b9801f0c0e318448a891310fe23dc49e84f91bd627e479486610cae137c0fa80a2803f00040328a7d000e007a00ec01d1565008e33f84c3001a1b0c00087310ae63abc259804916ce1c2c38887c30c9e1324157899b15ce2524719844f12f1007600484c30d8619fc000806514fa001c1d484e9148a021c00e88ab0d4e007c08e860718c238f448a805315da2c7a00fc6750752007a00ec0070002019453e880513b500265098a9b000e2acc004800100ca29f41d480870dce027c33a84a480132a6c000806514fa001c1d48009148a021c00e8b4f151e26fc1ce83410cea007e12384a4803b00040328a7d010e007c3038007148a04741d480090eb62a3c4df839d06822aec00e8275052609fc17c82a11eb225544ad895715ce25044ce8c91021237ac39c853a803b00040328a7d003e001c0048731003a291400680230e120e7433a802914d600e405e82510e7a02fa01cc3a913ba10d409440298f22265c26440238cfe00043988f5b141e) (ReplayFast.packedGroup 5 0x85c10a81ca802b00043e086d700162a0420b8d57044e1dcc3ec865c801f2914005800500122a3c08e8a5d191a22b445a89170002019453e805100262b3436b860711662bb41438bd71b7626fc00a8a9b1a0a2aec27089df0372250411a8b37001e289401f800b000236ac6ab8227112e1972007c00b0002179c007401193be00040328a7d0016093426e855c8013277c000806514fa091c0058005000e2f5c5228675137e002452e8629004e29ac56683c30dae004400b8ae112920bb41ed810b0441005e203888d094a001c1bb83af00763b42008c00b000a277c000806514fa002452e8027159a1b5c003862914d61f0c522800d137e2a3c00884c30ae61314479893b1336140443086611b5a01841194011801600144ef800100ca29f40048a5d004e2b3436b8007148a18a453583c30f86101c0068bd70cea2a6c0088ae112920f6c08085a910f219fc0178165013a1cea008c9df000e00040328a7d0c5229ac522800d0016266c6dc8027159a36b449d8407137e1be431287568013277c000806514fa091c003867500122b343e48fbe8013001c52283c113be00040328a7d048e002c0028bd70cea26fc54786d7002a00242fe801714d62cb40088ae11292323408582ed04410046000899b0022170200bc923014e0062004c00b000a2a3c4df8a45001200560058001098a0b544aa8a6c801329141e083eb0016001436b8bd7137e0004032800907ae22b445a88b315f22cdc11a8941104e0324008865b03e61be2004ca4507820fac00580050dae00345eb89bf151e0004032801515ce252419e89b10b1216a426380170f82002200bc00100ca002c003880110f21a0c53f88150c46233c42684470b8206844d089410df1005652283c107d6002c00286d7001a26fc547800100ca22ec446893b133603240bd80111bb6196c067800903e6200411940119536277c00580010c3e189455d853909c2172a005c14115660504003800b0002019453e8255003a004422488070bb20604107820c802300540a0800700162914000806514fa00743e28a5d023a32344598aed17ae112400b8acd049200446dd801f13aa22ba00fc00100ca050453e8807002e22cc57688ad15f2001c5eb82cf0f8a29742248a4504aa0b9c384820d0d3609ec2f38021039e17740408676803b0504003800b0002019453e8255003e001c0008065028229f4011837914d60054167800b04aa005c40385d90302083438f80211576166c112801d0bba19dc31a8354803b0004378829109c60072011c141000e002c5358015148a00040328a7d04aa0d5c45688b315f223145768023003f007c52e4023802a)) (q (ReplayFast.packedGroup 4 0x4b430f84d90f190026005800302c2001c000806514fa19d45478005001229145eb89f11daa2a6c0078a6b07860f6c45a88b3122e2bb400684b51b6e2b34169815913d236043798718801b000c0058005000e00040328a7d02c229144f88bd71daa2a6c0078a6b07860f6c45a8863012200344568b371b62245c36b8d9d0022131c2d285fd0bfe381411d824b017e0d443d78a188023002c00286d700060584000806514fa001c006828913e23b546ce833d1536131c42e899b0122003c53583c31b6236b41ed88b51166245c5768db71b762862007c6750e52248c2148263035a06a40ad89d512c20ebc04e824b00de034a004c00302c2001c000806514fa002c0028009159a0b4c01e802d14890026522800b000a1b5c0018a5d00021eb40b089bf151e019414489f11daa00b474383c1003636746468a9b15760e041ca84c7099a22b445a88b315f2218c5768057146e36ec237847e8007001c5228009023a002c303800517ae277c547800100ca29f400784070c520e7c53580030f222b3445688b511661b5c14f8e3b122e2bb45128c5911d20bc4008400f800e2914004811d0016181c0028bd7137e2a3c000806514fa29740288c8d002622b445a88b3159a08d4414891712822bb447b86d7023636ec143800f0f82203c41c80150162) (q (ReplayFast.packedGroup 2 0xc00481110016088c3038161151e0014000806514fa001c241800d159a0b4c01e867f0f521b145228bd71daa367419e84c712aa217449d80af012215f479a865b03fe2a1c39b83b8801b291400580030012233454d800504460444303800109062aec0b089bf151e0a2419e895510ba24ec057857d0cb6) (ReplayFast.packedGroup 0 0x1f88001182e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2287719 : (runProg 6 (evenMask 217) (s2287719,get4 s2287719 0) p2287719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h44 h50 h64 h95 h122 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u106 := (R u126 (R u122 (R u121 Z2978 121) 122) 126)
  have u90 := (R u126 (R u122 (R u121 Z2979 121) 122) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2287719 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3300,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z725 7),Z3984,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1392 u95 95) u123 123),Z2333⟩,⟨⟨Z189,Z3500,Z189,Z189⟩,⟨Z875,Z4080,Z875,Z875⟩,Z1577,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z440,Z3666,Z440,Z440⟩,Z1021,(R Z1844 u44 44),(R u101 Z2729 101)⟩,⟨⟨Z582,Z3831,Z582,Z582⟩,Z1189,Z2048,Z2906⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3331,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z770,Z4007,Z770,Z770⟩,Z1471,Z2383⟩,⟨⟨Z290,Z3531,Z290,Z290⟩,⟨Z917,Z4118,Z917,Z917⟩,Z1649,Z2613⟩,⟨⟨Z467,Z3721,Z467,Z467⟩,Z1060,(R u101 Z1890 101),(R u126 Z2793 126)⟩,⟨⟨Z615,Z3885,Z615,Z615⟩,Z1212,(R u57 Z2076 57),(R u57 Z3000 57)⟩⟩,⟨⟨⟨Z87,Z3384,Z87,Z87⟩,⟨Z791,(R Z4029 u90 90),Z791,Z791⟩,Z1512,Z2424⟩,⟨⟨Z334,Z3578,Z334,Z334⟩,⟨Z952,Z4149,Z952,Z952⟩,(R u50 Z1724 50),(R u50 Z2649 50)⟩,⟨⟨Z514,Z3762,Z514,Z514⟩,Z1107,(R u37 Z1915 37),Z2833⟩,⟨⟨(R Z651 u69 69),(R Z3934 u124 124),(R Z651 u69 69),(R Z651 u69 69)⟩,(R u57 Z1239 57),(R Z2194 u44 44),(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z160,Z3436,Z160,Z160⟩,⟨(R u1 Z817 1),Z4050,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1555,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u71 Z367 71),Z3618,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z996 u28 28),Z1799,Z2666⟩,⟨⟨Z546,Z3805,Z546,Z546⟩,(R u7 Z1146 7),(R u37 (R u7 Z1974 7) 37),Z2865⟩,⟨⟨Z699,Z3959,Z699,Z699⟩,Z1341,(R (R Z2272 u106 106) u124 124),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3310,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z740 71),(R Z3990 u106 106),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1428,Z2344⟩,⟨⟨Z261,Z3506,Z261,Z261⟩,⟨(R u50 Z879 50),Z4089,(R u50 Z879 50),(R u50 Z879 50)⟩,Z1609,(R u57 Z2506 57)⟩,⟨⟨Z447,Z3689,Z447,Z447⟩,Z1028,Z1852,Z2753⟩,⟨⟨Z593,Z3837,Z593,Z593⟩,Z1195,Z2052,Z2911⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3337,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z774,(R Z4014 u124 124),Z774,Z774⟩,(R (R (R Z1496 u89 89) u95 95) u125 125),Z2394⟩,⟨⟨(R Z295 u69 69),Z3547,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z924,(R Z4127 u124 124),Z924,Z924⟩,(R Z1655 u95 95),Z2618⟩,⟨⟨(R (R Z491 u90 90) u106 106),Z3735,(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,(R Z1072 u69 69),(R u101 Z1898 101),(R Z2802 u114 114)⟩,⟨⟨Z628,Z3902,Z628,Z628⟩,Z1219,Z2126,(R u57 Z3010 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3390,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z797,Z4034,Z797,Z797⟩,Z1528,Z2433⟩,⟨⟨(R u7 Z340 7),Z3593,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z964,(R Z4159 u124 124),Z964,Z964⟩,Z1730,Z2653⟩,⟨⟨Z523,Z3776,Z523,Z523⟩,Z1124,(R u101 Z1934 101),Z2839⟩,⟨⟨Z673,(R Z3942 u90 90),Z673,Z673⟩,(R u57 Z1248 57),Z2214,(R u126 (R u122 Z3195 122) 126)⟩⟩,⟨⟨⟨Z164,Z3445,Z164,Z164⟩,⟨(R u1 Z830 1),Z4060,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1559,Z2466⟩,⟨⟨Z386,Z3644,Z386,Z386⟩,Z1000,Z1818,Z2692⟩,⟨⟨(R Z567 u28 28),Z3813,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u71 Z1158 71),(R u101 (R u71 Z2000 71) 101),Z2878⟩,⟨⟨Z703,Z3964,Z703,Z703⟩,Z1361,(R u37 Z2278 37),Z3237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3319,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z758,Z3995,Z758,Z758⟩,(R (R Z1444 u90 90) u124 124),Z2359⟩,⟨⟨Z266,Z3512,Z266,Z266⟩,⟨(R u50 Z883 50),(R Z4098 u124 124),(R u50 Z883 50),(R u50 Z883 50)⟩,(R (R Z1628 u28 28) u64 64),(R u50 Z2560 50)⟩,⟨⟨Z453,Z3708,Z453,Z453⟩,(R Z1046 u5 5),Z1865,(R u50 Z2765 50)⟩,⟨⟨Z597,Z3866,Z597,Z597⟩,Z1199,Z2056,(R u57 Z2922 57)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3352,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z778,(R Z4019 u90 90),Z778,Z778⟩,Z1500,Z2409⟩,⟨⟨(R u7 Z304 7),Z3566,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z935,(R Z4136 u106 106),Z935,Z935⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z496,Z3753,Z496,Z496⟩,Z1086,Z1905,Z2811⟩,⟨⟨Z635,Z3910,Z635,Z635⟩,Z1223,(R (R Z2141 u44 44) u58 58),(R u57 Z3014 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3408,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z801,Z4040,Z801,Z801⟩,(R u126 Z1535 126),Z2439⟩,⟨⟨(R u7 Z344 7),Z3604,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z973,(R Z4166 u124 124),Z973,Z973⟩,Z1751,Z2657⟩,⟨⟨Z531,Z3783,Z531,Z531⟩,Z1129,(R u101 Z1938 101),Z2850⟩,⟨⟨Z678,Z3946,Z678,Z678⟩,(R u57 Z1254 57),(R (R Z2220 u105 105) u123 123),(R u126 (R u122 Z3202 122) 126)⟩⟩,⟨⟨⟨Z181,Z3454,Z181,Z181⟩,⟨(R u65 Z849 65),Z4067,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1564,Z2479⟩,⟨⟨(R u1 Z395 1),Z3652,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1005,Z1830,(R (R Z2699 u114 114) u124 124)⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z3823,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u71 Z1171 71),Z2026,(R Z2883 u64 64)⟩,⟨⟨(R u7 Z710 7),Z3975,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1365 u28 28),(R u37 Z2296 37),(R (R (R Z3260 u95 95) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z35,Z3324,Z35,Z35⟩,⟨Z764,Z4000,Z764,Z764⟩,Z1462,(R u126 Z2371 126)⟩,⟨⟨Z284,Z3521,Z284,Z284⟩,⟨(R (R Z912 u90 90) u114 114),Z4110,(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,Z1643,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨Z457,Z3715,Z457,Z457⟩,Z1053,Z1869,(R Z2777 u62 62)⟩,⟨⟨Z605,Z3881,Z605,Z605⟩,Z1203,Z2061,(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3372,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z785,(R Z4024 u90 90),Z785,Z785⟩,Z1505,Z2415⟩,⟨⟨(R u71 Z320 71),Z3572,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z945,Z4143,Z945,Z945⟩,(R u101 (R u65 Z1692 65) 101),(R Z2645 u123 123)⟩,⟨⟨Z503,Z3758,Z503,Z503⟩,Z1101,(R u37 Z1910 37),Z2824⟩,⟨⟨Z644,Z3924,Z644,Z644⟩,Z1227,Z2188,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨Z156,Z3430,Z156,Z156⟩,⟨Z805,Z4045,Z805,Z805⟩,(R u126 Z1542 126),(R Z2457 u44 44)⟩,⟨⟨(R u71 Z363 71),Z3614,(R u71 Z363 71),(R u71 Z363 71)⟩,Z986,Z1773,(R u50 Z2661 50)⟩,⟨⟨Z540,Z3789,Z540,Z540⟩,(R u7 Z1139 7),Z1957,Z2858⟩,⟨⟨Z692,Z3952,Z692,Z692⟩,(R (R Z1311 u28 28) u58 58),Z2256,Z3225⟩⟩,⟨⟨⟨Z185,Z3467,Z185,Z185⟩,⟨Z866,Z4074,Z866,Z866⟩,Z1569,Z2485⟩,⟨⟨(R u65 Z415 65),Z3658,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1017,(R Z1839 u44 44),(R u37 Z2712 37)⟩,⟨⟨Z578,Z3827,Z578,Z578⟩,Z1183,Z2031,Z2889⟩,⟨⟨(R u7 Z719 7),Z3980,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z1388 u89 89) u95 95),(R u101 Z2317 101),(R u126 Z3293 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u126 Z3304 126),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z728,Z3986,Z728,Z728⟩,(R (R (R Z1393 u89 89) u95 95) u123 123),Z2336⟩,⟨⟨Z192,Z3501,Z192,Z192⟩,⟨Z876,(R Z4085 u106 106),Z876,Z876⟩,Z1579,(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z443,Z3668,Z443,Z443⟩,Z1022,Z1847,(R u101 Z2736 101)⟩,⟨⟨Z588,Z3832,Z588,Z588⟩,Z1191,Z2049,Z2907⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3332,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z771,Z4009,Z771,Z771⟩,Z1472,Z2385⟩,⟨⟨Z291,Z3534,Z291,Z291⟩,⟨Z919,Z4123,Z919,Z919⟩,Z1651,Z2615⟩,⟨⟨Z477,Z3722,Z477,Z477⟩,Z1064,(R u101 Z1891 101),(R u126 Z2794 126)⟩,⟨⟨(R Z621 u5 5),Z3886,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1213,(R u57 Z2080 57),(R u57 Z3001 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3385,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z794,(R Z4030 u90 90),Z794,Z794⟩,Z1514,Z2427⟩,⟨⟨(R u7 Z335 7),Z3579,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z954,(R Z4150 u124 124),Z954,Z954⟩,(R u50 Z1726 50),(R u50 Z2650 50)⟩,⟨⟨Z515,Z3763,Z515,Z515⟩,Z1109,Z1931,Z2834⟩,⟨⟨Z652,Z3938,Z652,Z652⟩,(R u57 Z1242 57),(R Z2195 u44 44),(R u57 Z3118 57)⟩⟩,⟨⟨⟨Z161,Z3437,Z161,Z161⟩,⟨(R u1 Z821 1),Z4053,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1556,Z2462⟩,⟨⟨(R u71 Z368 71),Z3619,(R u71 Z368 71),(R u71 Z368 71)⟩,Z997,Z1813,Z2679⟩,⟨⟨Z547,Z3808,Z547,Z547⟩,(R u7 Z1148 7),(R u101 (R u71 Z1988 71) 101),Z2866⟩,⟨⟨Z700,Z3961,Z700,Z700⟩,Z1358,(R (R Z2273 u106 106) u124 124),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3315 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z742 71),Z3991,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1437,Z2347⟩,⟨⟨Z263,Z3508,Z263,Z263⟩,⟨(R u50 Z880 50),Z4094,(R u50 Z880 50),(R u50 Z880 50)⟩,Z1614,(R u50 Z2544 50)⟩,⟨⟨Z450,Z3694,Z450,Z450⟩,Z1030,Z1854,(R u50 Z2754 50)⟩,⟨⟨Z594,Z3841,Z594,Z594⟩,Z1196,Z2053,(R u57 Z2919 57)⟩⟩,⟨⟨⟨Z61,Z3338,Z61,Z61⟩,⟨Z775,Z4016,Z775,Z775⟩,(R (R Z1497 u95 95) u125 125),Z2401⟩,⟨⟨(R Z296 u69 69),Z3550,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z926,Z4131,Z926,Z926⟩,(R Z1656 u95 95),Z2619⟩,⟨⟨(R (R Z492 u90 90) u106 106),Z3743,(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,(R Z1074 u69 69),(R u101 Z1899 101),Z2806⟩,⟨⟨Z629,(R Z3904 u90 90),Z629,Z629⟩,Z1220,Z2135,(R u57 Z3011 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3392,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z798,Z4035,Z798,Z798⟩,Z1529,Z2434⟩,⟨⟨(R u7 Z341 7),Z3594,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z966,Z4161,Z966,Z966⟩,(R u50 Z1731 50),Z2654⟩,⟨⟨Z525,Z3778,Z525,Z525⟩,Z1126,(R u101 Z1935 101),Z2841⟩,⟨⟨Z674,Z3943,Z674,Z674⟩,(R u57 Z1250 57),(R (R Z2217 u105 105) u123 123),(R u126 (R u122 Z3196 122) 126)⟩⟩,⟨⟨⟨Z178,Z3446,Z178,Z178⟩,⟨Z833,(R Z4062 u124 124),Z833,Z833⟩,Z1560,Z2468⟩,⟨⟨Z387,Z3645,Z387,Z387⟩,Z1001,Z1819,(R (R Z2694 u114 114) u124 124)⟩,⟨⟨(R Z568 u44 44),Z3816,(R Z568 u44 44),(R Z568 u44 44)⟩,(R u71 Z1161 71),Z2011,(R Z2880 u64 64)⟩,⟨⟨Z704,Z3965,Z704,Z704⟩,(R Z1362 u28 28),(R u37 Z2285 37),Z3245⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3321,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z759,(R Z3996 u124 124),Z759,Z759⟩,(R (R Z1446 u90 90) u124 124),(R u126 Z2365 126)⟩,⟨⟨Z267,Z3514,Z267,Z267⟩,⟨(R u50 Z884 50),Z4102,(R u50 Z884 50),(R u50 Z884 50)⟩,(R (R Z1629 u28 28) u64 64),(R (R u50 Z2562 50) u58 58)⟩,⟨⟨Z454,Z3710,Z454,Z454⟩,(R Z1049 u5 5),Z1866,(R u50 Z2766 50)⟩,⟨⟨Z598,Z3868,Z598,Z598⟩,Z1200,Z2057,(R u57 Z2923 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3353,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z779,(R Z4021 u90 90),Z779,Z779⟩,Z1501,Z2411⟩,⟨⟨(R u7 Z305 7),Z3568,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z938,(R (R Z4137 u106 106) u124 124),Z938,Z938⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z497,Z3754,Z497,Z497⟩,Z1097,(R u37 Z1906 37),Z2813⟩,⟨⟨Z637,Z3916,Z637,Z637⟩,Z1224,(R Z2142 u58 58),(R u57 Z3015 57)⟩⟩,⟨⟨⟨Z141,Z3424,Z141,Z141⟩,⟨Z802,(R Z4041 u106 106),Z802,Z802⟩,(R u126 Z1536 126),Z2444⟩,⟨⟨Z360,Z3609,Z360,Z360⟩,Z974,(R (R Z1759 u106 106) u114 114),(R u50 Z2658 50)⟩,⟨⟨Z532,Z3784,Z532,Z532⟩,(R u7 Z1132 7),(R u101 Z1939 101),Z2855⟩,⟨⟨Z680,Z3947,Z680,Z680⟩,Z1305,(R Z2221 u123 123),(R u126 (R u122 Z3203 122) 126)⟩⟩,⟨⟨⟨Z182,Z3456,Z182,Z182⟩,⟨(R (R Z859 u89 89) u113 113),Z4069,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1565,Z2482⟩,⟨⟨(R u1 Z398 1),Z3653,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1011,Z1831,Z2700⟩,⟨⟨Z574,Z3824,Z574,Z574⟩,(R u71 Z1174 71),Z2028,(R Z2884 u64 64)⟩,⟨⟨(R u7 Z713 7),Z3976,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1366 u28 28),Z2299,(R (R Z3262 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3325,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z765,Z4001,Z765,Z765⟩,Z1468,(R u126 Z2375 126)⟩,⟨⟨Z285,Z3524,Z285,Z285⟩,⟨(R (R Z914 u90 90) u114 114),(R Z4111 u124 124),(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,Z1644,(R (R u50 Z2567 50) u58 58)⟩,⟨⟨Z458,Z3716,Z458,Z458⟩,Z1054,Z1870,(R u126 Z2781 126)⟩,⟨⟨Z609,Z3882,Z609,Z609⟩,Z1205,(R u57 Z2067 57),(R u57 Z2927 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3373,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z787,(R (R Z4025 u90 90) u106 106),Z787,Z787⟩,Z1506,Z2418⟩,⟨⟨(R u71 Z321 71),Z3574,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z947,(R Z4144 u124 124),Z947,Z947⟩,(R u101 (R u65 Z1698 65) 101),(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z505,Z3759,Z505,Z505⟩,Z1102,(R u37 Z1911 37),Z2829⟩,⟨⟨(R Z646 u69 69),Z3930,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1228,(R Z2191 u44 44),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u188 188)⟩⟩,⟨⟨⟨Z157,Z3432,Z157,Z157⟩,⟨Z806,Z4046,Z806,Z806⟩,(R u126 Z1546 126),(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u71 Z364 71),Z3615,(R u71 Z364 71),(R u71 Z364 71)⟩,Z989,Z1787,(R u50 Z2662 50)⟩,⟨⟨Z541,Z3791,Z541,Z541⟩,(R u7 Z1141 7),(R u37 (R u7 Z1962 7) 37),Z2859⟩,⟨⟨Z693,Z3955,Z693,Z693⟩,(R (R Z1312 u28 28) u58 58),Z2258,Z3226⟩⟩,⟨⟨⟨Z186,Z3469,Z186,Z186⟩,⟨(R u50 Z868 50),Z4075,(R u50 Z868 50),(R u50 Z868 50)⟩,Z1571,Z2486⟩,⟨⟨(R u65 Z418 65),Z3661,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1018,(R Z1840 u44 44),(R u37 Z2716 37)⟩,⟨⟨Z579,Z3828,Z579,Z579⟩,Z1184,Z2033,Z2895⟩,⟨⟨(R u7 Z720 7),(R Z3981 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R (R Z1389 u89 89) u95 95) u123 123),(R (R Z2325 u105 105) u125 125),(R u126 Z3294 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R u126 Z3305 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z733 71),Z3987,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1425,Z2340⟩,⟨⟨Z247,Z3503,Z247,Z247⟩,⟨(R u50 Z877 50),(R Z4086 u106 106),(R u50 Z877 50),(R u50 Z877 50)⟩,Z1606,(R u57 Z2499 57)⟩,⟨⟨Z444,Z3670,Z444,Z444⟩,Z1023,Z1849,(R u101 Z2742 101)⟩,⟨⟨Z591,Z3833,Z591,Z591⟩,Z1193,Z2050,Z2909⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3333,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z772,Z4012,Z772,Z772⟩,Z1473,Z2388⟩,⟨⟨Z293,Z3536,Z293,Z293⟩,⟨Z921,Z4125,Z921,Z921⟩,(R Z1653 u95 95),Z2616⟩,⟨⟨(R (R Z489 u90 90) u106 106),Z3724,(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,Z1067,(R u101 Z1892 101),Z2795⟩,⟨⟨(R Z625 u5 5),Z3896,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1215,Z2122,(R u57 Z3002 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3386,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z795,(R (R Z4031 u90 90) u124 124),Z795,Z795⟩,Z1517,Z2430⟩,⟨⟨(R u7 Z337 7),Z3589,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z958,Z4152,Z958,Z958⟩,(R u50 Z1728 50),(R u50 Z2651 50)⟩,⟨⟨Z519,Z3764,Z519,Z519⟩,Z1112,(R u101 Z1932 101),Z2836⟩,⟨⟨Z657,Z3939,Z657,Z657⟩,(R u57 Z1244 57),Z2201,(R u57 Z3123 57)⟩⟩,⟨⟨⟨Z162,Z3439,Z162,Z162⟩,⟨(R u1 Z823 1),Z4057,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1557,Z2463⟩,⟨⟨(R u71 Z369 71),Z3620,(R u71 Z369 71),(R u71 Z369 71)⟩,Z998,Z1814,Z2680⟩,⟨⟨Z548,Z3809,Z548,Z548⟩,(R u7 Z1149 7),(R u101 (R u71 Z1997 71) 101),Z2869⟩,⟨⟨Z701,(R Z3962 u90 90),Z701,Z701⟩,Z1359,(R (R Z2275 u106 106) u124 124),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3317,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z746 71),Z3992,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z1442 u90 90) u124 124),(R Z2353 u62 62)⟩,⟨⟨Z264,Z3509,Z264,Z264⟩,⟨Z881,Z4096,Z881,Z881⟩,Z1620,(R u50 Z2553 50)⟩,⟨⟨Z451,Z3696,Z451,Z451⟩,Z1032,Z1858,Z2757⟩,⟨⟨Z595,Z3854,Z595,Z595⟩,Z1197,Z2054,(R u57 Z2920 57)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3339,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z776,(R Z4017 u90 90),Z776,Z776⟩,(R (R Z1498 u89 89) u125 125),Z2404⟩,⟨⟨(R Z297 u69 69),Z3563,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z928,(R Z4132 u106 106),Z928,Z928⟩,(R Z1657 u95 95),Z2626⟩,⟨⟨Z493,Z3746,Z493,Z493⟩,(R Z1075 u69 69),(R u101 Z1901 101),Z2807⟩,⟨⟨Z631,Z3905,Z631,Z631⟩,Z1221,(R (R Z2138 u44 44) u58 58),(R u57 Z3012 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3395,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z799,Z4037,Z799,Z799⟩,(R u126 Z1530 126),Z2435⟩,⟨⟨(R u7 Z342 7),Z3596,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z969,(R Z4162 u124 124),Z969,Z969⟩,(R u50 Z1732 50),Z2655⟩,⟨⟨Z526,Z3780,Z526,Z526⟩,Z1127,(R u101 Z1936 101),Z2843⟩,⟨⟨Z675,Z3944,Z675,Z675⟩,(R u57 Z1251 57),(R Z2218 u105 105),(R u126 (R u122 Z3197 122) 126)⟩⟩,⟨⟨⟨Z179,Z3449,Z179,Z179⟩,⟨(R u65 Z840 65),Z4064,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1562,Z2469⟩,⟨⟨(R u1 Z389 1),Z3647,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1003,Z1822,(R (R Z2695 u114 114) u124 124)⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z3820,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R u71 Z1165 71),Z2022,(R Z2881 u64 64)⟩,⟨⟨Z705,Z3968,Z705,Z705⟩,(R Z1363 u28 28),(R u37 Z2291 37),(R (R Z3258 u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3322,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z761,Z3998,Z761,Z761⟩,Z1447,(R u126 Z2369 126)⟩,⟨⟨(R Z269 u5 5),Z3515,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z891,Z4106,Z891,Z891⟩,(R (R Z1631 u28 28) u64 64),(R (R u50 Z2563 50) u58 58)⟩,⟨⟨Z455,Z3712,Z455,Z455⟩,Z1050,Z1867,Z2769⟩,⟨⟨Z599,Z3875,Z599,Z599⟩,Z1201,Z2059,(R u57 Z2924 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3357,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z780,(R Z4022 u90 90),Z780,Z780⟩,Z1502,Z2412⟩,⟨⟨(R u7 Z314 7),Z3569,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z940,(R Z4139 u106 106),Z940,Z940⟩,(R u37 (R u1 Z1677 1) 37),(R Z2643 u113 113)⟩,⟨⟨Z499,Z3756,Z499,Z499⟩,Z1098,(R u37 Z1907 37),Z2815⟩,⟨⟨Z638,(R Z3922 u106 106),Z638,Z638⟩,Z1225,(R (R Z2143 u44 44) u58 58),(R (R (R (R Z3073 u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨Z152,Z3425,Z152,Z152⟩,⟨Z803,Z4042,Z803,Z803⟩,Z1540,Z2450⟩,⟨⟨(R u71 Z361 71),Z3610,(R u71 Z361 71),(R u71 Z361 71)⟩,Z976,(R (R Z1763 u106 106) u114 114),(R u50 Z2659 50)⟩,⟨⟨Z535,Z3786,Z535,Z535⟩,(R u7 Z1135 7),(R u101 Z1940 101),Z2856⟩,⟨⟨Z682,Z3948,Z682,Z682⟩,(R Z1309 u28 28),(R (R Z2222 u105 105) u123 123),(R u126 (R Z3208 u125 125) 126)⟩⟩,⟨⟨⟨Z183,Z3458,Z183,Z183⟩,⟨Z864,(R Z4070 u106 106),Z864,Z864⟩,Z1566,Z2483⟩,⟨⟨(R u1 Z401 1),Z3654,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1014,Z1834,(R u37 Z2703 37)⟩,⟨⟨Z575,Z3825,Z575,Z575⟩,(R Z1177 u95 95),Z2029,(R Z2885 u64 64)⟩,⟨⟨(R u7 Z714 7),(R Z3977 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1367,(R u101 Z2304 101),(R (R (R Z3263 u95 95) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3327,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z768,Z4002,Z768,Z768⟩,Z1469,(R Z2377 u106 106)⟩,⟨⟨Z287,Z3528,Z287,Z287⟩,⟨(R (R Z915 u90 90) u114 114),Z4113,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,Z1646,Z2594⟩,⟨⟨Z459,Z3718,Z459,Z459⟩,Z1056,(R u37 Z1885 37),Z2783⟩,⟨⟨Z611,Z3883,Z611,Z611⟩,Z1209,(R u57 Z2070 57),(R u57 Z2928 57)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3380,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z788,(R Z4026 u90 90),Z788,Z788⟩,Z1508,Z2420⟩,⟨⟨(R u71 Z330 71),Z3575,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z948,Z4146,Z948,Z948⟩,Z1712,Z2647⟩,⟨⟨Z509,Z3760,Z509,Z509⟩,Z1103,(R u37 Z1912 37),Z2830⟩,⟨⟨(R Z647 u69 69),Z3932,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1231,(R Z2192 u44 44),(R (R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨Z158,Z3433,Z158,Z158⟩,⟨Z811,(R Z4047 u124 124),Z811,Z811⟩,(R Z1547 u90 90),(R Z2459 u64 64)⟩,⟨⟨(R u71 Z365 71),Z3616,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z992 u28 28),Z1788,(R u50 Z2663 50)⟩,⟨⟨Z544,Z3792,Z544,Z544⟩,(R u7 Z1143 7),(R u37 (R u7 Z1971 7) 37),Z2862⟩,⟨⟨Z695,Z3956,Z695,Z695⟩,(R Z1313 u58 58),Z2267,Z3231⟩⟩,⟨⟨⟨Z187,Z3477,Z187,Z187⟩,⟨Z869,(R Z4076 u124 124),Z869,Z869⟩,Z1572,Z2487⟩,⟨⟨(R u65 Z424 65),Z3663,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1019,Z1841,(R u37 Z2719 37)⟩,⟨⟨Z580,Z3829,Z580,Z580⟩,Z1186,Z2034,Z2897⟩,⟨⟨(R u7 Z722 7),Z3982,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R (R Z1390 u89 89) u95 95) u123 123),Z2329,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R u126 Z3306 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z736 71),Z3989,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1426,Z2342⟩,⟨⟨Z259,Z3505,Z259,Z259⟩,⟨Z878,Z4088,Z878,Z878⟩,Z1608,(R u57 Z2503 57)⟩,⟨⟨Z446,Z3674,Z446,Z446⟩,Z1025,Z1850,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z592,Z3835,Z592,Z592⟩,Z1194,Z2051,Z2910⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3335,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z773,Z4013,Z773,Z773⟩,(R (R (R Z1495 u89 89) u95 95) u125 125),Z2392⟩,⟨⟨(R Z294 u69 69),Z3545,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z922,(R Z4126 u124 124),Z922,Z922⟩,(R Z1654 u95 95),Z2617⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z3733,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,(R Z1070 u69 69),(R u101 Z1895 101),(R u126 Z2799 126)⟩,⟨⟨Z626,Z3900,Z626,Z626⟩,Z1217,Z2124,(R u57 Z3003 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3388,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z796,(R Z4033 u90 90),Z796,Z796⟩,(R Z1524 u62 62),Z2432⟩,⟨⟨(R u7 Z339 7),Z3591,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z961,Z4158,Z961,Z961⟩,(R u50 Z1729 50),Z2652⟩,⟨⟨Z522,Z3775,Z522,Z522⟩,Z1123,(R u101 Z1933 101),Z2837⟩,⟨⟨Z667,Z3940,Z667,Z667⟩,(R u57 Z1245 57),Z2203,(R u57 Z3124 57)⟩⟩,⟨⟨⟨Z163,Z3443,Z163,Z163⟩,⟨(R u1 Z827 1),Z4058,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1558,Z2465⟩,⟨⟨(R u71 Z370 71),Z3635,(R u71 Z370 71),(R u71 Z370 71)⟩,Z999,Z1817,Z2683⟩,⟨⟨Z551,Z3810,Z551,Z551⟩,Z1151,(R u101 (R u71 Z1999 71) 101),Z2875⟩,⟨⟨Z702,Z3963,Z702,Z702⟩,Z1360,Z2276,(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3318,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z749 71),Z3994,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z1443 u90 90) u124 124),(R u126 Z2358 126)⟩,⟨⟨Z265,Z3510,Z265,Z265⟩,⟨(R u50 Z882 50),(R Z4097 u124 124),(R u50 Z882 50),(R u50 Z882 50)⟩,(R Z1627 u28 28),(R u50 Z2557 50)⟩,⟨⟨Z452,Z3707,Z452,Z452⟩,(R Z1044 u5 5),Z1859,(R u50 Z2760 50)⟩,⟨⟨Z596,Z3861,Z596,Z596⟩,Z1198,Z2055,(R u57 Z2921 57)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3351,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z777,(R Z4018 u90 90),Z777,Z777⟩,(R (R (R Z1499 u89 89) u95 95) u125 125),Z2408⟩,⟨⟨(R Z298 u69 69),Z3564,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z932,(R Z4135 u106 106),Z932,Z932⟩,Z1658,Z2639⟩,⟨⟨Z494,Z3752,Z494,Z494⟩,Z1076,(R u101 (R Z1904 u69 69) 101),Z2808⟩,⟨⟨Z632,Z3906,Z632,Z632⟩,Z1222,(R (R Z2140 u44 44) u58 58),(R u57 Z3013 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3401,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z800,Z4038,Z800,Z800⟩,Z1534,Z2437⟩,⟨⟨(R u7 Z343 7),Z3601,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z970,Z4164,Z970,Z970⟩,Z1734,Z2656⟩,⟨⟨Z529,Z3782,Z529,Z529⟩,Z1128,(R u101 Z1937 101),Z2847⟩,⟨⟨Z677,Z3945,Z677,Z677⟩,(R u57 Z1253 57),(R (R Z2219 u105 105) u123 123),(R u126 (R u122 Z3201 122) 126)⟩⟩,⟨⟨⟨Z180,Z3452,Z180,Z180⟩,⟨(R u65 Z843 65),Z4066,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1563,Z2470⟩,⟨⟨(R u1 Z392 1),Z3651,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1004,Z1825,(R (R Z2697 u114 114) u124 124)⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z3822,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,(R u71 Z1167 71),Z2025,Z2882⟩,⟨⟨(R u7 Z707 7),Z3972,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1364 u28 28),(R u37 Z2294 37),(R (R (R Z3259 u95 95) u123 123) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3323,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z762,(R Z3999 u90 90),Z762,Z762⟩,Z1461,Z2370⟩,⟨⟨(R Z270 u5 5),Z3519,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z902,Z4109,Z902,Z902⟩,(R (R Z1632 u28 28) u64 64),(R (R u50 Z2565 50) u58 58)⟩,⟨⟨Z456,Z3713,Z456,Z456⟩,Z1051,Z1868,(R u50 Z2772 50)⟩,⟨⟨Z602,Z3880,Z602,Z602⟩,Z1202,Z2060,(R u57 Z2925 57)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3359,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z782,(R Z4023 u90 90),Z782,Z782⟩,Z1503,Z2414⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3570,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z943,Z4142,Z943,Z943⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z500,Z3757,Z500,Z500⟩,Z1099,(R u37 Z1908 37),Z2817⟩,⟨⟨Z641,Z3923,Z641,Z641⟩,Z1226,Z2170,(R (R (R (R Z3074 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨⟨Z155,Z3427,Z155,Z155⟩,⟨Z804,Z4043,Z804,Z804⟩,(R u126 Z1541 126),(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u71 Z362 71),Z3613,(R u71 Z362 71),(R u71 Z362 71)⟩,Z980,Z1765,(R u50 Z2660 50)⟩,⟨⟨Z538,Z3787,Z538,Z538⟩,(R u7 Z1137 7),(R u101 Z1941 101),Z2857⟩,⟨⟨Z686,(R Z3951 u106 106),Z686,Z686⟩,(R (R Z1310 u28 28) u58 58),Z2254,Z3211⟩⟩,⟨⟨⟨Z184,Z3463,Z184,Z184⟩,⟨Z865,Z4071,Z865,Z865⟩,Z1568,Z2484⟩,⟨⟨Z410,Z3656,Z410,Z410⟩,Z1016,Z1837,(R u37 Z2710 37)⟩,⟨⟨Z576,Z3826,Z576,Z576⟩,Z1182,Z2030,Z2888⟩,⟨⟨(R u7 Z716 7),Z3979,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1375,(R u101 Z2311 101),(R u126 Z3292 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3328,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z769,Z4004,Z769,Z769⟩,Z1470,Z2382⟩,⟨⟨Z288,Z3530,Z288,Z288⟩,⟨(R (R Z916 u90 90) u114 114),(R Z4115 u106 106),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,Z1647,Z2606⟩,⟨⟨Z460,Z3719,Z460,Z460⟩,Z1058,(R u37 (R Z1888 u5 5) 37),(R u126 Z2788 126)⟩,⟨⟨Z612,Z3884,Z612,Z612⟩,Z1210,(R u57 Z2074 57),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3382,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z790,(R Z4027 u90 90),Z790,Z790⟩,Z1511,Z2421⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3577,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z950,Z4148,Z950,Z950⟩,Z1723,(R u50 Z2648 50)⟩,⟨⟨Z512,Z3761,Z512,Z512⟩,Z1106,(R u37 Z1913 37),Z2832⟩,⟨⟨(R Z649 u69 69),(R Z3933 u124 124),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1232,(R Z2193 u44 44),(R u57 Z3116 57)⟩⟩,⟨⟨⟨Z159,Z3434,Z159,Z159⟩,⟨(R u1 Z814 1),Z4049,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1554,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u71 Z366 71),Z3617,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z994 u28 28),Z1791,Z2665⟩,⟨⟨Z545,Z3801,Z545,Z545⟩,(R u7 Z1145 7),(R u37 (R u7 Z1973 7) 37),Z2863⟩,⟨⟨Z696,(R Z3957 u124 124),Z696,Z696⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2270 u106 106) u124 124),(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z188,Z3483,Z188,Z188⟩,⟨(R u50 Z873 50),Z4078,(R u50 Z873 50),(R u50 Z873 50)⟩,Z1574,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3665,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1020,(R Z1842 u44 44),Z2722⟩,⟨⟨Z581,Z3830,Z581,Z581⟩,Z1187,Z2035,Z2901⟩,⟨⟨(R u7 Z723 7),Z3983,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1391 u89 89) u123 123),Z2330,Z3299⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2287719 ok2287719)
