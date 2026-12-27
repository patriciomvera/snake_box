import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2481078 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 819750800968704162) (lf 14832771277) (lf 974935)) (node (lf 11879587985) (lf 12819226791) (lf 14832853203) (lf 3178785)) (node (lf 981886983952629915) (lf 4501284810151336230938) (lf 15772442787) (lf 117661166649416)) (node (lf 8265006124671624773776) (lf 140200551833759) (lf 59930565189677) (lf 8265006124671624773776))) (node (node (lf 13221601413) (lf 8560081976655523119240) (lf 1008921229187940496) (lf 8523833435)) (node (lf 29138736029701) (lf 106114751783081) (lf 123709890928797) (lf 3342675)) (node (lf 1302559) (lf 35738221977645) (lf 4353927054535982596166) (lf 1302559)) (node (lf 29140078370853) (lf 1153027620231151792) (lf 17114718443) (lf 29140078370853))) (node (node (lf 110512261177481) (lf 1417261) (lf 120960574963908) (lf 140204578693311)) (node (lf 118207768879251) (lf 3557187603) (lf 123710025195679) (lf 117657945423896)) (node (lf 14966579351) (lf 851282596235411612) (lf 7047274537) (lf 14966579351)) (node (lf 125906229436579) (lf 125907571875973) (lf 1153052362330144976) (lf 125906229436579))) (node (node (lf 148437157003280) (lf 8707655931444491223180) (lf 712789) (lf 3260675)) (node (lf 10738671766) (lf 16376045732) (lf 1153045214564942032) (lf 102266661453876)) (node (lf 106113677910173) (lf 69823216672815) (lf 1049465172316979368) (lf 106113677910173)) (node (lf 30239321546787) (lf 40136939708425) (lf 2056437) (lf 30239321546787)))) (node (node (node (lf 10872832132) (lf 26940786663461) (lf 13758931085) (lf 8523800631)) (node (lf 1204243) (lf 1450033) (lf 16846151899) (lf 3195179)) (node (lf 51129237069837) (lf 855787295844155546) (lf 486445941139456036) (lf 117661971955796)) (node (lf 3615787041520735256611) (lf 1581121) (lf 15906726061) (lf 3615787041520735256611))) (node (node (lf 22541666164741) (lf 1400875) (lf 5704933395) (lf 17114816731)) (node (lf 46732801122309) (lf 97318390276241) (lf 1008927827197329564) (lf 3244399)) (node (lf 6375612447) (lf 11658617006051033448476) (lf 131407143297191) (lf 6375612447)) (node (lf 55528894308389) (lf 1153027620096835744) (lf 17114718383) (lf 55528894308389))) (node (node (lf 900812294115631236) (lf 2213825486369090469900) (lf 134155184283844) (lf 9445881521099733975230)) (node (lf 100615985488019) (lf 3959840803) (lf 140202699612375) (lf 102265050841116)) (node (lf 35736342749213) (lf 35738356244511) (lf 57731139051561) (lf 35736342749213)) (node (lf 99517145063557) (lf 125908377182341) (lf 1153052362061512880) (lf 99517145063557))) (node (node (lf 11678236816) (lf 3288719399) (lf 794709) (lf 3227913)) (node (lf 32437673631771) (lf 531458844581576742) (lf 1153045214564843680) (lf 139650057355316)) (node (lf 123708011454623) (lf 140200686117051) (lf 7449960491) (lf 123708011454623)) (node (lf 56628540153895) (lf 1044945627757707400) (lf 2023651) (lf 56628540153895)))) (node (node (node (lf 4630585349) (lf 468400752277372936) (lf 53331750395977) (lf 17114783975)) (node (lf 10403111059) (lf 26941055115281) (lf 9224371956933029675162) (lf 3277117)) (node (lf 121506840682651) (lf 1126004372998013082) (lf 128108474179749) (lf 1753174)) (node (lf 15235080355) (lf 292768064666468384) (lf 130307497500845) (lf 15235080355))) (node (node (lf 9740205143287027277828) (lf 10994736881380318601250) (lf 14295916691) (lf 2089087)) (node (lf 30238247673875) (lf 11879686289) (lf 1826911) (lf 3342703)) (node (lf 10805829787) (lf 103916399665325) (lf 9076843046387410583718) (lf 10805829787)) (node (lf 55528357404677) (lf 55530236715013) (lf 16040960233) (lf 55528357404677))) (node (node (lf 86321394720901) (lf 103915460059301) (lf 1108007568553951430) (lf 17249067201)) (node (lf 963870386419851410) (lf 32988906012708) (lf 1144036915530088606) (lf 116559507521576)) (node (lf 35736342732825) (lf 69823350956087) (lf 128108608659625) (lf 35736342732825)) (node (lf 125906229502117) (lf 1630279) (lf 974899) (lf 125906229502117))) (node (node (lf 3288473609) (lf 7449468971) (lf 794697) (lf 3244303)) (node (lf 87421711769747) (lf 105015642742935) (lf 7181475939) (lf 139650191573046)) (node (lf 106113677893777) (lf 140200686117039) (lf 15906726059) (lf 106113677893777)) (node (lf 100616656707747) (lf 181426532859980) (lf 1859795) (lf 100616656707747)))) (node (node (node (lf 2508919334607006007301) (lf 97318121824393) (lf 15101206729) (lf 16577781943)) (node (lf 29139004465171) (lf 11215908654132681342992) (lf 123709890978005) (lf 3342663)) (node (lf 990895282853224602) (lf 35738222026781) (lf 9003056068993060733092) (lf 2080894)) (node (lf 29139809902627) (lf 106115691421857) (lf 69826438291503) (lf 29139809902627))) (node (node (lf 110511187370117) (lf 837765199746654370) (lf 981902380739747986) (lf 572024230804963390)) (node (lf 10256777031044749778962) (lf 12953460881) (lf 69825364451415) (lf 92369177608216)) (node (lf 10671579287) (lf 106115557138589) (lf 7047274597) (lf 10671579287)) (node (lf 99517145063587) (lf 117111747322053) (lf 16040730801) (lf 99517145063587))) (node (node (lf 112711552966797) (lf 130304812884133) (lf 1108007568553853078) (lf 3162371)) (node (lf 144128933447761928) (lf 134702859460773) (lf 123710025212065) (lf 98967589650476)) (node (lf 53330676293657) (lf 34638576148511) (lf 15638241481) (lf 53330676293657)) (node (lf 8412490009117514285188) (lf 14362935495) (lf 811059) (lf 8412490009117514285188))) (node (node (lf 11879456909) (lf 16040468655) (lf 6376087579) (lf 3211543)) (node (lf 102815008776339) (lf 135252212498582) (lf 15772459235) (lf 117660629778496)) (node (lf 123705863905425) (lf 140200551866551) (lf 15772442795) (lf 123705863905425)) (node (lf 127005875314855) (lf 15705260236) (lf 16443416757) (lf 127005875314855))))) (node (node (node (node (lf 1204357) (lf 1035923583082487970) (lf 15906513101) (lf 974903)) (node (lf 14027071633) (lf 16040452263) (lf 16846135515) (lf 3178789)) (node (lf 981886983952621714) (lf 4501275802401721630746) (lf 1053968771944571042) (lf 125357748158536)) (node (lf 2617548835) (lf 9371810785588751483038) (lf 59930162339885) (lf 2617548835))) (node (node (lf 13221798021) (lf 1044928033423917192) (lf 1728595) (lf 8523833403)) (node (lf 46732801155093) (lf 11879702697) (lf 123709890863261) (lf 3277151)) (node (lf 2214846491) (lf 35738221977629) (lf 4353927054535982596134) (lf 2214846491)) (node (lf 24741763391493) (lf 1153027620231151776) (lf 16040943791) (lf 24741763391493))) (node (node (lf 110512261243017) (lf 26941055082509) (lf 134155184283858) (lf 140203773386943)) (node (lf 100615985504407) (lf 3959873587) (lf 140202833862871) (lf 1245208)) (node (lf 14966841503) (lf 1564735) (lf 57731273269289) (lf 14966841503)) (node (lf 99517413531813) (lf 125908377247941) (lf 1153052362330144944) (lf 99517413531813))) (node (node (lf 1302673) (lf 8707709976289488486540) (lf 794711) (lf 3293443)) (node (lf 10268885128) (lf 134153036538020) (lf 1013431976714698912) (lf 116560312827956)) (node (lf 123705863954589) (lf 106115691405495) (lf 7449976939) (lf 123705863954589)) (node (lf 56627600613411) (lf 114912455614661) (lf 2007267) (lf 56627600613411)))) (node (node (node (lf 1089541) (lf 216195324652584968) (lf 15906611405) (lf 7986798679)) (node (lf 1543675923) (lf 35737416622125) (lf 14967070875) (lf 3309867)) (node (lf 3394471143134332141588) (lf 1126004373065261226) (lf 468429893160960036) (lf 125358553464916)) (node (lf 11208532131) (lf 35738356162593) (lf 15906676941) (lf 11208532131))) (node (node (lf 40133852209157) (lf 32438747504683) (lf 12470404365078758055954) (lf 17114816699)) (node (lf 83418980732527781374738436) (lf 11879686313) (lf 1008927827197264028) (lf 3260783)) (node (lf 4228112407) (lf 106115557187765) (lf 9076870068535266394310) (lf 4228112407)) (node (lf 55528088969221) (lf 1613893) (lf 140203773485287) (lf 55528088969221))) (node (node (lf 24740957921293) (lf 3984766960640735870988) (lf 1761367) (lf 9445881521099197104318)) (node (lf 118209782145171) (lf 3959840787) (lf 140202699579551) (lf 1277980)) (node (lf 53328528793629) (lf 69823350956091) (lf 7047028777) (lf 53328528793629)) (node (lf 125906229469349) (lf 954875284611965060) (lf 1153051262549885104) (lf 125906229469349))) (node (node (lf 1187857) (lf 4228259887) (lf 6510256153) (lf 3326217)) (node (lf 32437539397651) (lf 531458844581576726) (lf 1153045214430625952) (lf 105565330604086)) (node (lf 88521223381137) (lf 106115691372719) (lf 16040960235) (lf 88521223381137)) (node (lf 56628540137507) (lf 1044949476249747592) (lf 2023635) (lf 56628540137507)))) (node (node (node (lf 2483200005) (lf 468400752277356552) (lf 14027432137) (lf 17114783959)) (node (lf 14161240211) (lf 35737416605713) (lf 1810525) (lf 3350935)) (node (lf 121508719763613) (lf 1548349) (lf 9003074085041039229124) (lf 1835104)) (node (lf 15235113123) (lf 35738289045536) (lf 1067481769849749676) (lf 15235113123))) (node (node (lf 84122371432581) (lf 102816082665643) (lf 14698602707) (lf 69827243663455)) (node (lf 30238650343447) (lf 106114751733905) (lf 69825498701911) (lf 3252619)) (node (lf 10805829783) (lf 103916399665309) (lf 9076870068535266164902) (lf 10805829783)) (node (lf 55528894275589) (lf 55531042086981) (lf 17248936173) (lf 55528894275589))) (node (node (lf 95117487743109) (lf 130303739125925) (lf 999917328870719638) (lf 141304358772929)) (node (lf 1253401) (lf 32988906012692) (lf 1843297) (lf 117659019165736)) (node (lf 35736342732817) (lf 69823350956079) (lf 15638257865) (lf 35736342732817)) (node (lf 125905692565637) (lf 56630687899719) (lf 1007715) (lf 125905692565637))) (node (node (lf 3288604689) (lf 7449468967) (lf 794649) (lf 3260687)) (node (lf 102815008792731) (lf 104465886920854) (lf 6778806307) (lf 109963645616186)) (node (lf 123705863938193) (lf 140200686117023) (lf 16040943843) (lf 123705863938193)) (node (lf 127004935774371) (lf 1794253) (lf 1126035163149254866) (lf 127004935774371)))) (node (node (node (lf 11074084997) (lf 128104447385737) (lf 123709085524113) (lf 16577650871)) (node (lf 46732801122323) (lf 97318524526761) (lf 123709890977949) (lf 3195211)) (node (lf 8117414157133615939724) (lf 33539064504365) (lf 9003074083391570215076) (lf 8117414157133615939724)) (node (lf 55528088969251) (lf 141300197744829) (lf 1648378493627318318) (lf 55528088969251))) (node (node (lf 110512261111941) (lf 1053937981860438178) (lf 1744981) (lf 572024230268092478)) (node (lf 10256777044239291965458) (lf 3691421747) (lf 12913153249393756520478) (lf 98966247473176)) (node (lf 12819095707) (lf 106115557073053) (lf 57731273498697) (lf 12819095707)) (node (lf 125905424130211) (lf 125907840344261) (lf 15906709713) (lf 125905424130211))) (node (node (lf 918820095555379332) (lf 130303739076749) (lf 9076798001593970114710) (lf 3195139)) (node (lf 88520954929289) (lf 12617949348) (lf 141302345474257) (lf 102266124582956)) (node (lf 53330676293649) (lf 69823216705591) (lf 15638241449) (lf 53330676293649)) (node (lf 8412526037914533249156) (lf 15436677319) (lf 679987) (lf 8412526037914533249156))) (node (node (lf 10805715081) (lf 11745452199) (lf 6107586587) (lf 3277079)) (node (lf 120407194820755) (lf 1107989974220062870) (lf 15369789603) (lf 125357211287616)) (node (lf 123708011454617) (lf 140200551866543) (lf 16846250155) (lf 123708011454617)) (node (lf 127005338427555) (lf 7315497029) (lf 2023543) (lf 127005338427555))))) (node (node (node (node (lf 1335429) (lf 1035927981531652258) (lf 14832738501) (lf 8523800679)) (node (lf 14027202705) (lf 16040583343) (lf 14832853147) (lf 3211559)) (node (lf 1286173) (lf 105015911211163) (lf 1876069) (lf 126457259802696)) (node (lf 2885984291) (lf 9371810785588483047582) (lf 1639370194860736556) (lf 2885984291))) (node (node (lf 882795696314450053) (lf 1044931881915957384) (lf 5839167571) (lf 8255266875)) (node (lf 29139004465157) (lf 12953460911) (lf 121510330736797) (lf 3318163)) (node (lf 2214846487) (lf 35738221912093) (lf 4353900032388126785574) (lf 2214846487)) (node (lf 55528357437477) (lf 9445602264933595480224) (lf 17114718439) (lf 55528357437477))) (node (node (lf 756688309946753156) (lf 59926672416805) (lf 134154714497220) (lf 9445881521099734106334)) (node (lf 118208171548823) (lf 3691405347) (lf 123710025162911) (lf 94568469331996)) (node (lf 8191210140627843104918) (lf 35738356244535) (lf 7047258185) (lf 8191210140627843104918)) (node (lf 95119098552453) (lf 117111747289221) (lf 1071986469257216176) (lf 95119098552453))) (node (node (lf 1433745) (lf 8707709976289488437388) (lf 712777) (lf 3326211)) (node (lf 87971199107208) (lf 1499191) (lf 1153045214564941984) (lf 117659824472116)) (node (lf 106113677910169) (lf 106115691405487) (lf 7449960547) (lf 106113677910169)) (node (lf 30239724216359) (lf 1044949476249747652) (lf 2007251) (lf 30239724216359)))) (node (node (node (lf 1409359877) (lf 468400752277372964) (lf 14832738445) (lf 7986798647)) (node (lf 1812111379) (lf 35737416622121) (lf 14698569883) (lf 3178801)) (node (lf 3394471143134332141580) (lf 1126004373065261210) (lf 486445941139210276) (lf 1736788)) (node (lf 11476967587) (lf 35738289143856) (lf 15906676909) (lf 11476967587))) (node (node (lf 22541666230281) (lf 32438613270563) (lf 14430150867) (lf 16846250171)) (node (lf 83418980840614172431630340) (lf 106114751766673) (lf 995415378645057692) (lf 3285391)) (node (lf 6375596055) (lf 106115557187757) (lf 9076870068535266394278) (lf 6375596055)) (node (lf 29140078338053) (lf 55530505183301) (lf 140203773485231) (lf 29140078338053))) (node (node (lf 24740957888517) (lf 3984766962290204639244) (lf 47834326425623) (lf 9445881518900173848766)) (node (lf 118209782210711) (lf 1482805) (lf 1008928926708973726) (lf 98967321215016)) (node (lf 35736342749209) (lf 35738356211759) (lf 15638257893) (lf 35736342749209)) (node (lf 125905424130181) (lf 1026932878649892996) (lf 1007735) (lf 125905424130181))) (node (node (lf 2214731789) (lf 7449485359) (lf 696393) (lf 3162383)) (node (lf 50031738724379) (lf 531454995955236886) (lf 1859683) (lf 117659958689846)) (node (lf 106113677893785) (lf 106115691372703) (lf 15906726115) (lf 106113677893785)) (node (lf 56628540203047) (lf 1044949476249731208) (lf 2056419) (lf 56628540203047)))) (node (node (node (lf 4630683653) (lf 97318121824421) (lf 15101206733) (lf 17114783927)) (node (lf 115459056910483) (lf 35737416572945) (lf 53332555816989) (lf 3178821)) (node (lf 846764701413228684) (lf 35738222026805) (lf 9003074085041039229092) (lf 1867876)) (node (lf 1017906985415508131) (lf 35738154827808) (lf 1957999) (lf 1017906985415508131))) (node (node (lf 110510650499205) (lf 102815948431523) (lf 14430134419) (lf 572024230805094494)) (node (lf 47832447000599) (lf 12953460905) (lf 53332690001951) (lf 3187075)) (node (lf 12819112095) (lf 103916399599773) (lf 9076870067985174806694) (lf 12819112095)) (node (lf 88255274378863047984037892) (lf 55531042021381) (lf 16040960209) (lf 88255274378863047984037892))) (node (node (lf 95118293082253) (lf 130304812884139) (lf 1108007568553951382) (lf 17248821441)) (node (lf 13745439023113) (lf 29140413874196) (lf 123710025212113) (lf 126455112319016)) (node (lf 53330676293661) (lf 69823350956063) (lf 15638257833) (lf 53330676293661)) (node (lf 125906229436549) (lf 179226167279687) (lf 1007667) (lf 125906229436549))) (node (node (lf 9731940489) (lf 11879702695) (lf 598041) (lf 3293455)) (node (lf 102814874558611) (lf 135252682399910) (lf 6913024035) (lf 117660227125306)) (node (lf 123708011454621) (lf 105015911309487) (lf 16846282987) (lf 123708011454621)) (node (lf 100617059377319) (lf 1925325) (lf 16443547861) (lf 100617059377319)))) (node (node (node (lf 13221568645) (lf 792726454291169416) (lf 14027399313) (lf 2056315)) (node (lf 15944596496389) (lf 106114751783085) (lf 121510733455517) (lf 3244363)) (node (lf 990895282651873420) (lf 33539064504349) (lf 9003074085041038983332) (lf 990895282651873420)) (node (lf 55528357404707) (lf 141300197744817) (lf 1648386740300103726) (lf 55528357404707))) (node (node (lf 92919001391241) (lf 1053944579064430763) (lf 121510330785989) (lf 572022031244836926)) (node (lf 87421443301523) (lf 3959857203) (lf 123710025195735) (lf 109961363914776)) (node (lf 14966579355) (lf 103915996946589) (lf 57731273498665) (lf 14966579355)) (node (lf 99517413499043) (lf 125908377215173) (lf 15906709681) (lf 99517413499043))) (node (node (lf 918828891648401540) (lf 6936768500368374268044) (lf 6510272597) (lf 3227907)) (node (lf 87971199107208) (lf 134153036538020) (lf 123709890896033) (lf 1409068)) (node (lf 87046200935750735069642768) (lf 69823216705583) (lf 128108474212521) (lf 87046200935750735069642768)) (node (lf 8412526040113556504708) (lf 15436792007) (lf 549504032302579762) (lf 8412526040113556504708))) (node (node (lf 11879456905) (lf 12819226795) (lf 4501428942933745877018) (lf 3326231)) (node (lf 120409073868947) (lf 1531963) (lf 15772475619) (lf 1572928)) (node (lf 123708011454609) (lf 140200551866527) (lf 9224444023324234498218) (lf 123708011454609)) (node (lf 127005875298467) (lf 3984911095072614285324) (lf 1040503) (lf 127005875298467))))) (node (node (node (node (lf 1335443) (lf 1384489) (lf 15906480325) (lf 8523800663)) (node (lf 7674638256168252833928) (lf 8781505959783715651750) (lf 14967070931) (lf 3227943)) (node (lf 18143888236565) (lf 138001528610971) (lf 486445941139456068) (lf 1638472)) (node (lf 2886000675) (lf 9371806279240076607646) (lf 15906726117) (lf 2886000675))) (node (node (lf 1122313) (lf 1044931881915941000) (lf 6107603027) (lf 17114816747)) (node (lf 46732801187861) (lf 106114751766697) (lf 1008927827197329612) (lf 3309933)) (node (lf 4228128799) (lf 33538661785629) (lf 4353927054535982366758) (lf 4228128799)) (node (lf 29139809902597) (lf 1153027620231053472) (lf 16040911023) (lf 29139809902597))) (node (node (lf 900803498022609028) (lf 59927477755949) (lf 1098999269653364932) (lf 9445881521099734106302)) (node (lf 118209782161559) (lf 3691405331) (lf 140202833862815) (lf 98966515908636)) (node (lf 1318945) (lf 35738356244527) (lf 7047258153) (lf 1318945)) (node (lf 125905692598437) (lf 125907840311429) (lf 1153052362329948336) (lf 125905692598437))) (node (node (lf 1433759) (lf 3288719403) (lf 712729) (lf 3350935)) (node (lf 10738671752) (lf 279253416822489110) (lf 9445746397716005126304) (lf 1474612)) (node (lf 123705863954585) (lf 106115691405471) (lf 8255299691) (lf 123705863954585)) (node (lf 56628003282983) (lf 936859236700815496) (lf 2056439) (lf 56628003282983)))) (node (node (node (lf 2483101701) (lf 468396903785332744) (lf 8707854109071898083468) (lf 7986667575)) (node (lf 1812127763) (lf 35737416605737) (lf 16846119067) (lf 3211569)) (node (lf 3394471143134332092428) (lf 1126003273486385306) (lf 130307766132901) (lf 125358687682646)) (node (lf 11476983971) (lf 35738289143840) (lf 15906480301) (lf 11476983971))) (node (node (lf 40134926082057) (lf 10994736874783114616866) (lf 14698586323) (lf 16846119099)) (node (lf 1237015) (lf 12953460909) (lf 1008927826794610844) (lf 3309935)) (node (lf 3468267126628559306774) (lf 106115557187741) (lf 8781695141208057757862) (lf 3468267126628559306774)) (node (lf 55528894341157) (lf 55531042054213) (lf 1144045712696983726) (lf 55528894341157))) (node (node (lf 42334217805837) (lf 97318390292645) (lf 52232641372183) (lf 17249067233)) (node (lf 963857191877664914) (lf 33538661720085) (lf 1144037465621479582) (lf 109962437656616)) (node (lf 53330676293663) (lf 35738356211743) (lf 128108608659657) (lf 53330676293663)) (node (lf 99517413499013) (lf 1026937276964839556) (lf 974947) (lf 99517413499013))) (node (node (lf 2214731785) (lf 3154468903) (lf 696345) (lf 3211535)) (node (lf 10404368998033204142098) (lf 531458844581478422) (lf 6913040483) (lf 1490998)) (node (lf 123705863938201) (lf 140200686117047) (lf 16846266603) (lf 123705863938201)) (node (lf 10847144912193109418018) (lf 876635) (lf 2056403) (lf 10847144912193109418018)))) (node (node (node (lf 4630814725) (lf 92919941079177) (lf 14027432081) (lf 16577781975)) (node (lf 29138736029715) (lf 11215841098488869093392) (lf 53332555702301) (lf 3227975)) (node (lf 990879889489084556) (lf 35738222026797) (lf 8707908163813707907236) (lf 1884262)) (node (lf 1351717) (lf 106115691421873) (lf 69826438324327) (lf 1351717))) (node (node (lf 92919001325701) (lf 129205167038635) (lf 14698569875) (lf 572024230805094462)) (node (lf 47832447049751) (lf 11879653521) (lf 69825498701855) (lf 3219847)) (node (lf 14966595743) (lf 106115557138605) (lf 1908841) (lf 14966595743)) (node (lf 95119098552483) (lf 11953868503918762827780) (lf 16040960177) (lf 95119098552483))) (node (node (lf 95118293049477) (lf 103915728511141) (lf 1108003719927611542) (lf 141304291655872)) (node (lf 2214797335) (lf 32988905898004) (lf 141302345490653) (lf 1376296)) (node (lf 35736342700049) (lf 34638576148527) (lf 128108608430249) (lf 35736342700049)) (node (lf 6641602578041397330052) (lf 127008023060679) (lf 811091) (lf 6641602578041397330052))) (node (node (lf 10805715085) (lf 12819243183) (lf 1794139) (lf 3178773)) (node (lf 120409073885339) (lf 135252682399894) (lf 15504023779) (lf 1523770)) (node (lf 106113677861009) (lf 105015911309471) (lf 16040943787) (lf 106113677861009)) (node (lf 127005338443943) (lf 1925339) (lf 16443547829) (lf 127005338443943)))) (node (node (node (lf 11074117765) (lf 1044931881915957412) (lf 15101206673) (lf 8523833451)) (node (lf 29139004497941) (lf 11879702701) (lf 123709890928845) (lf 3293515)) (node (lf 990895282853224588) (lf 33539064438813) (lf 1892455) (lf 990895282853224588)) (node (lf 55528894275619) (lf 869299194305052832) (lf 16040943847) (lf 55528894275619))) (node (node (lf 110511187435657) (lf 1053944579064422562) (lf 1098999269653364932) (lf 141304358985951)) (node (lf 100615582834835) (lf 3557187619) (lf 140202833862875) (lf 116558433779736)) (node (lf 12819095703) (lf 864795044787617948) (lf 7047274569) (lf 12819095703)) (node (lf 125905692565667) (lf 117111478853765) (lf 15638077617) (lf 125905692565667))) (node (node (lf 918828892453707908) (lf 8707709976289488486564) (lf 5839167561) (lf 3252619)) (node (lf 87971199107208) (lf 16376103093) (lf 141302345474209) (lf 100067638165556)) (node (lf 88521357631641) (lf 69823216705567) (lf 15638012073) (lf 88521357631641)) (node (lf 1368103) (lf 1646665) (lf 2023669) (lf 1368103))) (node (node (lf 14026940553) (lf 16040452267) (lf 14967087323) (lf 3244315)) (node (lf 981871590655615122) (lf 4501284810151336230954) (lf 15504007331) (lf 116561655005256)) (node (lf 7084274890716363292816) (lf 140200551833775) (lf 1941613) (lf 7084274890716363292816)) (node (lf 127005875364007) (lf 14027432133) (lf 974951) (lf 127005875364007))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xba238dc3bd087d 0x1c760f485230bb2 0x1c7e2aa81f90449 0x6e4390c1c90011) (w 0x19b435a868c8e47 0x199214bc061052e 0xe32332c0010cce 0x1acc34e46678512)) (q (w 0x1a3600083f10cba 0xb4234ec2bb05a5 0x197c32e4725857a 0x19ba32fc0010cbb) (w 0x4030865b0d6e 0x13407580e90e4f 0x762085c10f0216 0x14220ecc003000e))) (q (q (w 0x1cae2778729834a 0xe3a396c4370be5 0x5641c7472f82aa 0x1cce0d482d08e63) (w 0x1c7239ac58d0a29 0x74428a471d8c1a 0x7a417447378b1a 0x1cee0c782048e73)) (q (w 0xb4239ec1af05a1 0x154132473f8342 0x148c2ec82ec8e83 0x150438247438c1a) (w 0x1d160bc80688e0b 0x11423a3c4310885 0x119c3804749885a 0x1d360f485228e97)))) (q (q (q (w 0x14b23a7c42d08a9 0x115a3a8c4f70aa2 0x4fc0674753885a 0x12aa3aac2f505f2) (w 0x1adc34d475787ee 0x1a6e03083f10cde 0x1c323acc2b50b91 0xad42e1475b8bf2)) (q (w 0x1d7e21880948ebb 0x1d8627785390a15 0x1a223b1c41907d5 0x184c22a46898d6e) (w 0x1d9e2f884448ecb 0x1bda3b4c42f0885 0x62c0ee476b863e 0x1a20eec227044a))) (q (q (w 0x7d4112476d8542 0xdac179476f8542 0x1dce09a80688ee3 0x7d43b8477584ee) (w 0xd9e1b380688ee3 0x180c3bbc2bb05d1 0x1dee15d82d48ef3 0x14623bec1f105f1)) (q (w 0xc323bfc5f5077a 0x185c22b47818bce 0x7e4111478387ae 0x18541c082f68f0b) (w 0x1e260de82e28f0f 0x88a3c5c4f70a25 0x9f4034478d8376 0xaac0e382268f1f))))) (q (q (q (q (w 0x1e4e19086dc8f23 0x1a23cac2a30449 0xd8c17b479783ea 0x8940c582268f33) (w 0xc8418a86da8f37 0x1e7e1bc82f68f3b 0x1e3a3d0c29b00d1 0x1e3e186830f026a)) (q (w 0xd9a259c4b30c71 0x18ac38c436786ca 0x1e9611a830e8f47 0x1e9e1bd837d00d1) (w 0xc2a3d4c61505ed 0x13ec28a47ab86ea 0x1ebe1eb845a8f5b 0x144a3d8c61b05ed))) (q (q (w 0xa0411247b3877a 0x1ede15a82268f6b 0xc323d5c2330f55 0x1a43dcc0f306ee) (w 0xd6c17547bb8f56 0x175431c47bd8c12 0x188c17f47bf8ba2 0x18f42e6863a8f83)) (q (w 0x4f424584ce8c77 0x158c2b285068c7b 0x1c403783928f87 0x1f1e35b865a8f8b) (w 0xb423e4c4ef0a11 0x115a3e5c2bd062a 0x1a23e6c0c707ae 0x1a213cc08104f2)))) (q (q (q (w 0x10fa3e7c2b9054a 0xefc1f447d18772 0x13e428947d38072 0xa8c03447d58b0e) (w 0x1f660cb82d08faf 0x11423edc0c300d1 0x14aa3eec4bd0866 0x11523efc59f09fa)) (q (w 0xf2428c47e1818a 0x14623f1c5f5039a 0x1f9627b83bd0a9e 0x19da3f3c3c3087d) (w 0x405586590d6a 0x1fa604080688157 0xb723f5c1cd0445 0xacc1d347ed8656))) (q (q (w 0xd8c18647ef82ee 0x1fce05182d68fe3 0x1fd60f48543041d 0x14f43fbc1e90419) (w 0x1fee2a8821e8ff3 0x14c239cc60d0e71 0x13dc30b83d70a9e 0x1ffe06382f88ffb)) (q (w 0xf2a3a2c1670e89 0x145428c8407003a 0x20063f181cd0446 0x200e18d82bd0e7d) (w 0x8fa402c3c10a31 0xba2403c27b031e 0x9921abc1e506ae 0x77c292480980b2)))))) (q (q (q (q (q (w 0x203618b838c9017 0xbd20d1c1a30425 0x36c10e480f83e2 0x204602c811e81b7) (w 0xbd2409c0c705ed 0x9c10948158686 0x20660ef820c902f 0x141a40dc0c708ad)) (q (w 0x5441c7481d89de 0x1bc630186f0903f 0xbe240fc319103d 0xd0c17b48218196) (w 0x20962a685149047 0xe52413c1cb05b9 0x30404a482982aa 0x20b609e81029057))) (q (q (w 0x182417c28f0729 0xcdc16e466f8cde 0x20ce2ca85c69063 0x20d6156829d00d1) (w 0xbaa41bc3d30a49 0x207241cc0b50c1e 0x6a43bd483b875e 0x2cc0588726907b)) (q (w 0x209e2fb8826907f 0x1122420c5e705e9 0xb6a220c4410bca 0x17e417044498672) (w 0x1fc631687f09087 0xbe417b82810ee5 0x211621684428ee7 0xb4a423c2bb05d9)))) (q (q (q (w 0xb8a424c2bd062a 0x27c169484b8662 0x18442d2852a909b 0x19a63598668909f) (w 0x2428c0430449 0x47a429c6b50cb2 0x89242ac05502d6 0x104112485785e2)) (q (w 0x169c2964859856e 0x216e2ef85e303ee 0xe9a42ec61b0be5 0xec3f5485f856a) (w 0x12bc1f984a88077 0x12be2ac85128953 0x147628e85e30a2d 0x192e32685e70c95))) (q (q (w 0x392326c03d010d 0xe0403447eb818e 0xacc3b6486186fe 0x218e15d82d08edb) (w 0x1c1436748658342 0x152c29f86d48e0b 0xdac03446d58e0a 0x10041f2470586da)) (q (w 0x11fc2284867880a 0x165431b48698902 0x15ac1fc486b8686 0x17242e5886d8816) (w 0x21c60fa82f490df 0x1e5a439c0bf01b9 0x21d617b82f50186 0x145e0e384f70a2d))))) (q (q (q (q (w 0x1a7243bc2bb0e65 0x4142564879814e 0x21ee1a183a4895b 0x1bb243ec58f0b8d) (w 0x1ce2376c6010c06 0x17f4378487f8576 0x113e22785248de3 0x37a339c6ad0ce5)) (q (w 0x2bc0704881804e 0x185c1eb84589107 0x221e0ef82e8910b 0x114e22985eb08b1) (w 0x11662c681c70a39 0x18433686b50d01 0x1a0644182ea8cdb 0x171a0c8c1910be5))) (q (q (w 0xc2a441c4010816 0xcd4444c62d046e 0x223602180e69117 0x114a40bc81701cd) (w 0x11fc324488f818e 0x33417b48918906 0x11bc36048938c36 0x1064271489588c2)) (q (w 0x432e867e912f 0x10dc04a40ef81de 0xc2a05ec0bd086f 0x8d4185465d8c5a) (w 0xac414f80688cff 0x226e2ec82d49133 0x6d432c86b50d05 0x176428441b58002)))) (q (q (q (w 0x1a0e27d81948cb3 0x1dd235ac0a305a5 0xebc28640818102 0x22760f4820e8eeb) (w 0x19e232dc65b0001 0x1823e3c0010f8e 0xf5c29546738ce6 0x13bc291489f8c2e)) (q (w 0x1cee13d873a9143 0x1f92451c5f905bd 0x155442d47e58bea 0x1cde2fb873690b7) (w 0x1ef23c8c55b0f21 0x14e43e447bd8586 0x145e2a885168f93 0x1caa42cc55f10b1))) (q (q (w 0xc7c085472b8a7a 0x198633080008217 0x182000c6630001 0x19d403046638ce2) (w 0xfc634f83f080c3 0x196a215c6a10855 0x1acc34b465b8d6e 0x19d635986868ce3)) (q (w 0x1982343c6ad0d55 0x1a9400046618d5a 0x18635280608003 0x19aa1f8c6a507e1) (w 0x1a4c33e466b8d26 0x1a4e19a87ba8cfb 0x2234bc58907f1 0x17a4299469f81fa))))))) (q (q (q (q (q (q (w 0xaec175452f8a5e 0x17842f784448a67 0x1a962fa851a8d43 0xc32355c4f30bb9) (w 0x197a34fc62f0d3e 0x1c6a356c2bf0582 0x13e42f946b38bea 0x185c1ed46b78bea)) (q (w 0x1af238dc45308aa 0x1b023ddc47308e2 0x1af2452c46508ea 0xc323a5c8a50e96) (w 0x19741fc48a58bc2 0x8d4101465d846a 0xbdc2f386190616 0xa9c1cf48a785e6))) (q (q (w 0x20d406188a69153 0xcb4454839f053a 0xf4034429d86c6 0xf4154821c914f) (w 0xbd4061837500d2 0x7c40ca85e905f2 0x1e82455c235036e 0xcd43a042a98552)) (q (w 0x17842f784428e83 0x22be30482e8915b 0x146428a84070795 0x2036147880c9163) (w 0x8ba459c5f108a1 0x15a4000c0010d16 0x1a2e31282fe845f 0x12e148804b0499)))) (q (q (q (w 0x93611684f50311 0x7a429e84ef0a49 0x181c25948b58c1a 0x181e1d7850a8967) (w 0xb8245bc2810405 0xd2c25948b9832e 0xd5433144b38c46 0x68416b48bb86a6)) (q (w 0x207e1a5881e917b 0x83427681df0a59 0xeec25748bf8a12 0xd7e1af8638895f) (w 0x1f3a460c4fb0011 0xd2c31c48c386da 0x231e2ca852c918b 0xd7e31184b706bd))) (q (q (w 0x232609381290c71 0xe3205dc7c70175 0x8323e3c28d068e 0x13d429248cb8512) (w 0x233e017820e919b 0x842406c34b1019 0x1cba007c20d001e 0x66c28442118632)) (q (w 0x1b7e30186de8e5f 0xb6a468c2910425 0x17dc16f48d3832e 0x235e0e886dc91ab) (w 0x1c6246cc5f70e29 0x1b2a46dc7130c9e 0x146a46ec6dd067a 0x55c331451b89f6))))) (q (q (q (q (w 0x68e01481a282af 0xe8a46fc5a50e2d 0x1eba461c3a91186 0x13cc39747af8c2e) (w 0x1ea61b787a88e5f 0x1a9a37fc4750dfd 0xb0c39c43f187e2 0x17dc0e888308d4f)) (q (w 0x13fc0fe852c9063 0x238e2a988e18c32 0xa3614683530719 0x23962d086270c89) (w 0xc021abc2c306ad 0x9b410641238246 0x10a42ee427384e6 0xb2435544298596))) (q (q (w 0xd24091838e8d57 0xd262d185c68247 0x1cda473c4f10e51 0x15942ee48e989ee) (w 0x23ae0ea80088acb 0xea2476c2830401 0xe92477c2af066e 0x1d9a478c2af0676)) (q (w 0x130c3a447678bc6 0xef43b3851891e7 0x17e442548f58bea 0xac420b887c91ef) (w 0xb14163865a90fb 0x186c063875291f3 0x239e2c088e691f7 0xbd417b81ff0fb5)))) (q (q (q (w 0x175431b48fd8e0a 0x27c18e82d291ff 0x1a8420288ac9203 0x22b620c83ec8d43) (w 0x2052481c1a90a15 0x226c481490583be 0xeac1f3489b8352 0x241e0e1884a9207)) (q (w 0x242615d835105d5 0x8ea15bc2b70fad 0x3d418647d7831e 0x242c33f80089217) (w 0x1f5e13d87d68cff 0x1984095867b0171 0xe3a485c2ed05d2 0xcbc07f490d829e))) (q (q (w 0x1c6a487c3110616 0x14c2488c0af0962 0x117c379491389ee 0x226e051889a8de7) (w 0xe4a48ac2b30751 0xf4c290491782b2 0x246e1df84449233 0x2476222801d01c5)) (q (w 0x240a48fc0af08a5 0x1a6a481c50b004e 0x10b421f49218c42 0x248630f8920887f) (w 0x248e2f885e91035 0xb82492c0150155 0x15c411f492783a2 0x111a494c26504ba)))))) (q (q (q (q (q (w 0x20c1f3492b8756 0x226e1d7889a87cf 0xb5a496c65905a1 0x18243bb492f813e) (w 0x23e4176493186a2 0x24d647c866e9267 0x172c0e983ff0795 0xabc2c685130a2a)) (q (w 0x7940f08726926f 0x24ee15585c29273 0x19123d9c5f50f65 0x23ea49ec4c30c9e) (w 0x10241e5493f87ae 0x145413280210bea 0x13dc2c681c70a2e 0x1ff4476889e9283))) (q (q (w 0x103402e494389ee 0x14b2206c119022a 0x87a4a2c59f09fa 0x13f444f4947856a) (w 0x153447449498b3e 0xb442ec850a91d3 0x253604c82d29297 0xbd24a7c5d90e65)) (q (w 0x254e0fc89518c32 0xada33ac6750cc5 0x89407380e30266 0x4cc071495583f2) (w 0x30c072495781ce 0x157c0ef822092b3 0x23ce1eb88f292b7 0xede4298695076d)))) (q (q (q (w 0x38a34ac61911f9 0x30c17d48fd817e 0xacc150870500d2 0xbee0ef821c8567) (w 0x1cf24aec61f0bb9 0x25c16a495f864e 0xc024b0c1a90582 0x70416e4963863e)) (q (w 0xa040ca42dd8bee 0x18bc1fc496584fa 0x25a60dd800892cf 0xc8c37e496b839a) (w 0x87c03e822292db 0xc00381da80fb 0x226e2a4889a92df 0xbe21e7c01d079d))) (q (q (w 0x167c29a497183fa 0x4e4067497389fa 0x614133872692eb 0xe2e0ad838b05fe) (w 0x89a4bbc041044d 0x32417b49798086 0x25f619e82da92f7 0x14ba11dc27d0475)) (q (w 0xccc16f497f8b2a 0x260e0e682269303 0x18141a985990c6d 0x25d60488974930b) (w 0x261e373831b0db9 0xf324c4c1c5044d 0x262e2228443080a 0x2636252849d07f1))))) (q (q (q (q (w 0x10c44c7c72305c1 0x18ac1bc86469323 0xbe409f82f49327 0xeb41d8868c932b) (w 0x14ec2778836932f 0xcd407a811c906f 0x10d4065845a9333 0x7d41ba82f488b7)) (q (w 0x1f402382229337 0x1c144498068933b 0x194023876e9127 0x11c00d821e808f) (w 0x11e3b781f50542 0xea489c5511225 0x186c4ba403b8aba 0x26861b182f4933f))) (q (q (w 0x268e0fc86191225 0x26962f485df0a29 0xfdc34f823b061d 0x3f607e80070006) (w 0x21c207811101fd 0x9441278253061a 0x14c00180230036 0x13bc29d850880a7)) (q (w 0x8ee1a286a68223 0xc3a127c3bd0889 0x1ec0244251846e 0x1a7e4ab80d084a7) (w 0x22c2353c1c905c1 0x181a4d3c5df0bd2 0xc2a303c4ef0a76 0xa449a49a98466)))) (q (q (q (w 0x63c1014935805a 0xd1c0ad86629357 0x221a3c38d072a 0xa142be49ad81ea) (w 0x179c2f489af84fa 0x259e31689669363 0x116a4a4c5531291 0x186c410445b8c36)) (q (w 0x20ae21a882a9043 0x2092257c58b095d 0x186c40d482589ee 0x24f6309893c9037) (w 0x3f229dc53b1075 0xb2412640fd8c5e 0x20ee15e8900849b 0x2002480c54f1285))) (q (q (w 0x163c34b403b8076 0x20062fa82e08d2f 0x249a33fc3350cfd 0x15344a049438bf2) (w 0x26ce2fc84429283 0x1f324aac55512a9 0xaac4a047cd8c36 0x26d61de87669283)) (q (w 0x167c2be49b78f66 0x4724dcc2370b12 0x77c46349bb81ee 0x24263048908918f) (w 0x224dec7bf0e71 0x27060de89bf839e 0x1a620aec66d02b9 0xfe2335c0310cd6)))))))) (q (q (q (q (q (q (q (w 0x270e2c5866d8b0e 0x27160d381990cbd 0xbd40ca827d0705 0x3dc18649c7932a) (w 0x9724e5c62f1393 0x161c28a425d8466 0x2736316830e8a2b 0xb5a4e7c0610d5d)) (q (w 0x1a5c13149d1835e 0x172420185c293a7 0x3dc31787a48807 0x29435647a5866a) (w 0x1ab61fa8756814b 0x15f23abc35b115d 0xe144b2828504b6 0x2734316813b0d26))) (q (q (w 0xfe41b387a70a02 0x1e9419a805900aa 0xaec41c425b846a 0x273425283f8915f) (w 0x8d43d283350236 0x259644c89d28237 0xc3c09d825b0f4a 0x273611a83350616)) (q (w 0x8d412d808113a5 0x27324eac3350f4a 0x96c4ea811b060e 0x16411a89d28237) (w 0xcd43d2811b0cba 0x46c18480f31132 0x197208dc235066a 0x1e9419a805904b6)))) (q (q (q (w 0xc1e41e86ee84b7 0x3cc18480810229 0x8d412d82631132 0x96e3d28697066a) (w 0x19762ec85cf05d1 0xb9e17785d105cd 0x1a2177c2891031 0x1d5a3d2c9951336)) (q (w 0x22c17647578586 0x27360d4820e932b 0x164a4e9c1e90ead 0x70c16d49d58482) (w 0x27660f482e693af 0x212a459c8b30a69 0x198a0e8c5f703a2 0x8424edc0310cd2))) (q (q (w 0x186c40949dd868a 0x278605f82f893bf 0x224f1c18f0401 0x7040ea89e58862) (w 0x19d633a81ee93cf 0xe7a052c0a505ad 0x267c17949e982da 0x17e4171499f85ea)) (q (w 0x24e649c82ec93d7 0x1c9a4f6c33d05bd 0x28433249ef8306 0xc9c34e49f1812e) (w 0x27d6053884893e7 0x27de18b83450719 0x27e61a58315071d 0x1c344c6c98d0d95))))) (q (q (q (q (w 0x27f61de844093f7 0x1c5c36e84fd1371 0x163436e49ff8c5a 0x280e1fb89fa9403) (w 0x28162a9841907c9 0x26e2503c0a305a9 0x17ca4dcc4fd0c5a 0xec4ce44898912)) (q (w 0xee2a884f712d6 0x1fea4cec01d0799 0x25b43654a0992d6 0x74c1e3851c92db) (w 0x1e4c37e43c78b22 0x13dc2c687b28b23 0x282e21686b28b1b 0x1cd22bdc57b0329))) (q (q (w 0x14b239ac1c709ee 0x62c1004a0d8b4a 0x1c5444d870c941f 0x28462fe87189137) (w 0xc5437b87a30be5 0x285623987129427 0x1c52427c553109d 0x1112399c5d10e66)) (q (w 0x23cc3884a17885a 0x17fc2fd870d0e2e 0x180438848f38c02 0x1c1c23788f29433) (w 0x23ce50a8a1108ea 0x21ba49ec5a51279 0x17ca50ac2b9083a 0xf0c1fc4a1b89f6)))) (q (q (q (w 0x287621a85f28787 0xbd250fc3c30a31 0x17fc38b4a2186de 0x289618a86f69447) (w 0x17842f78a130df9 0xc543644a138bda 0x289437e4a278646 0x15542d2852e944b)) (q (w 0x11bc37f45a587b2 0x28a642a86928dff 0x6a41d785490a15 0x173c38687150e0e) (w 0x173e01f80688a93 0x39a0a7c14f0715 0x1adc1e1438b8066 0x1e360f8878c8d6f))) (q (q (w 0x14c2430c86110e9 0xcd4514487583fa 0x2142e1462b8c56 0x19bc14a8346810b) (w 0x17342e887c70246 0xd1e15b871e8247 0x38407380c5114d 0x24ee2aa893a914f)) (q (w 0x262a514c0c70f31 0x1a200ec445003a 0x1a92515c17702ca 0x172a0e9c3c903a6) (w 0x22441e146a58572 0x22462fa84450886 0x1e1a516c1f90565 0xf2422247878186)))))) (q (q (q (q (q (w 0x28c60fc82f2945f 0x1b0a519c03d0e09 0x17d45174a3591e6 0x18fc3208890945f) (w 0x31c22a85f30c4e 0x1bbc21685f509ee 0x28d430185fb1422 0x37a31fca190e1a)) (q (w 0x1a4c019864182d6 0x25b42c883790cfe 0x17ec019ca13144a 0x28640638a110bfa) (w 0x2804412467f946a 0x1744168873f032e 0x1bdc3a086929123 0x197c32d88990246))) (q (q (w 0x66450086dd0d96 0x26c168873f032e 0x132c16980a9014e 0x22442f085e508aa) (w 0x284406385d10bf6 0x286451a867f0e26 0x1bf430186ef0c7e 0x22244fd862a8137)) (q (w 0x25b4512859106f2 0x1ccc18983230dde 0x26c51a8a110c06 0xf5c491884e8247) (w 0x28d421d85491422 0x1bbc0918a190136 0xcc37541238c06 0x1bec06381a905a2)))) (q (q (q (w 0x26c09186f90dd6 0x18042fe85d10bf6 0xce51a8a110c06 0x31c3b285ef1279) (w 0x1bbc5088a190986 0xce3018a350066 0x18042fd88130e21 0x2844019836f146a)) (q (w 0x1b7419d86ca8067 0x180c01986ee8137 0x48e046814e8067 0x155c3c281970f95) (w 0x2474004414f8086 0xf41a3433b818e 0x17ec51880c310c2 0x1b0401986d31422))) (q (q (w 0x16921a3c8f30c02 0xd1c1bc86f5029e 0x23cc3608a110df2 0x180401986d303f2) (w 0x17ec36981f91442 0x53e0198a110c02 0x28d2019c0330dad 0x7e40a785fb0ffe)) (q (w 0xce30186ef0066 0x288a0a7c0f50129 0x13fc43a40338066 0x13fc0dc89c6868f) (w 0x7244c5454983f2 0xb5a2d2c5f905c2 0xd2c18045d18646 0x18ae31182bd062a))))) (q (q (q (q (w 0x12231fc1a10f95 0x18c09a80dd0036 0x19de42986768cff 0x1b62360ca250dcd) (w 0x1bae3ce86e1062e 0x25c237cc7930dcd 0xa3c10647338c32 0x1e4e0aa882e8ecb)) (q (w 0x2432052c0a505a1 0xb044a6479d86aa 0x2964e280a49027 0x213e0a481530cc5) (w 0xe3c429c2951175 0xe32427c84f072a 0x155c1128289102a 0x20560fc86190086))) (q (q (w 0x1b5c37b880d0db9 0x21d633f82e090c3 0xe32444c1c111d5 0x1b12448c321051e) (w 0xc943c946c58646 0xe3c05288528f27 0x55419188131052 0x1be037815c90a7)) (q (w 0xa341aa88bb8426 0xa3c44881a1105e 0xa540ae48eb8642 0x26aa479c38d071e) (w 0x243618582f504f6 0x22de17c88b705ed 0x148a462c6231189 0xbca319c5d30c66)))) (q (q (q (w 0xd2c37b47978f2e 0x190601e8640923b 0xc044fc81230719 0xc5415e834b0c46) (w 0xc5416982d10026 0x57c0344123857a 0x248e01b864101ba 0xb8249ec5f9131d)) (q (w 0x25c60e5894d8bee 0x7144c7c1f50439 0x248e01b89230536 0x26ae18c83150d8d) (w 0x1bda4e2c82f0dad 0x259c3c749c78f96 0x271e0d489c69423 0x2202509c6d70e2a))) (q (q (w 0x1c42440c213028e 0x17d41274a1988c6 0x2886192882e849f 0x26da1dbc3fb076d) (w 0x1ec3b943fb8ab2 0x31c03dc0e301c2 0x288e50c89b78c36 0x28c61de855907c9)) (q (w 0x292427c28d109d 0x296191884f1026 0x142a409ca230e25 0x214c373494f929e) (w 0x28d64c086ca90a7 0xcc436e4a378bf2 0x10e624684388663 0x28e62af841d07d5))))))) (q (q (q (q (q (q (w 0x1e162a8896b0f09 0x25ae0fc861905f1 0x6e40e589e51315 0x10c01b85f905c2) (w 0x28ec47e893c9477 0xafc1608924947b 0x1112492c2d105ae 0x53a51fc98b0046)) (q (w 0x7a43b2414f886a 0x19cc14a800e8ecb 0x19e433d88f9001f 0x1efc2cc84b70172) (w 0x1ce44ec871d058e 0x222417144b783d2 0x15041a884b69483 0x1a44343859a896f))) (q (q (w 0x1a461da850a8d0f 0x1b74521c3170ded 0x19ec007865a948b 0x4b42cc80b90cf2) (w 0x276438e82c5058e 0xd440f48739137a 0x276432e844e801f 0x4b60f48541137a)) (q (w 0x14c4295818b11d9 0xe1609a8384889f 0x53a38ec54b0e0d 0x841e6414f8182) (w 0xa3c192838c91db 0xa540a98392937b 0x291e0f4883693b3 0x1d841d983f10b09)))) (q (q (q (w 0x165445943f18f92 0x17543df86370962 0x185c17382eb03be 0xf5c4428585815e) (w 0x17dc0a78a40910b 0x142c2b189969167 0xb1416386590c6e 0x1c32162c5d50bb2)) (q (w 0x6ac348465988d2 0x1a4647f82e88357 0x228247fc26904da 0xf4448f48a183d2) (w 0x7a42a085270e86 0x3d412883f8923f 0x259c39683f8932f 0x3142294a418012))) (q (q (w 0x292e09d80fe9493 0xef4526c4710e0d 0x2aa527c5f5088a 0x2404581e10016) (w 0x53c08d89091262 0x6a4431877b0d82 0x10ec06986dd0e2a 0x1b2c1a88891059a)) (q (w 0xb343778a4f10a6 0x204c32c86d7085a 0xd4409684b68017 0x2e0058a188237) (w 0x12de069811b0e2d 0x1bda360c3331165 0x23a44304853901a 0x161225bc4b70d82))))) (q (q (q (q (w 0x1c5c2c2c78307ae 0xd4419989eb147e 0x27aa360c42d0bf2 0x262c430833d039e) (w 0xd4436087170b0a 0x10b42fc80d30236 0xcf637386cb096e 0xe4c38a82090589)) (q (w 0x1b7447482e705d6 0x2bc383854b1442 0x11fc228845507ae 0x1ab420283f908ee) (w 0x17e430b8443088a 0x4140aa86e70e2e 0x1bbc1a8811b067a 0x2c409842d01a6))) (q (q (w 0x2e50c86d70cb2 0x46e1858a4b061d 0x18e2005c00b0df9 0x4b400742099222) (w 0xe4a007c3510a82 0x4b614781a51102 0x972005c00b0e25 0x10c38d425d8536)) (q (w 0xb1621a80c101c6 0x98a187c1c71349 0x4c393433d846e 0x22c0ad82690306) (w 0x1e741c7838d10c6 0xd4416989311212 0x28ec073415b8576 0xb840e585a488ef)))) (q (q (q (w 0x169609b84ce896f 0x1ab649e8431096d 0x18f42d28a030239 0x242405780df0e36) (w 0x71402b8025077e 0x96c0a78009006e 0xc8c4b68591144a 0x56c216843b0626)) (q (w 0x1964409800b0dde 0x24f2012ca190dce 0x44c255847f058a 0x110c23b84051146) (w 0x44e2fc842d088a 0x228a0a7c5f91321 0x44c50c415b8626 0x2e32c800b004a))) (q (q (w 0x218a012c6650855 0x2c37e4113835e 0x9b4464815c8017 0x1c4a215c38f00e6) (w 0x9a44f7400b8016 0xe341c7877700e6 0x11de0cb884a84d3 0x1f942d2c9e70889)) (q (w 0x75416d463d877a 0x14cc04582688d83 0x2c38c42698026 0x1c9e21285dc8017) (w 0x1d02235c46b0d85 0x11aa158c6930562 0x152c109446b8016 0x186438b4693805e)))))) (q (q (q (q (q (w 0x7ce0f987168e83 0x1dde365833305b5 0x11ae318838908d5 0x1eb2010c0210795) (w 0x231c31b479d8382 0x11ac38947ad8eae 0xb7c2ef82f688d7 0xcc437b4813817e)) (q (w 0xbe41e8880a90c3 0x202e30d80c7111e 0xf743b1c55f0ec5 0xe4614983909103) (w 0xf7438380430ec5 0x54c1c848b38a3e 0x22cc2354391864a 0x24462bf87c8918f))) (q (q (w 0x173a4b6c1ff0705 0x1d1407080e70186 0x3940fa87449323 0x279e01e80e6934b) (w 0xadc3a280c501c9 0x10c111822704ea 0x5bc07342238abe 0x38c06383dc93df)) (q (w 0x87a51dc0430ec6 0x25dc0344a4b83e2 0x2524bbc55f056e 0x62064c0c901e2) (w 0x6602681b10056 0xae063845f0e21 0xa341c7812911e5 0x3c60928268809b)))) (q (q (q (w 0x117e4cb862d07f1 0xfe24cbc49b0946 0x4624e4c9671392 0x197a4cbc0f5132e) (w 0x5340ab4a4f8112 0x4a6094815c829b 0x1fe20abc1cf1095 0x1ad2425c28f034a)) (q (w 0x186c3ff4a518576 0x294e02686388fff 0xcd44e484a31021 0x23ac0b786dd1116) (w 0xd0c36584d30d86 0x23ae02189ee9023 0x218a4f7c33105b5 0x24241c7869d01e2))) (q (q (w 0x24260a9839481e3 0x98a52ac2c105a5 0x9ec4f1426380ea 0x23b620488ec93c7) (w 0xd1a501c43b1405 0x18543cf43478c32 0x1e762fb879c8f3f 0x1632299c0330a65)) (q (w 0x153439a458d8a9a 0x117e19a845e8e6b 0x28e241bc60b106d 0xcc42340418082) (w 0x28b630c8a2c908f 0x228251cc60f148d 0x1734319453d8a7a 0x18ce19a89968b9b))))) (q (q (q (q (w 0x152219dc42d0675 0x4fc33f45498c32 0x18f62fa863c8cff 0x21d225bc5f9096d) (w 0xec400c4875827e 0x221630488848033 0x28a2029c06300a5 0x183429e48a18c36)) (q (w 0x1ab62fc86ac8a7b 0x623bac5450ee9 0x183448f4019813a 0x14e1f98052813b) (w 0x4a2134c2cf04d1 0x4a61c7838d00e6 0x49446485d505d5 0x10e248fc15d059f))) (q (q (w 0x64c28140938126 0x31c36141938af2 0x15a43e044398e22 0xc2281c6370b36) (w 0x2884303821302a6 0x13bc0d581a5051e 0x204c4e040318a82 0x181c383457985b6)) (q (w 0xdd416d8991032e 0x265e36e83310af2 0x1aac0cd842707e1 0x10a431b865f0b2e) (w 0xc44cb86f70696 0x213c27786690356 0x17f42a0846b0e2a 0xcc446983f08337)))) (q (q (q (w 0x1c5442786690062 0x188c30f86210dee 0xccc36540318336 0x177c2f0890c8337) (w 0xd0c0cd86cb1302 0x147c23584d314a6 0x109e01885fd040e 0x134c213891d14a5)) (q (w 0x109e01885fd08d6 0xdd430389910e0d 0xb6c214c90d032e 0x260419986218bbe) (w 0x188c38a86cb0dee 0x11ac01884270c3a 0xc62fe82070a3e 0x277c213c4610e21))) (q (q (w 0x26f4355c3430cd3 0x234c49386dc91a7 0x28d2469c0310bee 0x22ec417490d8bee) (w 0xb8436d8197051e 0xd541a586c913da 0x134c4868a53051a 0x1b262fb85fd08d6)) (q (w 0x1b6e36589810ded 0x17dc46986c90c46 0x1c52018c5410062 0x1bdc36e81d1132e) (w 0x17f42358319064a 0x177c2f0842883a3 0x1b2c38a898105b6 0xc4c28f85fd08d6))))))))) (q (q (q (q (q (q (q (q (w 0x1b2618988d48853 0xfc440584b90e21 0x18e40cb85970962 0x203427782db0c6e) (w 0x10a437b87150696 0x7443648313040e 0x26021f8c5fd0a82 0x1b2c37b87150c42)) (q (w 0x1b241f8861d0c46 0x81c018831303a2 0xc628f85fd08d6 0x17f44db846d118d) (w 0xc636180310dae 0x2fc064896d05f1 0x241410641d19026 0xfc60d2828f137a))) (q (q (w 0x374182857f04c5 0x1c1c05f80950eea 0x6f40e789910012 0x1d1403489ef032e) (w 0xddc1ba85e51132 0x1b74198857905be 0x98e30c854707e2 0x241f8c1d505c1)) (q (w 0xbdc17a80bf03fa 0x23a436e89bd0686 0x197a214c6190bee 0x176416482cb0356) (w 0x52403086af0a06 0x1f1c4ec838f109e 0x1bdc1a586230632 0x10a438a854704c6)))) (q (q (q (w 0x6ae38b85fd08d6 0x374131c4610871 0x5bc1478213004e 0x151c2fe846b0d96) (w 0x96c31989be8597 0x1c540cb82cb0dba 0x260419985f705b6 0x17f423586cb02de)) (q (w 0x17940e880088597 0x27b44be81bd039e 0x203452986dd0626 0xb2c37b834b0c46) (w 0x1c5c30c81ab0d96 0x11ac26986310712 0x1e920d5c6c30bfa 0x18640fc8955007a))) (q (q (w 0x10c01b898a83a3 0x129424e845e8597 0x8c4160895c8667 0x7bc34286890cb6) (w 0x61e019826f030e 0x156401c83c11159 0x277c4a988808073 0x8c00441ef8086)) (q (w 0x209428983470047 0x392118c4f70a9a 0x1d14034803d10ae 0x9be1bb8375056e) (w 0x256214ac2951211 0x157447a434782ce 0x10a627c85148783 0x1b7225cc8ed0881))))) (q (q (q (q (w 0x8243de45039382 0x10c44c542098c46 0x15e630487ac8a2b 0x17ca2cbc62f0785) (w 0x162c28946198c5e 0x1a1616188388c43 0x23d2344c5f11365 0xf9403f80450036)) (q (w 0xfe2364c3bd07d2 0x7ac41f43b98772 0x7ae17482eb03da 0x6ac38b89530dad) (w 0x1c3437783430062 0x6bc4a5474586a2 0x1e9638386e7075e 0x1c1a3d6c1a9129d))) (q (q (w 0x24943d647c788da 0x6aa3d6c1a9014a 0x11ac35f41ab8062 0x17f431883890016) (w 0x202e4ef871088d7 0xd4437786ab0d85 0x254a409c70d0d57 0x1b5c38b855504de)) (q (w 0x213e37381ab0062 0x1b5c0f7855f04dd 0x213c2368707014a 0x2442d86a683df) (w 0x152406180bf0706 0x1c5c36b896b12a6 0x18c41c481ab0062 0x27d437b426f8dce)))) (q (q (q (w 0x1b0c23581ef04de 0x1b5c0e8871683df 0x1b9c36180310356 0x226419e83f884df) (w 0x3dc07984a30d2e 0x2402b8115023e 0x5bc19a825b0c66 0xcf644886cb0dba)) (q (w 0x1b740ee855f0f49 0xf4326805500a2 0xdd41bb8069083e 0x1b5c0b782cd0cd2) (w 0x1c5c40a870680a3 0xa2402885390a8a 0x372028c6d7071a 0x2438380370056))) (q (q (w 0x96c31981d11476 0x1b5c0b780510df2 0x9bc166833d0d96 0x7bc361881308d6) (w 0x18dc1ec897e8057 0x26dc47581f90aaa 0x1b2c36b87170c46 0x1b9c0d580310dee)) (q (w 0x18da018c5fd08d6 0xe3437b86230856 0xe240158031144a 0x17f4409846b09a6) (w 0xae38a81ef0d86 0xc629d82450c0d 0x1742028c55f0b91 0x221421341d1814e)))))) (q (q (q (q (q (w 0x18ec30f859a83bb 0x1abc0ee84b10c72 0x11b40a4870700c2 0x1c5c4ec828d071e) (w 0x7be2fe86ef001e 0x1a5c44c840904c9 0x17c4502844f07f2 0x16141eb84bd098a)) (q (w 0x11843888617110a 0x27fc23687070aa6 0x7bc18983190dee 0x1bbc36e800f0e2e) (w 0x7be2fe8207137a 0xa341c782cf11e5 0x17f400742458bfa 0xc6619e89c684df))) (q (q (w 0x84c1c987c5123d 0x17f40d2828f04e6 0x12c40ee433d8a8e 0x79434341dd8e2e) (w 0x187c31182e90652 0xcf40ee86390f7e 0xc6413784d3048a 0x7762fe846d0e0e)) (q (w 0x4b40f2c9ff07f1 0x225c057849b0946 0x188c25882eb0dee 0x77431b863b0baa) (w 0x1b2c0b7846d0e0e 0x151c0f786ef04de 0x4b6361846b0bfa 0x1c820eec02b0ddd)))) (q (q (q (w 0x10c11182c50f36 0xc438388b30abe 0x23e42ee40318512 0x1f0c25d83b5084a) (w 0xc42cd83ef09e2 0x134c2fe86390962 0xecc2c185068063 0x18da0f7c5d31242)) (q (w 0x1a8c35781ef0062 0x52433980610cde 0xe341c786e70516 0x17f4192839101e2) (w 0x52447f82968063 0x17f41c6838f02a6 0x7be19186e680c3 0x1b74030831313ae))) (q (q (w 0x109a018c6d70062 0x1c1c021876307ae 0x14e42a286d70e2e 0x23ac3e340318062) (w 0x18cc00440618d96 0xc403086d68447 0xac09686c308d6 0x1c3438a81dd1026)) (q (w 0x89405f89a48057 0xd1c3c682b70012 0x1f1c2ad80390086 0xc6361802b08d6) (w 0x1bbc07889710dcd 0x1aac2fe802b0062 0x150405481868063 0x92416b85d90bb6))))) (q (q (q (q (w 0x68439f88110416 0x1bc0ae86e700da 0x1bdc1a883550e8a 0xe54406828d071a) (w 0x1b5c147846b09a6 0x1d144de40398062 0x1b5c01c80a50dce 0xf1c11140398062)) (q (w 0x96c40889c90a6e 0x1bdc373888b066a 0xac1a1834b0e8a 0x11ac36186cb02de) (w 0x1b9c3ec82b080c3 0x187431181ab0dee 0x13452986ef0f7e 0x134c3658061048a))) (q (q (w 0xc436b85fd08d6 0xe436e802b1402 0x3c0d586ee809b 0x3e2fe88e90e2e) (w 0x3c37380a50099 0xc436b80390dba 0x1024010400f8056 0x17b425789668043)) (q (w 0xe648386dc8063 0x1364cc805908bd 0x46402c80551421 0x18b41284061823a) (w 0x1be0d087f280db 0x2a6164822d0f81 0x22c2078c5770fad 0x754171412d8bee)))) (q (q (q (w 0x61e06587b082bb 0x6ae36584a30e25 0x14220eec3450ddd 0x1cd438b420b8362) (w 0x105c02988088447 0x1a44e586971132 0xc34079830b0466 0x9160d7892c80a7)) (q (w 0x1702124c64f0e25 0x21a128c58b0ab2 0x14ec383426f8436 0xb1646c86e68563) (w 0x46218cc8af0ddd 0x1c1a194c11d00ee 0xc84363433d88ea 0x1b1436c4347864a))) (q (q (w 0x6bc0884347868e 0x12d4074812e8223 0xdd61e18620825f 0x1f603e87a1043d) (w 0x1c421c1c49d1375 0x162c2e543b3816a 0xf1e237870c876b 0x35e1c780d70a65)) (q (w 0x84a1f7c9cf0b39 0x14fc29244098352 0x2a20bc60107a6 0x33a212c1791456) (w 0x22243f2442b8266 0x12760d2869288d7 0x164a251c69f01c5 0x283225ac3f307ee))))))) (q (q (q (q (q (q (w 0x9c431b44bb8c22 0xe52138c35d05fe 0xb421aec155064a 0x13c615e81af0636) (w 0xd962f083651351 0x1722284c62d0be5 0x18b42cb4549883a 0x164e1ad82088b0b)) (q (w 0x25a22cbc32113a1 0xf061e0855d0fc6 0x18dc0458183045d 0xd6c3de87570f82) (w 0x20c1c2710026 0x18dc2b48185011a 0x9c400987c10602 0xba409580b88003))) (q (q (w 0x5dc1d440b985da 0xe840bb8366845f 0x17e41f8459b8752 0x17561b789de8ba3) (w 0x176e21a80c108ad 0x2a2f6c48b1059 0x10cc22887dd0992 0x31c071400b8066)) (q (w 0x25c52a461d8086 0x154c2cf85c2812f 0x188602b811e8c3f 0x18ce00380bf116d) (w 0xea41d1836d0ed9 0x78411681888c9f 0xaec3ec418989e6 0x8b601b898283c3)))) (q (q (q (w 0xea4279c2b906cd 0xab41b346698746 0xc2a339c3a90746 0x188c000468786c6) (w 0x60e31181828003 0x2272007c46f001d 0x1c4107469f805e 0x4941c746a3841a)) (q (w 0xad42ad85ca824b 0x1abe2c385c08d57 0x1c5a362c3430741 0x1c7c38b454d8a9a) (w 0xf6e28f83da8db3 0xf722d7c51f0b5d 0x13dc38b43dd8a3e 0x13f627e871689ef))) (q (q (w 0x1c5a295c52b0e2d 0x14b438b45318a62 0x14be29787168a5b 0x81229ac5350e2d) (w 0x147c10142058a3e 0x1c7e28f873a8407 0x1c5a2a9c5530e2d 0x147c2b0454f8a9e)) (q (w 0x155e2ab87168ac3 0x1c5a2a8c5510e2d 0x185c38b45558aaa 0x184630887168c2f) (w 0x1c5a0fcc1f90e2d 0x167c38b44ff89fe 0x16ae2d587168b3f 0x1c5a2d3c5a70e2d))))) (q (q (q (q (w 0x7f438b43d787ae 0x14a6294871683fb 0x1c5a0fbc1f70e2d 0x7ec38b41ff83fe) (w 0x1c863c1871683f7 0x1c5a39ac7fd0e2d 0x1f9438b473b8ff6 0x145e28b87168e8b)) (q (w 0x1c5a36ac51f0da9 0x22fc38b476390b6 0x1e3647087168f07 0x1c5a3d0c8e30e2d) (w 0x209438b46958d2a 0x1ec64a287168f4b 0x1c5a3dfc9490e2d 0x227c38b47c19202))) (q (q (w 0x1f164a087168f87 0x1c5a3ebc8e90e2d 0x244c38b47d992e6 0x1f363e687168fbb) (w 0x1c5a3d7c7af0e2d 0xec38b47e59372 0x16362c687168077 0x1c5a3fdca090e2d)) (q (w 0x1e2c38b47fd92d6 0x202649d87168f17 0x1c5a3a8c7510e2d 0x1ccc38b4811945a) (w 0x204e49f87168e67 0x1c5a227c44f0e2d 0x18f438b47858f0a 0x20564d187168c7b)))) (q (q (q (w 0x1c5a412c9530e2d 0x1f7c38b42318462 0x15e62bc87168fbf 0x1c5a25dc4bb0e2d) (w 0x187c38b446b88d6 0x1c5e4a887168c3f 0x18ca0c9c51f0325 0x15043b2451f8a3e)) (q (w 0x1d9619388bc8c67 0x1dd2416c3d51199 0x9d41004775834a 0x10b430b85f2909f) (w 0x8d412d811a90af 0x59441a411b800e 0x276a42dc6730b36 0x1fe44e6826b00e2))) (q (q (w 0xcc176887f0256 0x1fa2095c1e90576 0x1fa61d182750266 0x9a2440c0b50f79) (w 0x30c1794125824a 0x22161ce876d04d3 0xe9a44bc32713a1 0x28cc412489d8e0a)) (q (w 0xe841b58a2a913f 0xd9c18648ad9186 0x22ce30a8992861b 0x22de15e831d05a1) (w 0x187630e83db11f5 0x193245dca2b01c9 0x1e6c515807500fe 0x203c159836b0e0a)))))) (q (q (q (q (q (w 0xd441c7407583e2 0x19362aa852e8567 0x37a45ec8df0c89 0xf5c2ed40df807e) (w 0x231e0b287ce917f 0x30c07048ad915a 0x101420083ec919b 0x216438288248803)) (q (w 0x5dc34a440583f2 0x234e01e822690b3 0x279a13ac275141d 0x15544a348d982ee) (w 0x1dfa470c1b903e6 0x1d044d048e38ab2 0x23ae2af897891d3 0x218c169812505d5))) (q (q (w 0x462092c2bb0066 0xa1a194c3290f1e 0xba417f81df0452 0x227c36c42298586) (w 0x7d406d87708f1f 0x17e40ab40db9456 0x227e19b82de82af 0xf8445a48f38bf2)) (q (w 0x15e21f0c7610fea 0xcb442d457986b6 0x12941e284468feb 0x21421e2c5ef12ce) (w 0xf5c298485b856a 0xad41d248f58c2e 0x5d60ba87129203 0x1c4a329c6530e25)))) (q (q (q (w 0x5cc38946558caa 0x5be0b7871282e7 0x1c4a250c4a10e25 0x1054389449f893e) (w 0x135e26b8712882b 0x1c4a261c4c30e25 0x130438944bf897e 0x131e26387128983)) (q (w 0x1c4a262c4c50e25 0x136438944d589aa 0x106620c871289b3 0x1c4a20dc41b0e25) (w 0x1374389441f883e 0x136e26d871289bb 0x1c4a0bdc17b0e25 0x137c38944998932))) (q (q (w 0x126e24d871289bf 0x1c4a25ec4bd0e25 0x59c389416982d2 0x58e0b1871282cf) (w 0x1c4a0bec17d0e25 0x13ac389417982f2 0x1386270871289d7 0x1c4a272c4e50e25)) (q (w 0x138c38944e789ce 0x13a6274871289c7 0x1332254c4d30951 0x134c26744cd89a6) (w 0x10862698420899f 0x12aa253c4d3094d 0x134c0c044ab89a6 0x134e26986568303))))) (q (q (q (q (w 0x109222cc55b08b1 0xc84089442580ca 0x94620982508caf 0xdd2389c55f10b5) (w 0x6740c4437587e6 0xfce2a1869e8313 0x9c2093c127059d 0x182410442718c46)) (q (w 0x7ae30681ea8413 0x1722167c17b09d5 0x150e03487cf0b4e 0x1384275813702fa) (w 0xfa41ff83f88c1b 0x10642e543e987d6 0x184c26188e48d3f 0x139404184e090b7))) (q (q (w 0x24261eb8450920f 0x24362a784f70f65 0x244e20a849f09c1 0x50424c87cf10dd) (w 0x10640bd80e109d6 0x24760bd80e090df 0xf5c3df83b907c9 0xee248fc419097a)) (q (w 0x185c1eb87bf10d2 0x173c20d83ea9243 0xf92492c4c500d2 0x5f4274492787ae) (w 0x2bc3de441b8836 0x123424785f29277 0x121e2438488891b 0xe8c1d4836d1069)))) (q (q (q (w 0x123e26084e28913 0x1c12456c8ad1185 0x20841ec493f82fa 0x75a410c81503f2) (w 0x13aa4a0c003000e 0x62c1014945882a 0x1e603c85c48407 0x128e42287470945)) (q (w 0x127c4a3c49907f1 0x253e0a88a209293 0x1bb4261824911c9 0x24222fdc5fb0de2) (w 0x22f2376c617085a 0x167c35746f18c22 0x22f63a085f28d5f 0xf5c2288553123d))) (q (q (w 0x1aca472c42d0c2e 0x287a359c42f0932 0x150a484c5f50852 0x150e32a817d02d2) (w 0x13ac1f58867079d 0x154c1eb8543124e 0x59c247491f8832 0x7ec1fc85cf10d2)) (q (w 0x1cd43e083eb0776 0x1efc30b83d7124e 0x210a1ddc5530832 0x249e2fc848f947e) (w 0x254603485a30b85 0x254e01f870513bd 0x2556063817b01ca 0x1acc25787d507f1)))))))) (q (q (q (q (q (q (q (w 0x257627b85f5077a 0xf5c22981ff1249 0xeee1dd80c70e6a 0x1f944a0818d0045) (w 0x1f542c3862d0afa 0x63627b859f0852 0x3de31780f70651 0x19cc1d0817d06cd)) (q (w 0xadc2e44329865a 0x18be2af869e8c5b 0x13a2339c0650841 0xd4406b469f883e) (w 0x5a40be806881af 0x1f9644c85c68e6b 0x7a42a080b50e85 0x185c1eb8868924b))) (q (q (w 0x25a61ec852a9283 0x3ae07580ed0d19 0x1a36382817d0c9d 0x7aa4b5c39901cd) (w 0x240c109406b80d6 0x5a426284e883d7 0x206640c87d89207 0x1bc2469c8d300d1)) (q (w 0xd9c18546f1897e 0x144c1ff85c092db 0x5ce0b9806892e7 0x1e1229fc53f1231) (w 0x197a3c2c7fd017e 0x99c0c2814d0026 0xe3c3e58849012e 0xc5415e82ff071a)))) (q (q (q (w 0x5c00a82d6812f 0x19040648068802b 0x17dc1f84017817e 0x5361a282e88193) (w 0x6162aa81f90f61 0x1dca133c1f70f29 0xfc63f580c7084a 0x224a3b9c65511dd)) (q (w 0x1e5630d870510e2 0x1712051c0a30ef5 0x5bc27545298a52 0x28ac07347eb8832) (w 0xc3407c80688ffb 0x20fc338882c81f3 0x2ce05a80b30cc6 0x2860d380a10ef5))) (q (q (w 0x1d7205ac1f911d1 0x1954346430d8caa 0x19c432a83a08ce3 0xd440924671856a) (w 0x19540bd83a68d1b 0x20b63f686f68ebb 0x87a150c2a11455 0x20fe152855503ee)) (q (w 0x2402449c4190b81 0x106427548e98caa 0x13fc0f988f491df 0x5e40b380689203) (w 0x36c01e889c9233 0x20443c7497d843a 0xbee01e82fa8f1f 0x10e4408c4650e0d))))) (q (q (q (q (w 0x10c01e870505e6 0x22160698885043a 0x28ac46c87db01c1 0xf43ca870092ff) (w 0x7d44bf49818086 0xa8406d4885910a 0xbc43f7806881b7 0xe5c13442a18186)) (q (w 0x36c327897d0eda 0x221415042f1910a 0x2272150c2f103ea 0x36c442803d0432) (w 0x36c15080dd05e2 0xf438282f281b7 0x22ea10bc0db042e 0xa8605f82198ee2))) (q (q (w 0x10e2178c17b01cd 0x1c1c10c80d308ca 0x1db43cd44398abe 0x28ac3e989590012) (w 0x18741ee82a10ede 0xdb413442a18f1e 0x193e408871084d3 0x1c343c7861d0542)) (q (w 0xdbc38c42a18872 0x1c1420f84ea86df 0xa8621382a08873 0x86615080c70431) (w 0x85c05f801b0011 0x1c22150c0db0432 0x181c387476f9022 0x1dbc0cb84611302)))) (q (q (q (w 0x1d42f585df147e 0x36c15081bb0436 0x8640218217018e 0xdc4c440758f1e) (w 0x85e2fc86a681b7 0x6d210cc29b131d 0x6d620b883709ea 0x1ffc21a81f5002d)) (q (w 0x18ac0838848802f 0x9c4094410793f2 0x188c2fe81230c72 0x22091c2bd0696) (w 0x102c1fc412993c2 0x9c632086c68437 0x9c4019842501b9 0x266c034803d0f3e))) (q (q (w 0x186c06389df06ee 0x1ba43c8802a84e3 0x9c40828323068e 0x1a40fc803d0c3a) (w 0x1e7c4cd82f906ee 0x186c06380d313be 0x5c491800884e3 0x1b843758a27002f)) (q (w 0x186c063877d04e2 0x1c643cf86f684e3 0x9c441388a30056 0x9c618980c701a6) (w 0x1baa14dc9d70db9 0xc5c14d89ab002e 0x31c3be827105fa 0x1bf200bc3130c36)))))) (q (q (q (q (q (w 0x5e00b827180ea 0xa6e01e817901c9 0x1a40a183db111d 0xf43ff81f503f2) (w 0x1c4406380e50086 0x5c1c740e59016 0x202c0a3834304e2 0x1a6a00bc71101ca)) (q (w 0x279a072c0ed01d2 0x3c38640e982f2 0x9c620c84e281db 0x1d02150c7870e31) (w 0x80e17982f70406 0xaa179c1351199 0xb8217cc5f90bee 0xa8417c82f30406))) (q (q (w 0x80e061806701a6 0xa8629b85410975 0x23aa179c3d90a69 0xf9c1c542fd8556) (w 0x4e42484317877e 0x14042bd85f28273 0xdde4cf8780868f 0xbda1dfc32d1342)) (q (w 0x17ac218842d0856 0x195439a83a687cf 0xa040a185ce882f 0x11544ef87ff07e2) (w 0x23ec30d842d07b6 0xeac3b04425818e 0x13f4284442b8882 0x124624f83f8886b)))) (q (q (q (w 0x18ea25dc5571201 0x79c1a989850b9a 0x106427041e78b32 0xb0400a83b689c7) (w 0xb444a5892d057e 0xede500851c802b 0x139a27ac5a11165 0x195431745018e6a)) (q (w 0x14760b487ce8a13 0xe822bdc13300d1 0x14741d045998fd2 0xb4228ec6550746) (w 0x152c46745cd8626 0x18ae20c84e88c3b 0x18ee30185410e99 0x83a163c2c71329))) (q (q (w 0x14ca006c00d0026 0x190606e8013815e 0x40a015c46f0055 0xd3c17546c78006) (w 0xd3e2b3856485d7 0x1e2a2b2c24910b5 0x246a2b3c3bd0a9e 0xfc3fe46e18bf2)) (q (w 0x10c421680d0807f 0x1bae0fb88508dd3 0x15e235bc5850d6d 0x6b407745798c46) (w 0xd7c168808f08f2 0x1ef418080a90c72 0x188c18d82bb0066 0x1d043d082f2811f))))) (q (q (q (q (w 0x38a077c4ff03fa 0x10820d6c0e104a6 0x58c0b94085810a 0x5ce19686f682c7) (w 0x1bda129c09f112d 0x10b42c943019076 0xd96196836486bf 0x1b7223cc32d0db9)) (q (w 0x7e401d4593855e 0x2464274403b9042 0x106412484e08c73 0x1dbe0d583f88e9b) (w 0x1b72102c79b0409 0x13fc004477d838e 0x1e1e39b86dc8f03 0x93c4fe842f0435))) (q (q (w 0x6fe0df86dc8f1f 0x167c30b83d90a5d 0x13043e747918f62 0x19542a185cb09ce) (w 0xb3e20c82ce8f37 0x1c1c27b88f50e21 0x7a42a581df0a6e 0x1e8615c85c48f3f)) (q (w 0x1e7e2a3879f0e29 0xb8c20681c11359 0xb1439b8a4502ba 0x1c320aec3130dce) (w 0x118c4ae840d88c2 0x1cde0f485370f3e 0xb3c3cfc47f09d1 0x1dba3f4c4190a86)))) (q (q (q (w 0x1fbe365876f8936 0x1cde2a587370e0d 0xabe157832d0749 0x1cdc196c5470e29) (w 0x1ff621689268e6f 0x71e2ae81c712f1 0x18e2187c55b061d 0xc5409146398832)) (q (w 0x153c4024107820e 0x17e442b412383aa 0x153e43e86dc862b 0x15342c5c58b12e5) (w 0x6bc1908014900b 0x150a405c53908e2 0x17722a1c4190aa6 0x1c141d048118586))) (q (q (w 0x209e4f285f29043 0x1f0c0ef85950d21 0x14c61eb86170a62 0x3416386770159) (w 0x19de163890a815b 0x1242348c53d0e29 0xef43598a0b0faa 0x17d438387110ab2)) (q (w 0x1a4423a846f0e1a 0x1b0c49284730d86 0x27a40cb88ca8d23 0x1b9a224c3390892) (w 0x1c32162c2c505be 0x212638887071416 0x238a428c8891085 0x2144372877b032e))))))) (q (q (q (q (q (q (w 0x11a438787090e02 0x22c04484ed0a7a 0xf5434c867d0172 0x1a4406984710a4e) (w 0x118c31d85d90c06 0x2260f485410e86 0x1d4c045c6130e31 0x2bc1e884690e1a)) (q (w 0x7a42a087430a4e 0x22404e84b10c6a 0x22631d85d30c06 0x360d4800d0255) (w 0x1b72095c3d30a4d 0xf46425876108ee 0x14f438a8a310819 0x1c4409587070832))) (q (q (w 0x2240f485410c06 0x15642e5412b87ba 0x69c33b44778832 0x69e15d82d10d3a) (w 0x149e0bd87730db9 0x12c426186350e31 0x180c31d809d0ba6 0xb42044c0890256)) (q (w 0x27615d81a70332 0xfba095c7570e31 0x194c37e41998522 0x2bc48e86fc834f) (w 0x8ec0f4860305da 0xecc36143ef8586 0x1c640d3864b0986 0x8ec044859507de)))) (q (q (q (w 0x180c0f482ed0eae 0x69e16187390686 0x1b0a095c1e90255 0xfbe0d383b388e6) (w 0x7a418e84630139 0x180c0d383ef01a6 0x51c084810a813b 0x158c06e83030496)) (q (w 0x9c05686250ad2 0x83c12681990522 0xd643ab8357041a 0xb0c17680af0e72) (w 0x2b618f80d303d2 0x65c0d288010e29 0x1d6c44f86dd015a 0x22437386fd0e1a))) (q (q (w 0x27430185410476 0x2760d3846907de 0x23c2056c23b0df9 0x1b9c40186dd0ca2) (w 0x2b4365816d0892 0xd0c1f7812b013a 0xb0c0f485410e72 0x204c3d48424813b)) (q (w 0x1b4436986cf018e 0x1f4c00440ad802e 0x22fc1eb85570976 0x3441e41098c2e) (w 0x8cc36e400d83d2 0x19c0b288a68217 0x23e1ad808e8257 0x249a0b2c1cb1001))))) (q (q (q (q (w 0x1ac1b341a7829e 0xb4468406b8686 0x8ee19b86dc8467 0x1b72125c3350db9) (w 0x70c36e424d855a 0xaae15586dc8387 0x1b7212bc2570db9 0x6f436e41cf839e)) (q (w 0x6de0db86dc837b 0x1b720e2c1c50db9 0x163c36e425984b2 0xbb62c486dc855b) (w 0xcfa181c2410681 0x99436e43358482 0x97e12f86dc84cb 0x1b7202cc0590db9))) (q (q (w 0x90411e426184c2 0x8e61208238847b 0x75a02ec24100b9 0xa9c36e41d78482) (w 0x8d611a86dc854f 0x1b7202bc0570db9 0x8dc36e425584aa 0x17e120805e846f)) (q (w 0x1b7214fc29f0db9 0x1eac36e405580aa 0xcfe42a86dc866f 0x1b721a0c88b0db9) (w 0xa7436e43ef9132 0x109645586dc853b 0x1b72224c8350db9 0x23dc36e44bb9152)))) (q (q (q (w 0x158e41886dc8a7b 0x1b722c4c9430db9 0x24a436e458f926e 0x3f612080fc8c27) (w 0x1b72312c6970db9 0x88c36e425b84b6 0x164612085908447 0x1be222fc45f0db9)) (q (w 0x90407846358482 0x1b603686dc81e3 0x1b72030c0610db9 0x1f436e445988b2) (w 0xcce19986dc80fb 0x1b7212ec25d0db9 0x1e2436e405380a6 0x76612081d88c77))) (q (q (w 0x1b7225ac2410969 0x1f1436e436586ca 0x188631086dc8cef 0x1b7233ec8090db9) (w 0x1f5c36e458d8b1a 0x145e28b86dc8d23 0x1b72244c4890db9 0x46c36e42a98552)) (q (w 0x55e0ab86dc8237 0x1b7234bc8f30db9 0x13436e46cf8fea 0x74e0e986dc809b) (w 0x1b72194c3290db9 0x9044c346d38fca 0xbf617e86dc8483 0x1b7210cc2190db9)))))) (q (q (q (q (q (w 0x5cc36e43bf877e 0x36e06d86dc82e7 0x1b7237cc9650db9 0x71c36e42af855e) (w 0xc3e18786dc838f 0x8a0ecc1d905c1 0x3dc02646dd837a 0xb8c0e789e4809b)) (q (w 0x46c4f2463b8c76 0x46e2f7833102ae 0x55e0e781bd13c9 0x9820dec55b0851) (w 0x8920e7c005047e 0xf1c3614205840a 0xe8c463859a847f 0x1c2609f80e08e03))) (q (q (w 0x126001804901cd 0x13ce38084f30b35 0x13ca175c0b705d5 0xc9c49744f38656) (w 0x5f4334459b8342 0xaec377466986ce 0x156c02384168e03 0x10541da4047856a)) (q (w 0x169c0fb8750876b 0x21e04387048e1f 0x1a3a339c6730b89 0xa414c80b31266) (w 0x9cc10786a3041a 0xa62a081e90c06 0x1f3a059c8590539 0x195416742739206)))) (q (q (q (w 0xb3e0bd829c8533 0x39a347c4150da5 0xa9c0e346a3806e 0x1d0e2168720838f) (w 0x25a01cc5f90071 0x41c04bc6230696 0x1d4650087a4820f 0x46a3a9c1c31085)) (q (w 0x19401f411b885e 0x17d42d282e0807f 0x93412f45a5877a 0x146c11a858512da) (w 0x147211ac4790bea 0xaba126c6550cd2 0x22da12fc6550e6a 0x1bda28dc6f70352))) (q (q (w 0x19a636187110d0a 0x23ba0bac1750d95 0xf43ed46858a86 0x1dce48c80e701c2) (w 0x19023c4c4a10d95 0x10c42224641807a 0xf062fa83bd0782 0x110a3d2c8790135)) (q (w 0x5bc36547a993ca 0xfc64a983f082df 0x1a1e365832f0d0d 0xfa23d5c0750ddd) (w 0x1efc30b83d70016 0x1c62005c0430abe 0x1f3c3ae43e98de2 0x175430d83f08de3))))) (q (q (q (q (w 0x6b605f81ac87e3 0x13201fc03f0d29 0x71412e404d8666 0xcce01986de838b) (w 0x42e125810b0df1 0x1dba2eac6550df9 0x13d437746df820a 0x1b2c3f586df1426)) (q (w 0x1c64124886303a2 0x1bda27ac43b001e 0xb4437782bd1166 0x1fac36f85a110c6) (w 0x744365476f8492 0x1c6436b81a10ede 0x1dbe190843b001e 0x3923dfc3af1295))) (q (q (w 0x39617f89630456 0xd22115c17b0751 0x1f8217fc73509ba 0xd262f285df098a) (w 0x1c2a303c1a50c0d 0x229a37dc6fb0056 0x185c1ec470b9232 0xbdc0ff857a8f8b)) (q (w 0x12f4270457b85ea 0x1f5e25e84e48fa7 0x2112114c35b0451 0x1f8604f87db8f12) (w 0x1f9a104c35b0411 0xd7a3f2c5f5093e 0xcac126435f8c06 0x10cc4e182308fcf)))) (q (q (q (w 0xf5c45f87cd0bca 0x11bc36187070e82 0x17962a0854b0e1a 0x1c741eb87cd0d91) (w 0x14dc10385e5085a 0x1c442a387150a82 0x13dc2fe85308bcb 0xd442a585370e0e)) (q (w 0x179437787110a82 0x2bc17345318e32 0x1bec381842d0e42 0x1cdc1a887110a62) (w 0x152c1c485e50dde 0x14c638c85470a82 0x51c0ae80af01bd 0xc941c986cb05ce))) (q (q (w 0x3c34886c3051e 0xb3431e870d08de 0x150427b85470a6e 0x3e38e83510e6e) (w 0x1cdc00789310dcd 0x3e377832d0e32 0x10bc3e586190ded 0x1d144e181970dce)) (q (w 0x17d427b87410ace 0x10342a0854b0e0e 0x111a06fc531001e 0x279445e815d8906) (w 0x1d1409189c30382 0x37c38e8567077a 0x10342fa854109ee 0x1112007c531001e)))))))))) (q (q (q (q (q (q (w 0x1c5206fc6dd02ae 0xfe2007c547001e 0x13dc2fb84af0fd2 0x55e32a84190d5e) (w 0x13ac02289411429 0x19541eb83bb07d6 0x2252173c4190a86 0x81c09182e702ae)) (q (w 0x17dc2a084f70a6e 0x152c383870d065a 0x17141f1852e85cf 0x1e8213dc2a504f6) (w 0xcac07c4393883a 0xe4c2be827b0472 0x25ec42740f98b3e 0x1abc2e2839d0f9e))) (q (q (w 0x179c3d887df07c6 0x241fc859f01f2 0x1e1c103879d0f16 0x13dc2fb84af0246) (w 0x13dc2fb84af0cda 0x1c441eb845a81f3 0x9ee3a0848708ba 0x2413d87c11431)) (q (w 0x9ee2fb84f70246 0x185c21980311435 0x118c3ab87110dee 0x1a0a018c5410e6e) (w 0x7f43f685a7047a 0x70401886ef0f1a 0x17dc103870d04f6 0x14dc2a084f70f0e)))) (q (q (q (w 0xb9c38380f907ee 0xcb42a587190a6e 0x1d942c940318a82 0x1b2c05389c30b96) (w 0x195420c86af0dbe 0x1c742a184190f3e 0x3e632a85410a6e 0x1a1213dc8030ded)) (q (w 0x3e438382e78caa 0x150419686590e1a 0x1bf401886e70a96 0x2504424400f801e) (w 0x270c35984630e22 0x1c1c21d84f70f66 0x152c2a0832d001e 0x278c2be400f8a6e))) (q (q (w 0x9d43398a0e8063 0xe4e246809481f3 0x107c03484c109c9 0x1cd41e184990f36) (w 0x17d43c585a70b3e 0x10b41c9439d8caa 0x7043bf40cb8196 0x1074352439389f6)) (q (w 0x230c49f851c8777 0x12f427443d78caa 0x10ce246843687c7 0x1c141cb841f0b95) (w 0x111e32a891e886f 0x116e2d382810a5d 0x110a08fc11f0d95 0x110a22ec42f0932))))) (q (q (q (q (w 0x1702257c5f90c76 0x76c3094085810a 0xb440d087a483b7 0x8aa260c3130576) (w 0x1c6227dc2b50caa 0x17c43f245318986 0x15643ea83f906ea 0x14de2fa86b3077a)) (q (w 0xba432e820b11f1 0xaac2aa80da8417 0x159e12586ca8a97 0x23122f2c71f04c1) (w 0x118400b45e78bfa 0x13e42cf852c8c27 0xfd41ba463b8a9a 0x166417b43758bea))) (q (q (w 0xd044e4459985ea 0x17841e2405380a6 0xe0e1c186f8878b 0x188402b811d0262) (w 0xc4c11f804d0012 0xc841c48a2504b6 0x14a098c3230d96 0x13400483c5060a)) (q (w 0x474098805384b6 0x8fc026800900ae 0xe24512825b0626 0x47619083230d96) (w 0x13400480570705 0x8dc365831304b6 0x10ec191811d13f6 0xc841c48a25047e)))) (q (q (q (w 0x4543d383848263 0x18c07987b90612 0x27ec11b813100ce 0x2402b83c5023a) (w 0xc4c11f843b009a 0xc841c48a2504b6 0x1be208ec3230d96 0x117c079800900ae)) (q (w 0xfd41fb823700da 0x1b2c190825b0626 0x1b61c48a250646 0x3cc02c810b00d1) (w 0x3dc19f806107f2 0x263432c86de81e7 0x1b2c190831301e6 0x4741c48a250646))) (q (q (w 0x244c4a3406d80da 0x130c2b282490e9a 0x11d423387070e22 0x3640d980ba81e7) (w 0xd5414b807105ae 0xe3c15f82c104d6 0x1c6405280d705a6 0x11bc386806d01e6)) (q (w 0x119c2398151013e 0x1b41ca809f0b2e 0xc2a038c71502a2 0x13400483c500a6) (w 0x96c1a089fb00c2 0x11bc38686f70496 0xe3c4fc83430d96 0x14e38c806d02b2)))))) (q (q (q (q (q (w 0x71437788770dad 0x18841e28163066e 0x96c026800900ae 0x128403686f70496) (w 0x11bc386871500a6 0x1c6404b80710d96 0x11cc237870d01e6 0x3342628454809b)) (q (w 0x10ac47240538c36 0x11d423387070e22 0x1c540d784730942 0x1c3403886cb009a) (w 0x14dc383404d88de 0x11bc386847508e6 0x12fc38c404d809a 0x205422583d880af))) (q (q (w 0x26d41e04061802e 0x177c26a844280e3 0xadc2b040978bd6 0x9d205dc5c70b82) (w 0xac38640cd842a 0x35e30b88be8057 0xc3a06cc7410309 0x17e442240f39402)) (q (w 0x42e4f289b281ef 0x99a08ec06d10c5 0x153435741318aaa 0x3e150800e82c7) (w 0x48a0c2c2b50a11 0x17dc50d412389ee 0x85621884b6838b 0xefa0c4c2c90311)))) (q (q (q (w 0xd418b423786c6 0x92627b8804806b 0x8d2125c5470dad 0x183c1754235837e) (w 0x99e3a0857a84b7 0x532135c8e5088d 0x1824093414d8586 0x6362a6818c824f)) (q (w 0xea13ac60b0a7d 0x9b40cc403b80c2 0x11e03a80468333 0x6b2136c39b086d) (w 0xd8447f42a18006 0x39618f80e4857f 0x1c62160c6150e31 0x18a438c42c98c4e))) (q (q (w 0xbae308871885af 0x1c62182c6510e31 0x190c38c430986f2 0xc3e46f87188617) (w 0x1c6218bc5a10e31 0xda438c431f8b52 0xc8e26587188643 0x1c6219fc4c90e31)) (q (w 0xdfc38c43418702 0xda61b8871886c3 0x1c621b8c3730e31 0xdec38c437386fa) (w 0xdee2d6871886f3 0x1c621bec5ab0e31 0x131c38c437f8ca6 0xe0e32587188703))))) (q (q (q (q (w 0x1c621c2c6470e31 0x191438c43bf8c92 0xf1631884d08783 0x133a215c6310b5d) (w 0x18c41c344378c62 0x111e31884d2870f 0x1b2a07ac0f50d95 0x164365445f894a)) (q (w 0xce619c86ca80b3 0x1b2a197c32f0d95 0x5ac365416d82da 0x5c60b886ca82d7) (w 0x1b2a02ac0550d95 0x57c365416182c2 0x126e24d86ca82bf 0x1b2a08cc1190d95))) (q (q (w 0x4543654117822e 0x4060828100822b 0x16a07fc10501fd 0x41402f405b820a) (w 0x128608284a880bf 0x5fa181c1050605 0x414255417f820a 0x6060828180894b)) (q (w 0x9d2082c1050669 0xcd62ca830f09de 0x1b4a254c31f0709 0xadc02844ab85da) (w 0xaa40fb88d280a3 0x1f60cb81af00fa 0xf0429a853107b1 0x10da154c4fd06fa)))) (q (q (q (w 0x115e22b84378282 0xe1225bc7890881 0x280c3b444bf8612 0x131e3c484428987) (w 0x224a264c43b0029 0x14c43a744cb8aa6 0xc3c32644cf8116 0x134e2a9854889a3)) (q (w 0x454132896f0205 0x14fe0b683a88a13 0x125c02783ad07f9 0x10dc376404f8b06) (w 0x13fc2f943ad8e86 0xf941e783ea87fb 0xfe407d80bc879f 0x3ee0a08138817b))) (q (q (w 0xba416186f30de9 0x129c29886ef0bf6 0x283c1fc88430e1a 0xd0c190836908fe) (w 0xbac0ef83850782 0x4e62a9830f060a 0xba616b82c907f1 0x178417041398272)) (q (w 0x1f3c0668371070a 0xc1417581391106 0x102c2e040cd861e 0xc8c1fc83d90826) (w 0xe0c29582d70592 0x213c1b884ff070a 0xc3c18282eb0f9e 0x273))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2576158192253597572641643219427349),(5,64987179260187996836380725),(6,257522661737780766182893494296),(7,124255954870313),(9,83017289097269),(10,31435797930625203016474660),(11,100616656592982),(12,3726571090403085459461),(14,9003038045797384519817),(16,116561655931021),(17,108312969625746),(18,27204004159657835187290116),(20,2251602503416454389421705592602649),(21,125358553686081),(24,619041959436878880845826687143),(25,974901),(26,7859218307787290452101),(28,959369537115201580),(29,9003042542248374116454),(31,905329640255725670),(32,110514207531153),(35,69218382739866198042026080),(36,7379454322192417972368),(37,32643210941568358499459089),(38,4362510361),(39,30528955973949992600969245),(40,9445804936813304160414),(41,968389380887797856),(42,79724055724060),(43,122610244370528),(44,112709404557340),(45,918813498284212253),(46,918813498284212269),(47,918811848412078109),(48,8449509606301105332326),(53,477902588271589569223071047684),(54,4362575925),(55,3136216737648344375321),(56,125908377215145),(58,106115154387097),(60,8781713156155114659981),(61,135252212392086),(62,574455261174155399752902418469),(64,12819243169),(66,77380034168492422027870305),(67,515041394060995091872334577800),(68,60480052191273),(69,16577650814),(71,38386973706857394091696156),(73,117661972979867),(75,1112511717802909792),(77,106115556016156),(78,56628808704041),(80,247727119315181573),(81,382836208453320729),(82,571992890361061405),(84,4685752250888431706147),(85,25388696716618210033680388),(86,477900169165639313991594999848),(89,7121285486197787639852),(90,869297544702009446),(92,688330328327437770552456183826),(93,633897239908271909052827811943),(94,1053954473662292115),(100,15369412741),(101,609140252142318315476933337235),(102,4726348665485589573353805657915494),(107,968384431072108646),(108,129204898570342),(109,8560081976654650449964),(111,9002970474207767576620),(114,2474716437905710527022806400737296),(116,92919001391200),(117,32039338390617948640468996),(118,116556755902524),(119,1071974371340607590),(120,131403116503085),(121,135805055344684),(122,102814740275228),(123,120960709206197),(124,39549320097733549837842482221934747745),(125,9224362949183414722711),(126,986391685037711405),(127,981871590588432413),(128,981886983952621597),(130,864795044786577437),(131,69823350923317),(132,7933059328927998353510),(133,990909028157898884),(136,3984960646213118894125),(137,454896551404675117),(138,846764701211787292),(139,990879889287643164),(140,990895282853199900),(141,959382731657486380),(142,35737819324452),(143,990895282853085212),(145,9003042542797995417702),(146,292768064666525749),(147,69822679621663),(148,9076622334267246190724),(149,968380034099437721),(150,574473397570472579474476269700),(151,240186664045602386627245875222),(152,96218609942630),(156,4706066255881937884915459897147494),(166,531460494117494822),(167,117112149811369),(171,574473396648049796948838629472),(173,14295670845),(174,9261364523722092462276),(175,88521357598748),(176,106113677910044),(177,1153050712592744550),(178,125908377051305),(179,88521357598816),(180,106113677910112),(181,88520954880028),(182,106113677860892),(183,88520954478620),(184,106113677795356),(185,106115556130860),(186,106113677393948),(188,88520954880096),(189,106113677860960),(190,106113677795424),(191,7084274890716094791709),(192,7084274890715557535773),(193,2576158191649097751331782703489045),(194,1062960025931423840),(195,118210252169363),(196,3726508045506934284323),(198,73753145997634154232348774),(200,9224480056517621768355),(201,125359560679527),(204,38085258972453684080091166),(205,103916399665180),(209,3837138964855463813125),(211,1026937826452086953),(213,121509792972828),(214,7379521880584875040900),(218,2089303612807477411444746507927556),(219,92919806844972),(222,1099007517063979172),(223,125905155678252),(225,99517145063468),(226,9224480048271284674723),(227,8449514115398290841644),(231,4787228078621724427730910991917100),(232,382841706011459613),(233,8707894651364685422636),(235,6641584561993418833965),(236,9003038028202379468845),(237,310368759262770722094120603871983468314668),(238,100059920719931),(240,90713736273973),(242,981896881502994476),(243,4685941425712683933737),(245,4219238909301005619660455105863716),(247,98960409075741),(249,92919941062758),(251,96218610196582),(252,100616656707686),(253,96218475946086),(254,100616522457190),(255,100617059360870),(257,6752323574879898247233),(258,70124412945220525681082471),(260,7933045817576541085751),(261,7971279160729212333616116168761382),(264,436884902144073757),(266,959376683940782227),(267,117110136447109),(268,6752296553832225243180),(269,130307833176282),(273,1099004214502015020),(276,39548386968233730055353305563948081207),(277,9445602263833278357600),(278,8560320671284265689221),(279,9445602263833278357649),(280,73753182891128349166551142),(281,3837125451857222901777),(282,71335072925421716334993452),(283,7121285486198660464684),(284,837765199679471661),(285,106115557138476),(286,1053944579064422445),(287,1736856),(288,98960140623917),(290,3984965149811873849389),(292,9445831974905622143078),(293,11275149413),(294,106115490078816),(295,125908377288905),(296,1153052361860161737),(297,454892702442692633),(298,130304812867628),(299,103915728445484),(300,130304812818476),(301,391848905400533023),(302,56826413392393993112879148),(303,7121298999197102243884),(304,8707655929794820931628),(305,100615448076312),(306,8707709976288884260908),(307,855784545320042598),(308,869295344537821337),(309,8412683682045311631456),(310,71335183515813066667647072),(311,576942928943622281823312289932),(312,999920077045497952),(313,9445701354021337833568),(314,495452590436966473),(316,131403519107230),(317,102258138521641),(326,571992890830872617),(330,292766963879616529),(331,1807988108998335512592),(332,990902431893364832),(333,761192459732656224),(334,7121285486198257819692),(335,11879702572),(336,900820542063583379),(339,106114751733804),(340,5192915902912079095493477020778592),(341,11879653420),(342,15906480172),(343,9445602264933528240172),(344,900779306015039573),(345,571992890830938144),(347,11879653534),(351,572022027553480751),(352,16577388670),(354,12617285684),(355,531454995149791251),(356,16846250110),(357,73752887671172171906097289),(359,7121285486197787590700),(363,16846119038),(366,125906699329699),(371,990902431892947040),(372,16845996158),(373,16576921702),(374,15906725932),(375,797228950245154852),(376,106113140850784),(377,74357719574409956944035942),(380,1103481423031443480),(381,6494015112453010104359),(382,905316444841123884),(383,633896635408437080145481965664),(384,102258138390553),(385,851282596234371101),(386,17248559230),(387,819710661075738644),(388,105015911309438),(389,131406606360702),(390,8781713156154108223584),(391,16040050790),(394,9224389968582357196902),(395,16040943742),(396,819702965098422297),(399,16040452222),(400,106115691405438),(401,122609976205438),(404,9445602263283522076716),(406,15301681193),(407,106115557187612),(408,103916399665196),(409,12215287927),(410,1076429586952806473),(411,9224218816401341014060),(412,106115557138460),(413,73752408055811411581018258),(414,1638425),(415,122610245099646),(416,105015642677374),(419,74357940975869036800016547),(420,1103500116877320288),(423,531485786106380338),(427,531457195314110505),(430,436884901204434973),(431,7933059328375423197239),(432,105015642808446),(434,1103488024128643116),(435,106115691405456),(436,106115691307134),(439,106115691372670),(440,106115691176062),(441,105015911112830),(442,1044961022799683789),(443,74658179970730907732852888),(444,105015911243902),(445,131407411535998),(446,131407411134566),(447,141300197212256),(448,122606217838688),(449,1153052361390276734),(450,9445859000902036734078),(451,7047494005754975993983),(453,87971199066245),(456,292768063659679761),(457,8560320691627378516131),(462,591806673962089726149930041440),(470,65894390228326215200850017),(473,1245281),(474,9445777926760680521824),(475,1044961020786016300),(476,1053962173867958469),(477,9445795942808189149329),(479,9445859000900962992254),(480,9445859000902036996222),(481,1053968221517553861),(482,1004422578033639551),(483,1736729),(487,70126110207823587592184006),(488,4949370987573394137408046031626281),(491,106115490046048),(493,13423403111),(494,14362927207),(496,3800484182882397790244),(497,9445719372269144506464),(499,7859263339387531042968),(500,9445858986051112845408),(503,11879563308),(504,7933005281335362920566),(505,3800358072196287201305),(509,129757741752521),(510,9224480056517621735526),(512,1044956623343788168),(513,1153052362061488304),(514,905329640255856742),(516,3837377660034230853640),(518,1736791),(522,14027432032),(523,869299193499730016),(524,14027399264),(525,9445732875370438467680),(527,14026940512),(528,941364485729419361),(530,6899906535218853650476),(531,1753173),(532,1099007517265797284),(533,1076488965479981159),(537,9076897086833689804947),(538,9076897091780888453222),(540,77379369892028443109097568),(543,1098999269787607236),(544,14765695172),(547,141300130111585),(548,106114751643692),(551,609136625364764877852272533606),(553,122060220711062),(555,609133904986599416346117660769),(556,125907236102188),(557,1044943978020331622),(558,134155117174880),(559,121510330736668),(565,8449568162992671047782),(571,9445795941158921568352),(572,106115557187628),(579,1108019663920160987),(580,9445602263833748176940),(582,1108019663920128155),(583,9003038045797384519861),(584,1053963823471042656),(588,121510733455456),(589,121510732496924),(590,3726571092053426774041),(591,121510330736736),(592,121510262743069),(593,9003002016998486122632),(594,995415378107310109),(595,995415378645057633),(596,9445859000898815385726),(597,9445804951657180807212),(598,995415378645057565),(599,990909028627816492),(601,572010484829003835),(602,130307430506541),(603,117111142481948),(604,1026941675615355021),(605,7121298999746523037740),(606,122610245099616),(607,77380476935389484724707454),(608,7121294439514395549737),(609,134155117174812),(610,122609976205408),(611,1098995421160407068),(612,64379137272149483949826084),(613,9445804952206466400352),(614,1004422578033639521),(615,968391027940376672),(616,891805646093008998),(617,9445804932963335544934),(618,122610379268192),(619,141302211256416),(620,122610378874976),(621,141302076940384),(622,121510061940832),(623,141302076547168),(624,1153043565163184224),(625,1153043565163126880),(626,1153043565162791008),(627,9445732885816805687392),(628,1153043564357484640),(629,1153042464845856864),(632,55529297059885),(633,1153027620029767833),(634,37887075060194534518159450406251831332),(635,15369789542),(637,869298093518168160),(638,15772442726),(639,15235047526),(640,77379443800611274406346848),(641,99516876472364),(644,21559691732340915120475669909812479067968869072924),(650,9003038045796712996996),(651,8707894634869057962028),(653,837725059585220637),(654,106115624304736),(655,9076622335366153789543),(659,869294244153262124),(660,71335183583371458252169318),(661,9076870068534930620518),(662,9076870068534930358374),(663,1071984267951915110),(664,122609975935072),(665,34088551882774),(666,9076870065234516426854),(667,125908377215072),(669,486445391383535689),(670,959369537115160620),(671,9445602263833278357532),(673,905329638778912864),(677,761192458591453228),(678,15638241382),(679,1153052360249057324),(680,128108473950310),(681,15638012006),(682,15637749862),(683,128106594902118),(688,1049464070926041191),(689,125907034873900),(691,103916398542876),(700,74357498213433237096063031),(706,1130529414847176891),(708,125908377051180),(709,77380255538428507475165389),(710,1031441426145919020),(711,5192901043400146058468975651069996),(712,105557210341421),(713,12953460780),(716,9445840957363247874231),(717,238715522013962265),(719,16040943718),(722,125908377215157),(723,16040452198),(742,103907406004260),(743,905319193217540233),(744,125908377051269),(746,17247764544),(749,1108003719121936531),(754,584362711161498060632718368812),(755,69825297129531),(758,122608030015634),(771,3800484189480675549225),(774,77379812735492748596789344),(777,100616656592981),(779,16577650790),(780,9076897086833690296507),(782,328785315336847385),(783,9445795944457456451686),(786,15906586668),(789,1153043563887722592),(790,9445804950007913455774),(791,9445795925764081000544),(793,3800322043399536713764),(794,98960409075757),(796,9445732875369163464800),(797,1108014716318695526),(798,1031441426146566246),(799,292766414929240105),(800,51083019525952131429752885),(806,1071965574308085862),(807,1753288),(810,17248559200),(811,454899300183744557),(812,1736801),(813,216056316706820),(815,218255339962372),(816,220454363217924),(817,217706389553168),(818,224852409729028),(819,97311141642300),(820,963872585039724599),(821,12064494896574430781444),(822,130307497607372),(823,215507366297616),(824,869298094457823328),(826,30829600855720030204313616),(827,8449509609049883983916),(830,9445804952204318916652),(831,7379557909382699409561),(832,5903647219205391441970),(835,9224241334399477825564),(836,124809335447733),(837,3947882487940049682474),(838,571992890830938165),(839,77380034168477575533035564),(840,125906228920364),(841,328789163828871193),(842,869295343665283174),(843,117110941851692),(845,3911115109377417396240),(846,32989040254996),(847,1153043561136136288),(848,16846069965),(849,92919471218821),(851,134152566677637),(853,9445795941159391469737),(854,117111411613865),(858,382838957232504857),(859,74357387496987284068671675),(864,125906699329669),(866,1153027620096835647),(867,981886983952621701),(871,1153027620029538348),(873,9445804952206936621100),(874,109962437927015),(876,824255500174557286),(877,134152565768220),(880,959382182841196677),(884,959382731321753751),(885,70125113921495876399997030),(886,999917329072070758),(888,869299192291598432),(895,14228717593),(896,12214247475),(898,106115691372688),(900,105014099173529),(901,968369588738924640),(903,1108011414159958118),(905,905329639316308121),(907,104465886920806),(909,999917328870736022),(913,99517145063570),(914,32989308690468),(915,4501537032623069241394),(916,3984965149814423920681),(917,486445391383207977),(918,9224480056518695936147),(919,486445941138989091),(920,436884902144081945),(921,100616253915238),(922,106114550341728),(924,463904850171019305),(925,8449401512213265809510),(926,454896551270432813),(927,270245118056177705),(928,16577388646),(929,968391031363125350),(930,1031441426146426982),(931,134155184283795),(932,1108007568553976006),(933,14362935448),(936,1099004214166470700),(937,117110136447020),(938,9076761955201811939474),(939,69822948237350),(940,9445804950007913652393),(941,16443154516),(942,869299193499557984),(943,117108324352147),(944,56631627382820),(945,134701919838310),(946,238715522013962260),(947,15235457220),(949,102258675392541),(950,106114751733918),(951,497702676322282763787742650413),(952,869295345141883030),(953,824254400663068768),(954,3984951630217771065385),(955,102816485244956),(956,34088551882790),(957,30240126828564),(958,125905424130092),(960,124804368728166),(961,40878588658308655252281199112474664996),(962,8449433037409784758374),(963,1044961022799421484),(964,121510329843740),(966,1071984266945257574),(967,1067481769916932297),(968,1058473469204021350),(969,436884901003075613),(970,968380035039043728),(971,7010586999660775391376),(972,1107991623756079254),(977,16845856894),(980,1098999269652971652),(981,106114214731830),(982,2576123541720409793979214482186264),(983,8191322758109136601190),(984,1108014716520022118),(986,8560149534498828394632),(987,1044941227764777096),(989,13423018081),(990,69822948237334),(991,31435797935129352399659044),(993,8781695138458540515430),(994,135803109433446),(995,1638485),(996,59380540940324),(997,35738087759908),(999,12953460894),(1000,9003002017000365596873),(1001,9445723878068265287776),(1002,1099007517265797316),(1003,9445723878068264894560),(1004,1108014714238320742),(1005,1098996520873361436),(1006,9076829517442761146470),(1007,1108014716520284262),(1008,73752408055763575509295125),(1009,8560320698775009304709),(1011,106115422920800),(1015,128657692295196),(1016,8670839012738215633050),(1017,382838957232390169),(1019,3837386668332997222436),(1020,3800484172986323378212),(1021,8449401512213265662054),(1022,1026938926836285621),(1023,118209782268057),(1024,125908377051300),(1025,32439150157865),(1027,128655344099495),(1029,31133566534274938283925549),(1030,571992890763747369),(1031,1107989974220087459),(1032,4501537032622733484087),(1033,7933059328928937877606),(1035,5903647211507870408740),(1036,609137531025688538342926655524),(1037,968389381894627481),(1038,486445941273698372),(1039,571992890763616281),(1040,9445602263833748308112),(1041,135252212367423),(1042,104465886945382),(1043,75566940623001156706386052),(1044,436884902009765917),(1045,118207836004499),(1046,1098984424098529338),(1047,292766964148150304),(1049,1153051260939010159),(1051,463926292795432998),(1052,391847256133091353),(1053,32439150026777),(1054,454893802491289620),(1055,869290946692677734),(1056,138001461469350),(1057,14295670948),(1058,134155184300245),(1059,30240126844950),(1061,3800484178484351311913),(1062,270245118056046617),(1063,819752450236145826),(1065,837739354041720873),(1067,9224471039423098298470),(1070,9224471039423098273975),(1071,1153027620230996128),(1072,103915996004396),(1073,32989040255012),(1074,270246217769132073),(1075,1044956623343788230),(1076,1108007019066613958),(1077,1076465322825826422),(1078,131407546130650),(1079,633895426039859583349446352992),(1080,1107989974220136617),(1081,824246703007883400),(1082,73751854554408909383393433),(1083,454896551404675113),(1085,9445602263833278414911),(1087,463904850171043881),(1088,572004985391734809),(1089,1153052361323290800),(1091,752166013118111794),(1094,110512261300377),(1095,999917328065290393),(1096,292768064196681769),(1101,8412670100868289601561),(1104,968380035307593881),(1105,14295728309),(1106,1103486374928408730),(1107,968369588738982041),(1110,1153027620096893081),(1111,391847256133115929),(1112,604184865318429938479321612420),(1114,463926291654434857),(1115,32439150084125),(1116,16376045605),(1118,9224471039422762508390),(1120,125909316288644),(1123,106114751668377),(1124,572024230804463647),(1126,100616052662425),(1130,15369470133),(1131,125906229436460),(1132,106114214731921),(1133,17248010336),(1134,103915995889692),(1136,869294245227552870),(1139,481942341511651369),(1140,7121298999746523037792),(1141,905320293467455641),(1142,125357748953229),(1143,1153042464376094816),(1149,968391031162069145),(1150,100615582802056),(1153,9445701354021337686112),(1154,135252211654695),(1155,1153043565162668128),(1156,8560320698775345209508),(1158,1062975420436652134),(1159,619035913221158133936417915026),(1160,130299040931876),(1161,1153043564693397600),(1162,9445602263832808652945),(1163,436884902143983641),(1164,95668317397088),(1165,1098995421161267333),(1166,106113140965472),(1168,8154429271610985324646),(1171,1026937827123331253),(1173,1098999269653364805),(1178,16624611794784794387357705),(1180,2393460521748304015173008079585284),(1181,83021651206199),(1182,117110136447122),(1184,995415928602173542),(1186,1153042464644530272),(1187,1053963823135424608),(1188,128657693253728),(1190,15369412772),(1191,292758717542408217),(1192,77379960377012525682901136),(1194,7933005281335362920544),(1195,10671562888),(1197,7416383844085396471847),(1199,454892702778368029),(1200,454892702174224403),(1201,36874525160251198638628890),(1203,16845996219),(1204,74357719601438152717828198),(1205,869299744127787144),(1208,15369412777),(1210,117658147291287),(1211,905319193955827870),(1229,1107988324952694953),(1230,1026932878649893001),(1235,74659729681894429093560452),(1239,9224435015574619676847),(1240,1112518866104737967),(1241,120960574963893),(1243,14429905049),(1246,292768063659778077),(1249,15906676954),(1250,756640475553046560),(1257,572013781484757033),(1258,1067481769849749549),(1262,436884901942714397),(1264,1107986124788408467),(1265,100067035119783),(1266,117112149655684),(1267,92919471218833),(1269,117110606307492),(1272,1842001386934575125),(1273,247727119583649812),(1275,292766415063482413),(1277,128657692196892),(1278,125908847075529),(1279,129205166456876),(1280,15906676780),(1281,121510733455388),(1283,382835108740366361),(1285,1031445275377049801),(1287,819750800968704165),(1290,77379812740001846319915153),(1291,134154848739524),(1292,1753185),(1293,9224480056518897189027),(1294,9224480056518695903379),(1296,292758717542432797),(1297,12282175585),(1301,106114550341785),(1303,125908377288837),(1307,117110539198492),(1308,3800484190580187258921),(1310,959367338091946137),(1311,9003038045797384519845),(1312,609140252437497739804618801284),(1313,102258943959085),(1316,999917328065093785),(1317,8560113505701406736547),(1318,1638497),(1319,218262923395076),(1320,382838957366747161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481078,get4 s2481078 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481078 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13545078843094d 0xe141e0836908fe 0x4e444185c905d2 0xbac182830f019a) (w 0x129c19c89ea819b 0x4ec08a43e5894a 0xc542568339074a 0x107c1ec806900ba)) (q (w 0xbb41f2841909ba 0x7ec0c583f90a56 0x17242e1800509fe 0x129426e83a683f7) (w 0x80414083a10672 0xe820fdc5c903f6 0x108431e89d50476 0xff410080650502))) (q (q (w 0x17242e185f90932 0xf960fd848107ee 0xfae25083390741 0xe1c09f87af1431) (w 0x134c1f583670502 0xfae240847f019a 0xfac21080830751 0x7ec2e484a10672)) (q (w 0x11544b443e587ca 0xe1c100813f09fe 0x107c1d383670502 0x12041f2841909ba) (w 0x172406681fb08fe 0xa0450782e083f7 0x22043884201874e 0xf9636186ef0dee)))) (q (q (q (w 0x13a2100c5df0401 0x19fc16d43eb878a 0xf9421bc1430c72 0xea415a82a50f9e) (w 0xf5c3f3865502ea 0x154c1f644978a3a 0xce41eb44a18832 0xb041b783be894f)) (q (w 0x107c21585c889ff 0x1526382836b072e 0xea415284370f9d 0x10de0bd83390a3a) (w 0x3240e2851f0011 0x120c24084b507d2 0x13dc45e41c58582 0x514378451d8bee))) (q (q (w 0x143c170414582f6 0x17dc32a88ad0a92 0x1bc406181448a1f 0x12d40e2851d0a1e) (w 0x12b41fb8483090a 0x19542058527086e 0xdba242c6e7028b 0x50406386f1078a)) (q (w 0x5ec242847f01c2 0xf6c0fe8008890b 0x255440d87ff1056 0xe2c08084e9078a) (w 0x1c141b68363083e 0x143e0bd865506de 0x143c2b2c8cd0de1 0x5ec24284990f12))))) (q (q (q (q (w 0x143e06182f6890b 0xfaa2bdc5eb0de2 0x1b9c21b84ad085a 0xdbc382836d083e) (w 0x102c24284810af6 0xf121f5c65502f6 0x107c274847f136e 0x5ec1b7870506da)) (q (w 0xb041e044378caa 0xfa41fc448591b6 0x18b21f4c8db05d2 0xf041c284d50286) (w 0x1d622bdc55505d6 0x160e2af84190caa 0x165e19c81a70959 0xda61b8836900d1))) (q (q (w 0xea22cbc59709f5 0x70a2d0c1750672 0xda20e5c1cb13aa 0xa142158205007a) (w 0x5060a080e08b53 0x1bba2d5c02b0df9 0xfe22d6c6d70112 0x16cc20584e908fe)) (q (w 0x87a2d7c5b50ad6 0x24642d745b58396 0x169c2da85ac8b5f 0x165420585af0506) (w 0x16be2db856b0b62 0xfe42d8c499047d 0x15ac20585af0b6b 0x15ac20585b48b5f)))) (q (q (q (w 0x11fc31c82b08b6b 0xc7c18787150c4a 0x16cc2bf870d0056 0xac637e8a010b6a) (w 0x17e4451825905c1 0x8ec1eb42598562 0x253212cc5af04b2 0xac62b581cb8396)) (q (w 0xb942ca85ad061d 0x17ee19280ec8b5f 0x10ec2d7860b8dfa 0x182e21d860a8b5f) (w 0x16bc30581c50ddd 0x275415885b3095a 0x10ec205856b04b2 0xe1a0e2c56b0fde))) (q (q (w 0x18e42d6830f10ea 0x12b414283eb08fe 0x7143f385a10eba 0x16cc2ca82cd0876) (w 0x275415885f70b6e 0x716205856b04b2 0x102c0e289470e19 0x102c4a341c58ad6)) (q (w 0xac623786c284b3 0x28020e2c1c50b69 0xfae01580ed064a 0x16ec39a8087082d) (w 0x1d543ef81ff0b7a 0x7c25082f107b2 0x3bc17080090036 0x22f418a843d0862)))))) (q (q (q (q (q (w 0x15bc2fc81c50e82 0x8a200dc2590ada 0x1dac30486f70c46 0x12640338789121e) (w 0x7e14081c50dde 0x33400f8a0f1085 0x1f7c3ec85bd0aaa 0x9642b882ed0ade)) (q (w 0x215c1ec401f8036 0x15bc2fc8553010f 0x33600f82590ada 0x1edc0fdc84f03f5) (w 0x10b41fe801d147e 0x762fc865507b2 0x10f4250886f0089 0x7ec50a800507fa))) (q (q (w 0x10642a1858309d2 0x7c066852d003a 0x126432a81c50816 0x15b42b785870bf2) (w 0xb82002c01b04b2 0x80200ec5f90316 0x7442785c909ba 0x6e00d8655038a)) (q (w 0x15fc38a800f0a19 0x12840cb83ab0dae 0x21bc0048045032a 0x150c2748a150dc2) (w 0x6c29783d90832 0x161c24c8655038a 0x17ac12c85710ada 0x22007c0050c2e)))) (q (q (q (w 0x6e2fc88e10d4e 0x6c0078553124d 0x9642c380050bd6 0xbb42c381d8800b) (w 0x1612c80050bf2 0x71400285830d59 0x1c543ba8706800b 0x11b435e400f8dae)) (q (w 0x14741f2401b8dfe 0x55c1fc84830902 0x13dc1f487c30fce 0x154c0e2840b0b0e) (w 0xbac09c87b0803b 0x12b419c83d7092e 0x7413589d5096a 0x160c2a985c90b26))) (q (q (w 0x19540e2840b0832 0x1438687c7000a 0x7621d801a800b 0x270c38a88b90f91) (w 0x1c3424c85f90afe 0x12d200ec005003a 0x251a00fc3f70396 0x7c25685970b0e)) (q (w 0x195420582b50b42 0x1cac38a401f8a4e 0x142bf89c3008b 0x7400f86d70a4e) (w 0x1bdc4e986ee819b 0x11fc2408499028a 0x13cc00f86d7019a 0x760028655003a))))) (q (q (q (q (w 0x15fc00fc0450dad 0x33417683f8819b 0x7142c180050816 0x1c32002c5370932) (w 0xb0425f40cd88da 0x14c404587488273 0x7162328710828b 0x72e298808b0781)) (q (w 0xfe42b7856b038a 0x236c20584990e0e 0x7ee066870683b3 0x102c33641d983b2) (w 0x154c2af801e8403 0xbb410081d90afe 0x204274401f8436 0x1b5c02883810706))) (q (q (w 0x236c2e4841911b6 0x832040c1d90832 0xcb41768715034a 0x15b4175852d03be) (w 0x106446d85c90512 0x15fc040804503b2 0x80410d801f05da 0x1162068710803f)) (q (w 0x72a00fc01f0932 0x236c205801f05d2 0x8fa040c86d003f 0x20423f84990c72) (w 0x236c0ec801f063e 0x6e00d870c803f 0x18aa040c49903f5 0x11fc37e808102f6)))) (q (q (q (w 0x7c24c849b07d6 0x126c1f585d50b62 0x2462040c01f0932 0x806021888d0262) (w 0x21dc28d88a10ddd 0x8a61a886748437 0xa544de820d1192 0xc94147828d105e)) (q (w 0x257c373801d0dfa 0x1cbc39485d90ba6 0x17f436b81a50e56 0x1c1c2a28625003e) (w 0x270c0fd87890e2a 0x1ec214ac57f0102 0xc562aa864d0f8a 0x1c4437385f9142d))) (q (q (w 0x141c1d584650222 0x1c1c2a2831509de 0x1c441d58a16862b 0x151427788370a0e) (w 0x49c337432d8bf2 0xe341c783910516 0x49e19283510416 0x364088832d0dcd)) (q (w 0xc540ef81270dde 0x1c1c2a285fd0dfa 0x1b9c19382448223 0x1e2414a8111003a) (w 0x15fc38381fb0a8a 0x270c38a8625003e 0x102c04083f90ad6 0x151c1ef84c88223))))))) (q (q (q (q (q (q (w 0xc9c4e18715034a 0x189425680050dce 0x15ac08885830dae 0x49e205808107f2) (w 0x118438887c904d5 0x69409387890e1a 0x18942bf85830dae 0xfe42b589c30e2a)) (q (w 0x49e088840b0102 0x26f4106872f0451 0xe540a98149051a 0x151c0d2828f0f92) (w 0x14e440e4149864a 0x10c1f683ab0402 0x52436b855f0832 0x49c37e802b0f12))) (q (q (w 0x20431289c30e2a 0x446088857f003e 0x434087808d0cbd 0xd5414982430cc6) (w 0xe540ce81b106a6 0x23619287c9071e 0x23406c82b30ddd 0x1b5c08886c302a2)) (q (w 0xac3c483250292 0x189438a81270dfa 0x7c04089c307f2 0x206249857f0816) (w 0x2042e184db0b89 0x1bbc1a88667011b 0xfe42cf855501b2 0x1b0a086c49f0932)))) (q (q (q (w 0xe540a38151102e 0x1b5c12581a5051e 0x1bc2086c789021a 0x2194373410f84d2) (w 0x17ac3a089270dde 0x86c3fe86e68223 0x1b0c08887d907b2 0x141410681df0d26)) (q (w 0x49e0d285470e0e 0x1b0c493821b0dcd 0x14141ec8475085a 0x141408841498e0e) (w 0x1b9c27986f68223 0x1d720a9c8650eae 0x1b0c0a986ef0e0a 0x4443ec81df0c3a))) (q (q (w 0xa242e3841f0292 0x1c1c3c481a5024e 0x43437e86550996 0x127c24c83f90b3e) (w 0x155418641118102 0x43437e81110dae 0x12641fc859f0102 0x1f9c37e410d893e)) (q (w 0xc9c3b583250dce 0x171a086c789021a 0x4e411c411184e6 0x15f44d789e3031e) (w 0x15ec26583850552 0x43446d82eb0592 0x12641fc859f09fa 0x1f1a086c081093e))))) (q (q (q (q (w 0x1c3404088db0996 0x132c0fd4127821a 0x49c01586fd0caa 0x49e08685050102) (w 0x11b4383826b084d 0x49c187802b0dfa 0x436282810d0e1a 0x16b43e785951105)) (q (w 0xf8c4aa890307f2 0x1184361871102f6 0x1bf432a818508de 0x43428280810056) (w 0xe0a093c43b0832 0x18e418f85c704ee 0x118436187110a62 0x49c46d841908de))) (q (q (w 0x219c1e741278102 0x200c34386f68293 0xac37e84a70dce 0x15d42bb83170b5a) (w 0x54e36b85050b2a 0x4f437b832f0fe1 0x13a437387cf1006 0x19540ba84a70b8e)) (q (w 0x106414781ea827b 0xa243fb418f834a 0x54c09e85c70dde 0x1b5c0d2843b0a72) (w 0x63c37e813d8caa 0x1b5c20c84ef0a72 0x14c427441538abe 0x8fc015816f11b6)))) (q (q (q (w 0xf7409e818f8dfa 0x1064282855f02a6 0x61409e41538876 0x54c0a483dd031e) (w 0x106408685050102 0x49c1fa83f7095a 0xdb41d341278876 0xc5c27485ad078a)) (q (w 0xa242e382ff0b2a 0x13bc29c808103d6 0x127c24c83f90832 0x1b5c0d281270e1a) (w 0x4f608683dd0caa 0x166c36b41498e0e 0x49c38341538d86 0x54c3c4870d1136))) (q (q (w 0x54e36186d70a0a 0x20420c81110279 0xfcc38341118caa 0x1bbc2d685950222) (w 0x1b0c08686d7034a 0x67613683a6831f 0x84c14483d705fe 0x127c24c818f07f2)) (q (w 0x1584303802f0e1a 0x195428280810e0e 0x43436b81a50a8e 0x1d6c42e41b18d86) (w 0x15d42b981530dce 0x12640c7811107f2 0x4f4386842d093e 0x16b2088c1b1024e)))))) (q (q (q (q (q (w 0x240c4aa87cf1066 0x2041ef84190292 0x4f608681110caa 0x13543e780c50e35) (w 0x1c442e085c3085a 0x1bbc2d68a390b2a 0x1c1c36b86550102 0x15920a4c5050ac2)) (q (w 0x1c340a488ad04da 0x4f438385610c0e 0x19542828081021a 0x446088817b0dae) (w 0x44c37381a70199 0x33638a87070626 0x16c37381e104c1 0x1a8c066809b0a4e))) (q (q (w 0x10541d483130ab6 0x1a414285c304fa 0x19540bd83a7083e 0x34202dc7cf0102) (w 0x107c02d80e10092 0xc2a024c2e502f6 0x13a42e3847f078a 0x10dc377405b8102)) (q (w 0x1f3c1d3805b0092 0x382024c17b0caa 0x1c52066c17b018e 0x3a42d681110a9a) (w 0xa1403483870652 0x172c2e385310b2a 0x5ec32a808109d2 0x382068c6f10f9e)))) (q (q (q (w 0xda40bd86ef1276 0x34420f83670dee 0x6da066c6f1019a 0x6543f781b90606) (w 0x114400485e91362 0x177422984230182 0x188c2aa84ef07b6 0x1bdc2e186a30586)) (q (w 0xd9c142828104fa 0x135420f806906d2 0x13ec040818501a2 0x5ec32a82b5074e) (w 0x1c5403a86ef0c06 0x1c2402440d18256 0xe9c040818501a2 0x3460bd8655056a))) (q (q (w 0xd9c1428709070d 0x156c20f830d06d2 0x1d41d380d10d56 0x5ec32a8081056a) (w 0x126066804881a3 0x1414189806d0589 0x26f2066c02b01da 0x2415086ef06a2)) (q (w 0x17442c486d70382 0x3343c481651002 0x4f6001851481d3 0xa3c1ca8147102d) (w 0xc4c0cb85030a8e 0x24f445182e10dae 0x33406982f90e2a 0x43412b85c482a7))))) (q (q (q (q (w 0x65c3b085530b3e 0x251c1d580810832 0x4f43a38445093e 0x54c21882e105be) (w 0x33406982f90a0a 0x3a40e0810a831f 0x1c5429b88010ba2 0x462074c0cd031e)) (q (w 0x2094377418f81ea 0x1b0a0d3c34306a2 0x6c60a38151111a 0x12c40a3878904e1) (w 0xd2c2f3838f0e62 0x6de3618a370dee 0x223437781470565 0x292a0dbc1b7147a))) (q (q (w 0x119c38841b98372 0x6e4004818703c3 0x85c2af8a3d0d86 0xd0c1a882890dde) (w 0x6dc0d8838f072a 0xaa0adc02b02b6 0x47a0adc15b0d5a 0x1e4c0cd418791da)) (q (w 0x1c4425986f710c2 0x6c62fc82df136e 0xac2fc813d02a5 0x2184451413d87be) (w 0x6de19e86c282a7 0x7aa09ec3df027a 0x1f420dcc4ef07ba 0x7ae2f78967093e)))) (q (q (q (w 0x12ba0fdc4670d85 0x1f6a100c8dd0f12 0x28840a9420b8bf2 0x1c441058151103e) (w 0xac361847303f6 0x140a0a9c15b0dae 0xeac29e83d101ae 0x7ee2fc842d088a)) (q (w 0xa3c406835d0db5 0x237416f420b8bf2 0x7ec37b421b8bf2 0x82c23189dd0e22) (w 0x7ec0d886ee83f7 0x54c074820b0436 0x56c36b813d0e0e 0xeb209ec02b0e2a))) (q (q (w 0x1e0424341539282 0xeb437680d70c2e 0x12da06bc42d1236 0x41c373415b830e) (w 0xafc32b8296820f 0x1b6437782bb04b6 0xe3c1c6828900e6 0x1c44021806d0bfa)) (q (w 0x1b0c2a287070016 0x1b5c29c8389009a 0x1b5c0d386e70a8e 0x1eb2005c5470a72) (w 0x1c1a039c04d00da 0xe3c0a38465111a 0x10ec03986d7002e 0x1b4005868d0dde)))))))) (q (q (q (q (q (q (q (w 0x51e373804d0d86 0x244ab803500d1 0x6bc47e8219084a 0x1c1c00a8043032e) (w 0x69c1ee84650876 0x1b5c00b844b028e 0x2c34686ef00e6 0x13436181070dee)) (q (w 0x4f438a86e700da 0x6da005c02b0876 0xf7c00586fd00ea 0x1ce25c811e806b) (w 0xcf2083c78902ea 0x118c27d413d87be 0x9744768444828f 0x2364095806906ca))) (q (q (w 0x1b0c0a38711085a 0x60c37b813d02e6 0x1a7439e82d1032e 0x1bf401a86ef0576) (w 0xf7c01987150016 0x2d437740358e1a 0x2d615e82bb0dee 0x1b0a01ac46d0069)) (q (w 0x4f615386b511d6 0x1bda0a3c8eb0e0d 0x61a183670002 0x13bc292846307a9) (w 0x77c383897703ee 0xdb43bc86ee8307 0x60c0b0839f0686 0xcc2af821f03be)))) (q (q (q (w 0x26c15381970e0e 0x1540004183835e 0x1e240ba811f073e 0x4f438682a70306) (w 0x1c1c0cb803305a6 0x27c434c81af0136 0xb4c0a386c3013e 0x6bc153819f032e)) (q (w 0x11cc39a40018dfa 0xd8c0fa86c3073e 0x5cc3778075046e 0x415e82bb0dee) (w 0x637e81af054e 0x1fcc15d87ab0d85 0xd400082d1002a 0x638a800b0dfa))) (q (q (w 0x2bc42381df0e25 0x1d4377804301c6 0xc4c23884fa806b 0x1a0201ac0350e0e) (w 0xd8c18c413d8686 0xddc4cd41478686 0x1bac515418383ea 0x69e02182f0830f)) (q (w 0x6c61b7837f074d 0x7ee18783050709 0xe9a01fc03f1499 0xdbc105c2b9060a) (w 0xf6210cc69502ee 0x14d2114c52b0396 0xbac1be82c90062 0x1bdc1a286fc846f))))) (q (q (q (q (w 0xc3c1c242398cd2 0x7760ee86f68487 0x10440274245871e 0x92e3a986e6809f) (w 0xeac12bc8b90ec1 0x4cc38a86e9088a 0x223403880e30bf2 0x2922099c043147a)) (q (w 0x5c377425b8702 0x7ea12ec6010c06 0x9ae175836905d2 0x13e40df81d3104d) (w 0x9ce20e85c684e3 0x9de0bd865509d1 0x5ac034836104cd 0x21cc0ff85ce84cf))) (q (q (w 0x3c417a41ff93c2 0x9f61b082f481e3 0xa06160830905ed 0x2082145c17d1229) (w 0x12240b081710892 0xdbc160859882c3 0x100c20f826a851b 0x24e2149c30f0b92)) (q (w 0x47a016c02d126a 0xc3a02cc45f00b2 0x1bc214ac5950112 0xa5e18283830702) (w 0x1f3a159c30b09cd 0x5b41d183a906e2 0x13aa15fc3050672 0xf64227405b80b6)))) (q (q (q (w 0x8be3e7822e858b 0xe12016c0d50059 0x1e240ad40d58642 0xbc6036868c82b7) (w 0xbe61a1864106d1 0xad42aa837f0525 0xbfe298888e8527 0x18e2185c0c7099d)) (q (w 0xa7c1f7830d8702 0xc0c0618798853f 0x1c5a061c8ad0de2 0x21c439a43158612) (w 0x1cd218cc36f0582 0xd8c23c84bb0306 0x100c135418380ea 0xca6182855309a6))) (q (q (w 0xcb63d183790951 0xfe21a2c7a30271 0xc5c369434b8a9e 0x15c0d5808107f2) (w 0x106427484eb0702 0x159c363811686a3 0x23b41e6838100ae 0x23bc4a284e502b6)) (q (w 0x12dc3c4816f11b6 0xbac16482a886a7 0x6a42a387be8553 0xd7427a870686bb) (w 0x1b40d483530e1a 0x1b9a1bbc7150dfa 0xd443e342018402 0xddc100870d11b6)))))) (q (q (q (q (q (w 0xfe2100c6d702de 0x14c402b83d91032 0xbac46d84e5128a 0x151c3838607021a) (w 0x49c2754351834a 0xd4646d83510832 0x1a4001832d0bd9 0xe0404b83cd022e)) (q (w 0x13944a288ed083e 0x1e2425b88ef09d6 0x1bf414783510e1a 0x8040b7871511b6) (w 0xcb403442018dae 0x139420f8381012e 0x1b0a1a8c8db09d6 0x1e0a1bbc6e7009a))) (q (q (w 0x21140f0438f8512 0x1c343c486e70eb6 0x1bf4361804d08de 0x19c18642018402) (w 0x8de27e8236861b 0x12aa1c8c5ef0395 0xf3e18b838109aa 0xd0436982ad07f1)) (q (w 0x12141c182d70592 0xd2e255834a87a3 0xf8e16483170395 0x3ec272890702fd) (w 0xf8c1fc82d70932 0x14c4267842d1226 0xee4156840e81f7 0x1dc1a5831707f2)))) (q (q (q (w 0x106409b817f00ae 0x17e406f407791de 0xc24078831081bf 0x3c616087a3068a) (w 0x1b9c38681a903a1 0x74637e87150402 0x1ec4265840713a9 0xbac18785530942)) (q (w 0xf9602b84e0855b 0x1b4c1f5c01f0c4a 0x9c0dc82ac87db 0xc3c18485ac804f) (w 0x1e8c0e583bf0b2a 0x1a3a0dcc5310116 0x115431283f9018a 0x22c0e585ef05ae))) (q (q (w 0xf6a062c3e30a62 0xc3c2d6888f0c72 0xab62988595063e 0x3142f0810505bd) (w 0x109c0dc82ad0396 0x236c0e8870d0402 0x72e386846f0d86 0x14d415489490d11)) (q (w 0x3c20e8c3d905d6 0x1ec05f810501fe 0x3fe10182c11146 0x3fc17080bf01bd) (w 0x1ee2fc82c100f6 0x37e38a88770dcd 0x236c1a287250ded 0x1c1c4a488ee81ff))))) (q (q (q (q (w 0xc5c18f83351232 0xc2c38880ff11b6 0x7bc0d480df0dde 0x1bf40e582010dce) (w 0x8dc1fc40df8e2a 0x106420a83d90ac2 0x3fe46d85c70b86 0x16fc51c82eb0fbd)) (q (w 0x13a438383d907f2 0x59c1c0830d1226 0x31438880ff07de 0x17e422e87150c4a) (w 0x3fe14a88db05ca 0x434196891906a1 0x236c38a884b05d6 0x7be2a9852c82cf))) (q (q (w 0xb8c011818b03a2 0x43434484410e8e 0x774161873905d6 0x17e40b386f7020a) (w 0x1c5414a88db05ca 0xf8c48983f882cf 0x236c07f81670a62 0x72c06f85f908ba)) (q (w 0x1ea07fc2010dfa 0x17e422e86ef11b6 0x80406f80ff00f7 0x228a06fc1cb0dfa) (w 0x16541a240ff8662 0x62e2b4859c82cf 0x1de02b849100ed 0x107c1a5805707a1)))) (q (q (q (w 0x7461b0834100d2 0x1dc489894709c1 0x153c0bf40778832 0xba41c0849f128a) (w 0x72c10083850706 0x9120bfc1d101be 0x54407f88a30626 0x15fc3c140ff8d86)) (q (w 0x18cc17584cb0aa6 0x1bbc14a849d0e0e 0x1b0c14781a50a8e 0xddc07f88db0e2a) (w 0x80437e80df0396 0x3fc160817e81ff 0xcd403b870681ff 0x3ec38880ff062e))) (q (q (w 0x1c5406f81cb0402 0x9c109407791b6 0x83438381df0832 0x151c36180fb093a) (w 0x236c1478715034a 0x1bf40e580df00ee 0x982013c6d70402 0x7d413e4077900e)) (q (w 0xc3c186805081bf 0x6bc05140ff8832 0x37e16080de8147 0x5fe0e188dd05b5) (w 0xaac20c83eb0c5d 0x5e60bc869e8387 0xc3c03483db04b5 0x70c0628179063e))))))) (q (q (q (q (q (q (w 0x9c02288db0a62 0x4960368124808b 0x1c3423780450d85 0x3fe46d80fe808b) (w 0x44e37386350225 0x236c20c831f00a1 0x10c44689571232 0x9c0e2870700a3)) (q (w 0x236c09384e2838b 0x714298846d0e0e 0x1b0c022870d0e2a 0xd4c022c70d08de) (w 0x110c26a83ec824f 0xe0c2ef85eb0702 0xfb20e2c8db070a 0xde41b98069083e))) (q (q (w 0x71646d87a3038a 0x9d42ce818b0d15 0x77c26884ef03da 0x71437b81dd029a) (w 0xb4c04c86650d62 0xcd4431819f0366 0x180c172871107b2 0x53638382bb00da)) (q (w 0x51406283db061d 0x49c46d81c3029a 0x1bf401387150dce 0x1bf438a8113008a) (w 0xf0404089b0818b 0x1364164837b0706 0x39c4a4891909be 0x17e40a782cb0886)))) (q (q (q (w 0x1dca093c045004e 0x49c06286ef01be 0x13c437b40c5804e 0x49e2fc84c681bf) (w 0x8e2062c0c50d85 0x1e242fc8845146e 0x314069804d0dce 0x7820a6c6fd008a)) (q (w 0x1140a688db01f6 0x49a07dc0c501a6 0x2441884127829e 0x209440781930012) (w 0x1e8c18482810be6 0x228c0938753020a 0x17e41608217029e 0x13407d86e70dde))) (q (q (w 0x11437e8027018a 0x11639a83a4804f 0x16a048c23b0519 0xda420f81790a62) (w 0x3160bd837f06e2 0x20f207dc49f1289 0x1f3c0624127814e 0x316361802706e2)) (q (w 0x1b0c0628295052d 0xe92062c0270dae 0x11220a6c1750136 0xb041b783a70a1e) (w 0xdfc36186ef02f6 0x139a0bcc0c5004e 0x1bc414b83810b72 0x5ec1b783a70222))))) (q (q (q (q (w 0x3140bc86c30dde 0x316013837f0e2a 0x1120bcc41b0679 0x14c40f04045866e) (w 0xdfc0bc83688317 0x64c14a83828327 0xdfc377818b0327 0x70e06286d7004e)) (q (w 0xc040b987a30089 0xe04224814d1076 0x244373836f018a 0x116013837f0386) (w 0xc4c18e817500b1 0xaf4503870d05a2 0xb5c16486f707f2 0x6a402284ff0f46))) (q (q (w 0xdfc0e180910dce 0x31436b8715004e 0x1660c580c4808b 0x1b5c1bf81930ddd) (w 0xc7c20a85008123 0xb5c16483f90222 0x2441b784ff0706 0x1c54062804500b2)) (q (w 0xe92022c02706fe 0xa6a02cc175065e 0x279c36140138026 0x5f41a187111072) (w 0x1bbc19086f70586 0xf44b5409186d2 0x3140bc86c2818b 0xda414580910a62)))) (q (q (q (w 0x246013804506fe 0x3161bf817b10bd 0x1cd20a6c37f10bd 0x14c41c1814d063e) (w 0x31436184670e22 0x9c022837f0122 0xc6415a81b08123 0x9e01380450122)) (q (w 0xbac2f940458cb2 0x52048c4ed09de 0x1b40d4854708e2 0x10ec01387150dce) (w 0x17c421682f2818b 0x27ec495850a829b 0xbac21d84350122 0x7bc0a641798f46))) (q (q (w 0x77c14a81790be2 0x27dc10682eb0dee 0x86c14781a51096 0x1c542a386ef0bf2) (w 0x142c1d58444829b 0x46c29e8091032e 0x277451086f70f46 0x17e4377814d02aa)) (q (w 0x24638a8547004e 0x46e10689050719 0x140c10880bf1045 0x46c14788dd10c2) (w 0x228c1708313032e 0x17e42a380910582 0x9c38a86c3018a 0x24636b86fd008a)))))) (q (q (q (q (q (w 0x2460488473004d 0x90a062c49508f9 0x10c4ad411b85d6 0x11c40558707058e) (w 0x1a740cb81b3033e 0x5fc373806d023a 0xaac21d86c304ba 0x1c1c0848a188157)) (q (w 0xd3c2ce414d88e2 0x2e42928523089a 0x157c11081df108e 0x1c1c354867b0086) (w 0xd34238865f0cc2 0x65c0d9819f0132 0xaec08e869d024a 0x13bc361825d00da))) (q (q (w 0xe437341258a72 0x5344ee86f7024a 0xe615586c30156 0x3bc0fc854b0251) (w 0x5c22582c1061e 0x540cb82fc802f 0x5c29c84710e0e 0x1bbc3a986e700da)) (q (w 0x1b0c022843b0072 0x1bf404880270e2a 0x11bc125870c802f 0x24437e8017009a) (w 0x5ac0af8068802f 0x1f2c18a86f68073 0x202c08986ef03f2 0x1964373843b035e)))) (q (q (q (w 0x3be52680268157 0x4cc44681310071 0x2ac0228a4d0086 0x1bf404880170e2a) (w 0xe601383b3004e 0x24401380ab0e29 0x1ed410240ab802e 0x4fc09a80dc8227)) (q (w 0x12d4102852881bb 0x894032841d0082 0x100415b8181094a 0x223451e89570946) (w 0x1964021855f0bf2 0x24400b80390156 0x3bc01383b3004e 0x562348014802f))) (q (q (w 0x170a00bc0170df9 0x8140cb831f1222 0xad4182855f11d6 0x1c5400b804300ea) (w 0xe9c28787ce8073 0x1b5c3fc86ee8083 0x6bc3e482d1048e 0x24638a86e70e02)) (q (w 0x244160836f0081 0x5c01c816d060a 0x82c28780688083 0x2461b782c11456) (w 0x5201cc0390dad 0x69429c8027064e 0x1f3c13940ab8e2a 0x1b9a092c37106d2))))) (q (q (q (q (w 0x242055c3df0156 0x2ac01c4129863e 0xafc00b40418082 0xdc411783688157) (w 0xd6405b812e8263 0x2de10681990296 0xb242e3841307f1 0xcfc19183850f9e)) (q (w 0xe0c05b87110116 0x15fc2c081250dee 0x2240f482950e56 0x2de18281a50a72) (w 0xe0c03382d70999 0xfc40488129070a 0x2dc37782c106de 0xe42ff830509e6))) (q (q (w 0x5c01387150156 0xa941d340398082 0xe8446383a28083 0xe407740678262) (w 0x2ae04f89f28073 0xe8c1d0813704f1 0xc8419780d5077e 0x5c41b440b78f46)) (q (w 0x9a077c3a10752 0x61a01cc0390766 0x46a092c9570eda 0xca4383411b8d42) (w 0xbac0fd83710f9e 0x46c1354129861e 0xca43e782b906e2 0x35208dc30f060a)))) (q (q (q (w 0xc840fd40d58f46 0x5c27886f70f46 0x1b9c38a803905d6 0x155c09280e6825f) (w 0x287400441258086 0x89c1ec81c905b2 0x1fc3ef84fd0752 0x275413582e90106)) (q (w 0xca42e184030b92 0x23841878555056a 0x5c01c82eb060a 0xca2041c6d7025e) (w 0xbac0078553071e 0x1c542a381a5040e 0x20c01c830f002e 0x1a6c25880c4801f))) (q (q (w 0x3941a183590706 0xec42e985d701d6 0x12c28688e70e52 0x1c1c0c4804f06ae) (w 0x694007870d0236 0xafc3b587150a8e 0x1bbc16180830c06 0x1bdc013812f0432)) (q (w 0xbac182830f01aa 0x9aa007c039002e 0x154c1dd85c10826 0x171a025c30f060a) (w 0xe641cb80e700fe 0x13e182806706d2 0x13c0fd85ef091d 0x1c1c236875b0e1a))))))))) (q (q (q (q (q (q (q (q (w 0xbac007857f0096 0xe400b830f025e 0x1422007c0270766 0xdc41b4844900aa) (w 0x3c00b809b0642 0x26c153853e8073 0x13e04d81608097 0x26c36b82a701dd)) (q (w 0x22bc18986c48107 0xbe437740c58d3a 0x5b404d80750976 0x280c312803881cb) (w 0xe941b48055023e 0x3940b6809b0b26 0x5c00780450dce 0x13f41be852c8073))) (q (q (w 0xc1401c40e585d6 0x3c0414039802e 0xc1400b4083802e 0xfcc01440838106) (w 0xa617282070b5a 0x102409083570059 0x2dc14484490dee 0xc1404d803301de)) (q (w 0x20f4050802905d6 0x25840d485470712 0x13a014c6e70d86 0x20c01486ef060a) (w 0x1c5400780170072 0x1b3c45b86f68053 0x5c014800f060a 0x220c220402d8dce)))) (q (q (q (w 0x9542e3842107fe 0xe9c515831f050e 0xa9c10e803d06d2 0x6d405c403980ce) (w 0x196c33c803903be 0xbf4383869d0132 0x1d437782bb0066 0xc740cf81b3032e)) (q (w 0x1b5c36186cf0dee 0x18c13540338dce 0xc3c2aa840300fa 0x1b5c36182a70066) (w 0x1b0c01683050dce 0x1140148715004e 0xe82016c017001e 0x11e418286d7054e))) (q (q (w 0x5c01683010642 0xb601486e7001e 0x1b0c37386cf0a35 0xa40168473060a) (w 0x3c00b80270e2a 0x1b0c11d80668053 0x5c0078029060a 0x32007c02708e6)) (q (w 0x360d4854707c2 0x8ec0bf88a30da1 0x9e1828066802f 0xa6501848b0231) (w 0x1bf2016c28900b1 0x1b5a019c00f0016 0xd439e403980ea 0xe438087150dae))))) (q (q (q (q (w 0x13e1d980458066 0x1bdc1d8806b11d1 0xb4427887610626 0x1c343c488ef0e0e) (w 0x5d40d782bb140e 0xcbc06f40678caa 0x1b5c03386ef0ce2 0x1c5402786c30dfa)) (q (w 0x19e022800f0016 0x41a035c0a30e29 0x1c3417382d10626 0x1bf405a81af00d6) (w 0x1c54086800f0016 0x1bbc2e6867080d7 0x1bf436b80b500d6 0x114033804f0d86))) (q (q (w 0x3c0058715035e 0x8340ef8268808b 0xd8c1cf82890f9e 0x1bbc0b686f7065e) (w 0x151c069800d0066 0xecc38a81af1006 0xeb401486ec809f 0x11a43868029949a)) (q (w 0x1bdc231832f0e22 0x5b4027800f1006 0x932027c3b30066 0x1bf440186f7065e) (w 0x3c0058045009e 0x49436b40458dce 0x14e42a285470e0e 0x11c400a404f8e2a)))) (q (q (q (w 0xc9c38a81af009e 0x561d980450066 0xf5414880110cd5 0x543734011841e) (w 0xd0c0098366802b 0xad437783030eba 0x1bba009c07509f6 0x13e36b832710ca)) (q (w 0x25c02787050185 0x1c3427584e5083e 0x1b5c14c870706ba 0xc9c38a86550222) (w 0x1bf4022801302f6 0x4e00a800f0016 0x11436182530e29 0x24f2009c6e70026))) (q (q (w 0x1c4416580e30182 0x1c34361814f08c6 0x5600984690eb6 0xcac36b809d0ded) (w 0x22d400887f8808b 0x6940f4876107c2 0x1c5423186d70a72 0x13e51186ee8023)) (q (w 0x24841048a3f1059 0x1c4421680f7088a 0x3c23180110e1a 0xcc361804f0eb6) (w 0x460098469002a 0x4200ac6231021 0xebc12b401188e6 0x178c2f089ae809f)))))) (q (q (q (q (q (w 0x1a429d804f0afe 0x139420f83f9098a 0x5ec3eb84eb128a 0x1c1c32a82b50eba) (w 0x1c42027c0d10532 0xb0c277804f0e4e 0x13cc37b80750dde 0x404415404f8caa)) (q (w 0x139435184c50012 0x17ac3ef40678fae 0xdc00480bd012a 0x4ec273841501ba) (w 0x116c1c38143027e 0x1554470806707b2 0xce414c875d009e 0x13ec06882b500ea))) (q (q (w 0x188c0bd85fd0e2a 0x3c32a84f30dee 0x44414c87c6806f 0x4c3618715006e) (w 0x3c008800b0dfa 0x13e0a782ca806f 0x44414c899d0881 0x1c3407d80e7009e)) (q (w 0x1b0c0bd80370eb6 0x1bf432a80130e2a 0xde008800f0016 0x10fc1e2404f88de) (w 0x23bc27083b902d2 0x61400284b50ad6 0x4c00784190b06 0x92002c0110caa)))) (q (q (q (w 0x2a44b1847b0162 0xd6c41c80150f7a 0x5631185fd0586 0x3ec0f8834707f1) (w 0x12f40be87230012 0x186c3a48795042a 0x960a782170caa 0xfdc25a842b0175)) (q (w 0x9bc4214067801e 0x7424f826d00be 0x107c03383c509ce 0xe9c382836d06d6) (w 0x195415a85a1001e 0x4c10b801107ae 0x1dc410a80ce803b 0x9400e81690e6a))) (q (q (w 0xf6c00c80150dde 0x1bdc069871509de 0x195415a85a10ed6 0x1438380370fce) (w 0x4c027875b0e1a 0x44007800b0dfa 0x20e407b8710800b 0xdc161835b021a)) (q (w 0x13c38687e70dee 0x2c37e80050e2a 0x560098011001e 0x36413682591365) (w 0x1bbc1eb814f104a 0x1c340028555002a 0x2c37e8013009e 0x171a002c011001e))))) (q (q (q (q (w 0x69404485951222 0xf9c4d940158e2a 0x1f3c00a86ef06d6 0x106447781690e6a) (w 0x1b5c38a81110caa 0x1c3401b80d3000a 0x3c00586fd009e 0x1c4200ac0130022)) (q (w 0x170c21f859504ea 0x12742bf83ab0512 0x1c1c2b087c90ec2 0x44432a84ef002a) (w 0x1436b81a5006e 0x13c386875b0e2a 0x44007800b0dfa 0xb9c19e40138026))) (q (q (w 0xdc00281110026 0x1c54008800b0dfa 0x1e244774005801e 0x2232008c65502ea) (w 0xd7c334401382da 0x3a00ac6f706b6 0x115c22840198b56 0xc0404d401d90d2)) (q (w 0x1a5c37386710306 0x3143884025800a 0x20431284e1097a 0x10640088185013e) (w 0x1a5c37386550b26 0x6dc01286ef000a 0xf3422040258d86 0x34407d82990d46)))) (q (q (q (w 0x1b5c32a802502f6 0x96007800b0dfa 0xde176859f0cf9 0x1404d816f02b5) (w 0x17e21b875c809f 0x247200ac0150ddd 0x5cc1264067817e 0x6a400288b70602)) (q (w 0x26c083406b8e2a 0x94361800500d6 0x1c54183802480d7 0xcda03ec6c3013e) (w 0xd8c12f836503d6 0x9403e851b08f2 0x4403580050e2a 0x1a5c373401180d6))) (q (q (w 0x46002801100d7 0x13ac24c814903c9 0x1c541578367083e 0x5ec07d8025040e) (w 0x146c00286550022 0x14012806b0e2a 0x1d74024843880fb 0x440bd807d119a)) (q (w 0x12600286550b26 0x187c2ca805f0b59 0x126404083f90b8e 0x3ec02482990832) (w 0x81c00285930caa 0x96008817b004a 0x443c48299009d 0x64008c033004a))))))) (q (q (q (q (q (q (w 0xd9c17d87788033 0x1b5c15384bb0686 0xc4c18e81970dee 0x29c0bd869d0ef6) (w 0x1400c80390dde 0x49c38a40258dce 0x1bbc4aa87108073 0x11b438384610072)) (q (w 0x9601280190dce 0x9201cc5950da5 0xac400c80050a4e 0x96008870c8033) (w 0x8ac15840198032 0x1404d85930caa 0x4401586fd0032 0x11a4008c025001e))) (q (q (w 0x9623180108033 0x5b438680290e21 0x3c002809b0032 0xa636180250022) (w 0x1b9a015c6590021 0x1c543778697001a 0x126014802b000a 0xb2c03985df0039)) (q (w 0x4c21683db01ce 0x4400786cd0dca 0x4e0b680050136 0xaec36b813d0975) (w 0x5c37784630026 0x64008816d0092 0x3c30280050136 0x4e36180290056)))) (q (q (q (w 0x40c001800703b5 0x15408f81151406 0xe7c1b5870506da 0xa7401586970b26) (w 0x1404d816d00ea 0x42001c6c30026 0xcc001800788e6 0x4e002806a8007)) (q (w 0x3a003c0070d85 0xca00bc01101ae 0xd4000401d8026 0x42438385450003) (w 0x118c388800f0e2a 0x1b5a014c6d70022 0x1c5401485390002 0x600e8007001e))) (q (q (w 0x122c29983431149 0xeb43768017015e 0x5e008800f0e86 0x1c1a014c4710021) (w 0x442318711002e 0x1c069800d0052 0x1c54002851b08f2 0x1bbc001801d0002)) (q (w 0x1ccc19d40018dfa 0x1d440980c70542 0x2cc28d86d6801b 0x1d438a8003000a) (w 0x1600380010026 0xf6c28d83df0159 0x1c5422588fb1142 0x3c2fe80030032))))) (q (q (q (q (w 0xc01287108007 0x400380050026 0x3a000c02b0066 0x2422000c0010016) (w 0x134c50783d9067e 0x14ac1e080650572 0xc1413582e90a5a 0x15341ba82eb061e)) (q (w 0x170a001c00109ee 0x15345008593073a 0xfa2002c0010caa 0x13dc2a683750fbe) (w 0x2003c00105d6 0x1534214400b82ca 0x1a44000400f8002 0xf64218846a8023))) (q (q (w 0xba429588570be6 0x17d42a6830f06ea 0x4e00082eb09ee 0x1fea00bc58d0001) (w 0x229c3b680c103ee 0x40b6812b01c2 0xf640f987dc8033 0x131c00c85eb13ca)) (q (w 0x13dc2a887e30bea 0xc0a00ec00100e2 0xc3c182802701aa 0x3e4296402585d6) (w 0x2804187875106ea 0xbac27b85f50a9a 0x235400040278002 0x167c427808c8053)))) (q (q (q (w 0x70408589490f22 0x13dc2a6890903aa 0x17d422e863d0016 0x18f4000402b8002) (w 0xcac2bc86f68067 0x118c38880290c2e 0x13dc2a680030056 0x1b9c000800b0dde)) (q (w 0x130c35b86f6806b 0x10b430b8209088a 0x4c23187930e22 0x1bbc2fa86910056) (w 0x400586d70066 0xae37380350dfa 0xce00084050075 0x17d401ac42f0c31))) (q (q (w 0x12341fc40498002 0x8c43ef80bf0ebe 0xdd42c68a0107b2 0x1d0427b85f50a9a) (w 0x1f543c7404f8002 0x15342fa83bd121a 0x17d400040558002 0x1ae2ae800080bf)) (q (w 0x2039c3bd0001 0x156c000407d8bee 0x25650080008107 0x204bc7870001) (w 0xf2400040998a26 0x28e28880008143 0x2054c5590001 0x75400040ad8382)))))) (q (q (q (q (q (w 0x2c60e68000815f 0x2059c1bb0001 0x161c00040b78a32 0x2ee3f180008173) (w 0x2060c3b70001 0xb7400040c38b1e 0x33e4d38000818b 0x206ac9c30001)) (q (w 0xf0c00040d79416 0x376517800081b3 0x206fc8b10001 0x116400040e387f6) (w 0x3ae128800081cf 0x2077c5850001 0x19dc00040f792e2 0x3ee2a6800081f3))) (q (q (w 0x2080c73b0001 0x1d14000410393fa 0x42627b8000820f 0x2064c0c90001) (w 0x1f54000410b8d82 0x4461168000821b 0x208cc7850001 0x58c000411b831a)) (q (w 0x4864848000823f 0x2092c58b0001 0x286c0004127921a 0x4be11180008257) (w 0x2091c1230001 0x93c000403b8076 0x4ce2b180008263 0x209ac78f0001)))) (q (q (q (w 0x9240004137837e 0x4fe0e98000827b 0x20a1c4770001 0x145c00040f381e6) (w 0x52e46b80008293 0x20a6c1c70001 0x11c000414f8efa 0x5562d28000808f)) (q (w 0x20adc3b50001 0x1c3c000407180e2 0x5863a8800082bf 0x20b1c1bd0001) (w 0x8d400041658d56 0x5c61c9800082d7 0x20abc1570001 0x18ec000406180c2))) (q (q (w 0x5fe29b800082f3 0x20c0c3750001 0x1474000418384e2 0x4b60968000830f) (w 0x1cb2000c8c10001 0x35400489e502ba 0x1cc09381710246 0x48e07d810900be)) (q (w 0x17c05080af016d 0x2401f80668143 0x2840db82e1015a 0x42402f80fb0246) (w 0xfe01586e70e82 0x4842d380350479 0x7f43c68195001e 0x1d04084805f015a))))) (q (q (q (q (w 0x214a01ac01101f6 0x279436b818712ce 0x48c01a80a10076 0x17c07d80110302) (w 0x4c37e87410212 0x4e01586e7007e 0x17ca015c017036d 0x1c4437b861701de)) (q (w 0x42402f8463011e 0x16201ac42f0026 0x1f8400a8711028e 0x1bbc15d805f05a6) (w 0x1cfc36b82b50d86 0xc9c42640158576 0x1bdc4b388568077 0x118c38886170af2))) (q (q (w 0x3ec084818100be 0x195400a86ee807f 0x93437b401582fe 0x54189831b00b3) (w 0xac01d86ef007e 0x4c37782bb0d86 0x2405e8068802b 0x89c41f81f3007a)) (q (w 0x2ec0c0800f043e 0xad402f810901f6 0x27fc0b58a40801f 0x17c07d8181012a) (w 0x5c10486f70212 0x1c4421680dd0c2e 0x3c36b402b88c6 0x2dc01a83270e7e)))) (q (q (q (w 0xaec084805f0242 0x75a007c0fb0026 0x259c193812b0032 0x17c10486f705a2) (w 0x37430b82bb059a 0xac2318711085a 0x54c06b4035832e 0x60401a800e8077)) (q (w 0x4c015810901f6 0x3e23187110076 0x482015c6ef000a 0x42402f80fb08ba) (w 0x40c05182c4806b 0x1e2425b88450bd6 0x42402f801d098e 0x7419382d0803b))) (q (q (w 0xd40cb86ef0576 0x54377800f0056 0x13437e400f8026 0x4c00786c3002b) (w 0x1bbc17886fc803b 0x392007c013001e 0x364164837d0062 0x42402f86250132)) (q (w 0xf8c1ec402b829e 0x60446d800707d2 0xb5c09440078212 0x1b0c02686fd01aa) (w 0xf62018c3df024e 0xf0429580d5067e 0x3ec09e82e9010a 0xbac0848305061e)))))))) (q (q (q (q (q (q (w 0x1bf400e805f0062 0xc63618013009a 0x1bf401882930005 0x743618013009a) (w 0xc620286fc803b 0x200c37b804901a9 0xc43a081090dae 0x7400b8127009a)) (q (w 0x32c06c40318d86 0x4dc2cf8023006b 0x6040b080850132 0x1d0402f810901f6) (w 0x4c01887ba8047 0xee08d83f88063 0x1bdc07d81810092 0x1437e403f9006))) (q (q (w 0x16009804d0062 0x49c04c803507b1 0xc63a0805f0212 0xb343a08109007d) (w 0x13437e80330dae 0x4c00e800500be 0x3450c40058d86 0x16a00ec00500be)) (q (w 0xbd432a841f0572 0x19c1c5800903fa 0x1a540318177003a 0x14007800d0e82) (w 0x52c170400d80be 0x5c011401d80be 0x111c002804f012a 0x172a011c00d001e)))) (q (q (q (w 0xfbc42284d709aa 0x31c216805308aa 0x17c07d804f012a 0x3c01180050e82) (w 0x1403880608047 0x75c0fe81788067 0x374243812107f2 0x17c063842d08aa)) (q (w 0x6040198741000a 0xea01ac0fb0212 0x17c08480fb0302 0x18fc37b803b8092) (w 0xb3401986fd0dae 0x1d0400680230026 0x4c2006c109001e 0x154c083802b085e))) (q (q (w 0x4bc00b8026801f 0x3ec003401780be 0x5e0068016800f 0x3400b800f000d) (w 0xf640128018800f 0x3ec001852b00e2 0xbac0028109061e 0x1c0068013059a)) (q (w 0x17c03880868007 0x3ec01d81090a56 0x1e8c1758109061e 0x14ac1748086800b) (w 0x42418780fb0302 0x12007c2eb00be 0x1c40074005859a 0x140ee88910dae))))) (q (q (q (q (w 0x3400180130dfa 0xc40044003800e 0x14ac174813f0306 0x60404a81610f1a) (w 0x17c084830f01f6 0x16001800d05d6 0x14ac01a805507b1 0xbac084830f01f6)) (q (w 0xc0028013059a 0x841324003801a 0xc32c40058182 0x52408883ca800f) (w 0x5340018555054e 0x841fa8076801b 0xa9c0a4800d043e 0x360018555029e))) (q (q (w 0x1bf2007c003047d 0x1c0c24013819a 0x20420c860c802f 0x1c00b85550caa) (w 0x6603680ec802f 0x5c011c6e70dfa 0x3fc00740178006 0x6a00bc007002e)) (q (w 0xcbc27d80170006 0x11bc35d4025800e 0x3e2013c0030dc6 0xc6c528402b8136) (w 0x1b0c37786f70056 0x5c00180270e1a 0x57c3854027804a 0xd241ec402b8c2e)))) (q (q (q (w 0x33c0fb852b070e 0x16cc06d810101be 0x53c04d804b0976 0xc084800d054e) (w 0x45a006c1750aaa 0xe1c031813b00ba 0x44401583d908b6 0xad406883a702b6)) (q (w 0x340ba85550caa 0x5c0038025004e 0x8a2006c0030046 0xbac084830f11b6) (w 0x236c09282e8804b 0x942f08109061e 0x155400b800d004b 0x2542e5400d800e))) (q (q (w 0x5e32a84190b26 0x2541d2886b0b85 0x9e07d86550b26 0x188c20f83670ded) (w 0x25401385cb0742 0x1c07d86550b26 0x1c199809b02ea 0x1cfc1208058804f)) (q (w 0x1bbc36b82bb0982 0x1c37380270e1a 0xc011800d0006 0x9e07d8024801b) (w 0x236c477801f0995 0x1b0c0b78027061e 0x1c006870d08de 0xc9c528400d8006)))))) (q (q (w 0x15540d386c3002e 0x73a00fc0030e1a 0x1d8c01083cb08f2 0x254073803701f2) (w 0x42432a80c302b6 0xa9c0a785550006 0xc00c86fd003e 0x7c19382d2803f)) (w 0x1bbc37e80b5014e 0x6400680070e1a 0xfc0030dce 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15234908292),(1,1744998),(2,584377824062557448788749090860),(3,835681),(5,14295670953),(6,100067638558748),(7,1245286),(8,12147540012),(9,14228652159),(10,12885336089),(11,1044945627421343788),(12,116556755902517),(13,14228717720),(14,14295670828),(15,819754099570368614),(16,116561655931021),(17,116561118920831),(18,1044945073169285216),(20,1540277),(22,77378373754335459048562716),(28,9445795929611163263020),(32,1153027620231045280),(34,7121294492298537394231),(35,7379566928677790097504),(40,905316444102705248),(43,122610244370528),(46,918813498284212269),(47,2007253),(48,900820542130692198),(53,15638012073),(55,3136216737648344375321),(57,14295834821),(58,106115154387097),(60,8781713156155114659981),(61,35394590058602360987787927680123846685),(62,2007221),(64,15906611296),(65,1908905),(68,60480052191273),(69,16577650814),(70,1071984269495500896),(72,869295345074643070),(73,117661972979867),(74,1941548),(75,127558516908076),(78,56628808704041),(82,571992890361061405),(84,1908937),(85,247727119583649817),(86,12148056227),(87,12148056197),(88,11342749829),(89,11342749859),(92,1941739),(98,12617949347),(100,1482885),(104,995401631863611488),(106,1941722),(108,128657491927237),(113,15839437001),(115,13154721836),(116,815235653717196865),(117,140753461944521),(118,116556755902524),(120,9445575239485258448941),(121,16577273900),(122,102814740275228),(123,1482921),(125,1908838),(126,986391685037711405),(129,14765695177),(130,864795044786577437),(132,1859686),(133,12617949317),(134,134156191072452),(135,7121298996997542584416),(136,1044931881915850885),(137,70124745013636549728862311),(138,846764701211787292),(140,824251650810118246),(142,35737819324452),(143,140753260642406),(144,1044959372995371172),(150,70126036420842893163659396),(153,12953493548),(154,130307833110729),(156,9445858996500567613566),(160,122606285217945),(161,1153051260469248096),(162,968391031161602144),(165,12148056108),(167,11342749740),(170,14295834805),(171,70125113998060367526019168),(173,1153049061714428000),(177,134156190556324),(178,1153051260939149481),(179,1153024321225998447),(180,106113677910112),(182,106113677860892),(183,88520954478620),(185,106115556130860),(186,106113677393948),(189,106113677860960),(190,106113677795424),(191,14295834720),(194,1062960025931423840),(199,8117414171977224183836),(200,9224480056517621768355),(205,103916399665180),(206,5192881236358189160162139435171936),(209,3837138964855463813125),(213,121509792972828),(214,7379521880584875040900),(219,1638552),(220,9445701342474787602528),(236,1067474621144481888),(243,4685941425712683933737),(254,100616522457190),(255,609127254603071724156160729190),(257,6752323574879898247233),(269,117110135423004),(281,3837125451857222901777),(286,1053944579064422445),(287,1736856),(305,100615448076312),(307,55314296810613881439043612),(310,71335183515813066667647072),(315,999913479438803040),(317,102258138521641),(320,102816619348094),(330,131400095686697),(332,990902431893364832),(335,77378668843675153561550892),(345,633897541549340921010334974048),(352,16577388670),(356,16846250110),(359,7121285486197787590700),(375,797228950245154852),(383,7932991765036909183072),(385,851282596234371101),(386,17248559230),(391,16040050790),(395,16040943742),(412,106115557138460),(414,1638425),(436,106115691053182),(439,106115691372670),(447,141300197212256),(456,9445804940662265593952),(473,1245281),(483,1736729),(487,77379923429475132065447980),(493,13423403111),(494,14362927207),(498,9445723878067794853984),(500,1053954471447281760),(524,14027399264),(527,14026940512),(533,1076488965479981159),(537,9076897086833689804947),(558,134155117174880),(578,9224444015624162623584),(591,121510330736736),(598,995415378645057565),(606,122610245099616),(608,7121294439514395549737),(610,122609976205408),(626,1153043565162791008),(627,9445732885816805687392),(637,869298093518168160),(655,9076622335366153789543),(664,122609975935072),(676,42540042523427078370521400097104519264),(681,15638012006),(705,1071967225186164832),(712,105557210341421),(713,12953460780),(719,16040943718),(724,39715433032384132140569281051145478247),(749,1108003719121936531),(754,584362711161498060632718368812),(765,954832944353353757),(777,100616656592981),(793,3800322043399536713764),(794,98960409075757),(807,1753288),(810,17248559200),(812,1736801),(817,217706389553168),(824,869298094457823328),(842,869295343665283174),(846,32989040254996),(874,109962437927015),(896,12214247475),(898,106115691372688),(922,106114550341728),(927,270245118056177705),(928,16577388646),(932,1108007568553976006),(933,14362935448),(942,869299193499557984),(946,238715522013962260),(947,15235457220),(951,497702676322282763787742650413),(953,824254400663068768),(955,102816485244956),(964,121510329843740),(966,1071984266945257574),(971,7010586999660775391376),(977,16845856894),(980,1098999269652971652),(995,1638485),(999,12953460894),(1001,9445723878068265287776),(1003,9445723878068264894560),(1005,1098996520873361436),(1015,128657692295196),(1025,32439150157865),(1030,571992890763747369),(1039,571992890763616281),(1044,436884902009765917),(1056,138001461469350),(1058,134155184300245),(1071,1153027620230996128),(1072,103915996004396),(1074,270246217769132073),(1075,1044956623343788230),(1081,824246703007883400),(1085,9445602263833278414911),(1087,463904850171043881),(1091,752166013118111794),(1110,1153027620096893081),(1133,17248010336),(1140,7121298999746523037792),(1153,9445701354021337686112),(1163,436884902143983641),(1191,292758717542408217),(1192,77379960377012525682901136),(1210,117658147291287),(1250,756640475553046560),(1266,117112149655684),(1313,102258943959085),(1318,1638497),(1319,218262923395076),(1320,382838957366747161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481078 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xc00c80170df9 0xc9c43240278aa6 0x9e37786d7004e 0x3ec2c980950009) (w 0x1d9416a81970006 0x29c15d80270982 0x1c3437786fd0dae 0xc0038019003e)) (q (w 0xfa2002c6e7001a 0x9420c80eb023e 0x3618780fb11b6 0x55a002c007000a) (w 0xc38687c701f6 0x107c03c401f801e 0x6ac3f7805d0b3e 0x3f40c7811501aa))) (q (q (w 0x314085800901ea 0x25c2fd8a4302de 0x8fc076831301f6 0xc084801f0dfa) (w 0x1c0068005000e 0x1c3413180e0800b 0x5b400280d30006 0x674456401f801e)) (q (w 0x3ec32a80950b26 0x1b5c053876502f6 0xc00386e70e1a 0x7c007800500ea) (w 0x1840218118800f 0x1c0018022803f 0xc32c800c800f 0x3b437e4007800e)))) (q (q (q (w 0xc16f83130672 0x382006c00700fa 0x80c1338009017e 0x7c064800d0dfa) (w 0xb7c19c82e1015a 0x1c03e8005001e 0x6542bb823c801b 0x2405681fd0f1a)) (q (w 0x1d04084855303fe 0x18c03281330192 0xa4195869502ee 0x172c21980d4803f) (w 0x21cc17b807f0736 0x4b40568009017e 0xa400f80fb0572 0x1f43a080030212))) (q (q (w 0x7e34a81770192 0xe00f80030025 0x2fc16f82810209 0x1e34004401380fa) (w 0x44009830f01f6 0x3c001801f0192 0xe0028007001a 0x1cc071810d0269)) (q (w 0x1c34002c0a900be 0xc14020400788d2 0xe9a006c36f0122 0x195415a80b90a92) (w 0xc03581850ce2 0x460548016801f 0xa14528831311d1 0x15c007842b0dde))))) (q (q (q (q (w 0x20406a80b909ce 0x19540c285830e1a 0x3e001817f0832 0x1c361817f078d) (w 0x7e3c48102802f 0x2040a181410f9d 0xa6420c865504ee 0x5e003801702ea)) (q (w 0x12b2011c07d05c1 0x2a4433827708fe 0x1c00b82990832 0xc0c4ba8310804b) (w 0x1bbc33887971082 0xa0c14287d30d3a 0x5f404080d504fe 0x6142c181690e6a))) (q (q (w 0x1064361809f001e 0x1c00883270caa 0x1b5a007c6e7002e 0x44193800f00de) (w 0x1b0c3738007002e 0x352007c0050e1a 0x1f3c2e580810fa6 0x2a432a84191206)) (q (w 0x8fc0aa800e8023 0x9400883dc801f 0x14001800f000e 0x1ea2007ca4d000f) (w 0x842f2401180be 0x53c0738095043e 0xc0038083056a 0x1b0c05586ee802f)))) (q (q (q (w 0x1bdc40186d68043 0x1bbc43286d6804b 0xae02f87da804f 0x1d240b184bd07f1) (w 0x53c35f815b00be 0x1ae4236808301e6 0xf6c19e874b0d7a 0x164c0078655000e)) (q (w 0x15d40c840318006 0x16a4004805f085a 0x176c00b83a7043e 0x53c03a85c30222) (w 0x1c1ed808301e6 0x1b5c0018593012a 0xc4388817b0caa 0x1c00d4017801e))) (q (q (w 0x152405c826c8063 0xac01840338006 0xcc338402b801e 0x8432a8007008e) (w 0xac36b800f0106 0x5e38880170dce 0x3541fc84c512a1 0x56c06887d709ca)) (q (w 0x20c03a8113007a 0x19540bd82b5074e 0x5c38886d70006 0x112c3a54017801e) (w 0x87a00bc017000e 0xd0c1688197110e 0x1d7418986ef0e02 0x20c15a84fb00ea)))))) (q (q (q (q (q (w 0xc2ff86e70dae 0xe200bc00f002e 0xdb43828637083e 0x8604a86550686) (w 0x21ea015c007036d 0xc04e887f02e6 0x1bdc31180208063 0xc437782cf0eba)) (q (w 0x164c32a817b0bfe 0xc9c01640218006 0x21fc432820d0686 0xc2a081a103d2) (w 0x1d74177810e805b 0x9401686ef06c6 0x19540d08541040e 0xac37380210006))) (q (q (w 0xaca00bc00f002e 0x107c0b285c903b2 0xad41bf800706d2 0x1d2c0a2801a8043) (w 0x5c00dc00307b6 0x217a012c00f000e 0x5ec1bf80830042 0x22c1c884508043)) (q (w 0x165423287110a62 0x1bbc016c0030112 0xf6c38380210dae 0x5c001837f000e) (w 0x32010c00f004a 0x5c012802102f6 0x3dc36b400d801e 0x3200bc00d001f)))) (q (q (q (w 0x81c02240218052 0x5c0108003001a 0x6b400440178dde 0x1f400382e1015a) (w 0x3400b80750192 0x5437340078056 0x1bf2006c6c3000e 0x218416d4015800e)) (q (w 0x5e0a5821b103e 0x86361800d002a 0x2433181e3149d 0x2bc1aa820d0466) (w 0x79c48b81a3032e 0xe5418982db018a 0x56436b8541051e 0x3dc01080030d86))) (q (q (w 0x32010c00d002a 0x5c361402581ee 0x65c4a78776802f 0x203414786f70426) (w 0x1c1c36b802f002e 0x5fc00a80250daa 0xc00686c30042 0xb242424017847e)) (q (w 0x7c00d4021862e 0x3200bc3b3002e 0x2c006401b803a 0x6c1928151138a) (w 0x8fc3618015002e 0x11c400287068017 0x48406c8766800b 0x1402f845d02c6))))) (q (q (q (q (w 0x47400a400d8106 0xa8c2d1808c802f 0x36400b86ef0ee6 0x1b9c4f28443088a) (w 0x340cb80b30162 0x1402f845d0106 0x193a006c6d70016 0x140bf805f108a)) (q (w 0x4e413d83ce802f 0xc5c01686ef0042 0x2941fc88db0592 0x1e2424f86e70e0e) (w 0x540bf83db002e 0x34002805f08ba 0x3e007800d8006 0x54006800501d1))) (q (q (w 0x2b400840178016 0x1ec06482e10f12 0x236c1ed8707005a 0x17c00a801702fe) (w 0x3c103800d000a 0x1600180070016 0x1432c400d8e1a 0x1400c86e6801f)) (q (w 0x5e17f800a8023 0x236c04a829f0285 0x5400887c70016 0x2a007c00d001e) (w 0x3400c87c700a2 0x5432c8027000a 0x1c00786e70b22 0x184c0054011800a)))) (q (q (q (w 0x59c37b4019801a 0xf4c2ec82bd0a42 0x1c1c00b87110e7e 0x1b5c2a0876f07b6) (w 0x3b446d80190dce 0x4400a86590c6a 0x34001800f0bfe 0xa006c0050016)) (q (w 0x14049400f87b6 0x5e00280ec8023 0xa00cc6330005 0xa00dc00b0a3e) (w 0x1c0824003813a 0x1600285fa803b 0x1e00380130015 0x8a005c0f70019))) (q (q (w 0x1bba009c00d0296 0xb8c0cb86d70032 0x2c009807d0336 0x1bba00cc015001a) (w 0x6436b86f70006 0x6c00440038016 0x2b418980170582 0xc06482e105be)) (q (w 0x2c006807d002a 0x4600885f28007 0x170406a808107c9 0x5e46d80a90832) (w 0x5c007802d0e0d 0xa3c41488db052a 0x1400586d7064a 0x3e0098003002a))))))) (q (q (w 0x1e8c0dc801101e1 0x2400080c5003a 0x1bbc06480070582 0xa3c41488db001e) (w 0x5400283250dae 0x4c006807d0006 0x16 0x0)) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h56 h58 h60 h62 h64 h74 h89 h92 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u120 := (R (R (R Z4163 u56 56) u62 62) u126 126)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2481078 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z964 u67 67),(R u101 Z1933 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u71 Z368 71),(R u71 Z1172 71),(R u101 Z2307 101),Z3469⟩,⟨(R Z649 u69 69),(R Z1470 u157 157),(R u121 Z2532 121),Z4106⟩,⟨Z808,Z1598,Z2760,Z808⟩⟩,⟨⟨(R u65 Z68 65),Z1019,(R Z2059 u103 103),(R u57 Z3117 57)⟩,⟨Z454,Z1213,Z2368,Z3706⟩,⟨Z705,Z1511,(R Z2615 u179 179),Z705⟩,⟨Z875,(R Z1654 u92 92),(R u120 Z2834 120),Z875⟩⟩,⟨⟨Z186,Z1076,(R (R Z2165 u74 74) u108 108),Z3253⟩,⟨Z523,(R u57 Z1245 57),Z2412,Z3952⟩,⟨(R u71 Z749 71),(R Z1551 u126 126),(R u60 Z2656 60),(R u71 Z749 71)⟩,⟨Z899,Z1754,(R u120 Z2906 120),Z899⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1125,(R u60 (R u44 Z2226 44) 60),Z3323⟩,⟨(R (R (R Z595 u74 74) u92 92) u108 108),(R (R (R Z1338 u74 74) u89 89) u92 92),(R Z2482 u108 108),Z4018⟩,⟨Z787,Z1571,(R Z2697 u124 124),Z787⟩,⟨Z919,Z1822,(R u121 Z2931 121),Z919⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z971,(R u101 Z1938 101),(R u57 Z3012 57)⟩,⟨Z387,Z1182,(R u101 Z2316 101),Z3519⟩,⟨Z661,(R Z1494 u89 89),(R (R Z2563 u58 58) u178 178),Z4132⟩,⟨(R Z833 u145 145),Z1606,(R u120 Z2783 120),(R Z833 u145 145)⟩⟩,⟨⟨Z155,Z1023,(R u57 Z2074 57),(R u121 Z3143 121)⟩,⟨Z460,Z1220,(R Z2378 u126 126),Z3821⟩,⟨(R u7 Z714 7),(R Z1525 u62 62),Z2639,(R u7 Z714 7)⟩,⟨Z879,(R Z1658 u92 92),(R u120 Z2841 120),Z879⟩⟩,⟨⟨(R Z190 u67 67),(R Z1097 u150 150),(R (R Z2169 u74 74) u108 108),Z3260⟩,⟨Z531,(R u57 Z1253 57),Z2420,Z3964⟩,⟨Z761,Z1556,Z2663,Z761⟩,⟨Z904,Z1758,(R u120 Z2910 120),Z904⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u7 Z1135 7),(R u60 (R u44 Z2235 44) 60),Z3353⟩,⟨Z602,(R (R Z1363 u28 28) u155 155),(R Z2486 u108 108),Z4033⟩,⟨Z794,Z1583,(R u37 Z2716 37),Z794⟩,⟨Z926,(R Z1868 u108 108),(R u121 Z2936 121),Z926⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z995 u28 28) u148 148),Z2022,(R u121 Z3036 121)⟩,⟨(R u65 Z424 65),Z1194,Z2325,Z3602⟩,⟨Z682,(R Z1499 u89 89),Z2583,(R (R Z4145 u62 62) u126 126)⟩,⟨(R u65 Z853 65),(R (R Z1630 u64 64) u160 160),Z2798,(R u65 Z853 65)⟩⟩,⟨⟨(R Z163 u3 3),(R Z1049 u5 5),(R u121 Z2100 121),Z3211⟩,⟨Z496,(R u120 Z1224 120),Z2382,Z3825⟩,⟨(R u71 Z733 71),Z1531,Z2644,(R u71 Z733 71)⟩,⟨Z883,Z1728,(R u120 Z2886 120),Z883⟩⟩,⟨⟨Z284,Z1107,(R Z2217 u108 108),(R u120 Z3299 120)⟩,⟨(R Z545 u67 67),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2434 u103 103),Z3990⟩,⟨Z770,Z1560,Z2677,Z770⟩,⟨Z908,Z1765,(R u57 Z2922 57),Z908⟩⟩,⟨⟨(R u7 Z340 7),(R u7 Z1145 7),(R u60 (R u44 Z2240 44) 60),Z3385⟩,⟨Z626,Z1384,(R u57 Z2493 57),Z4049⟩,⟨Z798,Z1588,(R u101 Z2736 101),Z798⟩,⟨Z945,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u121 Z2942 121),Z945⟩⟩⟩,⟨⟨⟨(R Z61 u130 130),Z1002,(R u120 Z2054 120),(R u121 Z3040 121)⟩,⟨Z446,(R Z1206 u56 56),Z2356,Z3651⟩,⟨(R Z701 u74 74),Z1503,Z2591,(R (R Z4167 u62 62) u126 126)⟩,⟨Z866,Z1635,Z2824,Z866⟩⟩,⟨⟨Z182,(R Z1070 u69 69),(R Z2112 u97 97),(R (R Z3234 u64 64) u191 191)⟩,⟨(R Z515 u3 3),(R u120 Z1228 120),Z2394,Z3940⟩,⟨(R u71 Z742 71),Z1538,(R u60 Z2649 60),(R u71 Z742 71)⟩,⟨Z892,Z1749,(R u120 Z2895 120),Z892⟩⟩,⟨⟨Z293,Z1120,(R Z2221 u108 108),Z3317⟩,⟨(R (R Z567 u28 28) u140 140),Z1332,Z2465,Z3999⟩,⟨Z777,Z1565,(R u120 Z2685 120),Z777⟩,⟨Z913,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u57 Z2927 57),Z913⟩⟩,⟨⟨(R u71 Z363 71),(R u71 Z1165 71),(R u37 Z2291 37),Z3424⟩,⟨Z637,(R (R Z1391 u89 89) u92 92),(R u121 Z2519 121),Z4071⟩,⟨Z802,Z1592,(R u101 Z2745 101),Z802⟩,⟨Z952,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z2982 121),Z952⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z966 u67 67),(R u101 Z1934 101),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R u71 Z369 71),(R u71 Z1174 71),(R u101 Z2310 101),Z3488⟩,⟨(R Z651 u69 69),(R Z1472 u157 157),(R Z2537 u97 97),Z4108⟩,⟨(R u1 Z814 1),Z1603,Z2772,(R u1 Z814 1)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1020 u92 92),Z2064,(R u57 Z3118 57)⟩,⟨Z456,(R u120 Z1215 120),Z2370,Z3754⟩,⟨(R u7 Z707 7),Z1512,(R Z2616 u179 179),(R u7 Z707 7)⟩,⟨Z876,(R Z1655 u92 92),(R u120 Z2836 120),Z876⟩⟩,⟨⟨Z187,Z1088,(R (R Z2166 u74 74) u108 108),Z3257⟩,⟨Z525,(R u57 Z1248 57),Z2414,(R (R Z3958 u62 62) u126 126)⟩,⟨(R u71 Z751 71),Z1553,Z2657,(R u71 Z751 71)⟩,⟨Z901,Z1755,(R u120 Z2907 120),Z901⟩⟩,⟨⟨(R u71 Z320 71),Z1126,(R u60 (R u44 Z2229 44) 60),Z3325⟩,⟨(R (R (R Z596 u74 74) u92 92) u108 108),(R (R Z1339 u74 74) u89 89),(R Z2483 u108 108),Z4025⟩,⟨Z788,Z1580,(R u37 Z2703 37),Z788⟩,⟨Z921,Z1845,(R u121 Z2932 121),Z921⟩⟩⟩,⟨⟨⟨Z35,(R (R Z991 u28 28) u148 148),(R u101 Z1939 101),(R u57 Z3013 57)⟩,⟨(R u1 Z389 1),Z1184,(R u101 Z2317 101),Z3524⟩,⟨(R Z675 u142 142),(R Z1495 u89 89),(R (R Z2565 u58 58) u178 178),Z4134⟩,⟨(R u65 Z840 65),Z1614,(R u120 Z2791 120),(R u65 Z840 65)⟩⟩,⟨⟨Z156,Z1025,(R Z2086 u33 33),(R u121 Z3144 121)⟩,⟨Z462,(R u120 Z1221 120),(R Z2379 u126 126),Z3822⟩,⟨(R u7 Z722 7),Z1527,Z2641,(R u7 Z722 7)⟩,⟨Z880,Z1712,Z2843,Z880⟩⟩,⟨⟨Z261,(R Z1101 u150 150),Z2170,Z3261⟩,⟨Z535,(R u57 Z1254 57),Z2427,(R (R Z3978 u62 62) u126 126)⟩,⟨Z762,Z1557,(R u60 Z2667 60),Z762⟩,⟨Z905,(R Z1760 u97 97),(R u120 Z2911 120),Z905⟩⟩,⟨⟨Z334,(R u7 Z1137 7),(R u44 Z2236 44),Z3359⟩,⟨Z605,(R (R Z1364 u28 28) u155 155),(R Z2487 u108 108),Z4035⟩,⟨Z795,Z1584,(R u101 Z2729 101),Z795⟩,⟨Z932,(R Z1869 u108 108),(R u121 Z2937 121),Z932⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z996 u28 28) u148 148),(R u120 Z2049 120),(R u121 Z3037 121)⟩,⟨(R u65 Z431 65),Z1196,Z2329,Z3613⟩,⟨Z694,Z1500,Z2588,(R (R Z4151 u62 62) u126 126)⟩,⟨(R u65 Z856 65),(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2804 u126 126),(R u65 Z856 65)⟩⟩,⟨⟨Z178,Z1051,(R u121 Z2102 121),Z3225⟩,⟨Z499,Z1225,Z2388,Z3854⟩,⟨(R u71 Z736 71),Z1532,Z2645,(R u71 Z736 71)⟩,⟨Z884,Z1729,(R u120 Z2887 120),Z884⟩⟩,⟨⟨Z285,Z1109,(R Z2218 u108 108),Z3300⟩,⟨Z546,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2435,Z3991⟩,⟨Z772,Z1562,(R u120 Z2679 120),Z772⟩,⟨Z909,Z1773,(R u57 Z2923 57),Z909⟩⟩,⟨⟨(R u7 Z342 7),(R u7 Z1148 7),(R u60 (R u44 Z2242 44) 60),Z3386⟩,⟨Z628,(R (R Z1388 u89 89) u92 92),(R u57 Z2497 57),Z4053⟩,⟨Z799,Z1589,(R u101 Z2738 101),Z799⟩,⟨Z947,(R u101 Z1891 101),(R u121 (R Z2945 u89 89) 121),Z947⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1012,Z2055,(R u121 Z3041 121)⟩,⟨Z450,Z1209,Z2359,Z3663⟩,⟨Z702,Z1505,Z2592,Z702⟩,⟨Z868,Z1636,(R (R Z2829 u39 39) u56 56),Z868⟩⟩,⟨⟨Z183,(R Z1072 u69 69),Z2117,(R (R Z3235 u64 64) u191 191)⟩,⟨(R Z519 u3 3),(R u57 Z1239 57),(R Z2404 u39 39),Z3942⟩,⟨(R u71 Z745 71),Z1540,Z2650,(R u71 Z745 71)⟩,⟨Z894,Z1750,(R u120 Z2897 120),Z894⟩⟩,⟨⟨(R Z295 u69 69),Z1121,Z2222,Z3319⟩,⟨Z577,(R (R (R Z1335 u74 74) u89 89) u92 92),Z2475,Z4001⟩,⟨Z778,Z1566,(R u120 Z2686 120),Z778⟩,⟨Z914,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z2928 57),Z914⟩⟩,⟨⟨(R u71 Z365 71),(R u71 Z1167 71),(R u37 Z2294 37),Z3427⟩,⟨Z638,(R Z1392 u92 92),(R u121 Z2523 121),Z4073⟩,⟨Z803,Z1594,(R u101 Z2746 101),Z803⟩,⟨Z956,(R u37 Z1911 37),Z2999,Z956⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z969 u67 67),(R u101 Z1936 101),(R u57 Z3010 57)⟩,⟨(R u71 Z370 71),(R u71 Z1175 71),(R u101 Z2311 101),Z3500⟩,⟨Z652,Z1487,Z2541,Z4109⟩,⟨(R u1 Z817 1),Z1604,(R (R Z2777 u56 56) u62 62),(R u1 Z817 1)⟩⟩,⟨⟨(R Z87 u74 74),(R Z1021 u92 92),(R u57 Z2067 57),(R u57 Z3123 57)⟩,⟨Z457,(R u120 Z1217 120),Z2373,Z3756⟩,⟨(R u7 Z710 7),Z1514,(R Z2618 u179 179),(R u7 Z710 7)⟩,⟨Z877,Z1656,(R u120 Z2837 120),Z877⟩⟩,⟨⟨(R Z188 u67 67),Z1089,(R (R Z2167 u74 74) u108 108),Z3258⟩,⟨Z526,(R u57 Z1250 57),Z2415,Z3961⟩,⟨Z754,Z1554,(R u60 Z2661 60),Z754⟩,⟨Z902,Z1756,(R u120 Z2908 120),Z902⟩⟩,⟨⟨(R u71 Z321 71),Z1128,(R u60 (R u44 Z2231 44) 60),Z3327⟩,⟨(R (R Z597 u92 92) u108 108),Z1341,(R Z2484 u108 108),Z4026⟩,⟨Z790,Z1581,(R u37 Z2712 37),Z790⟩,⟨Z922,(R Z1865 u108 108),(R u121 Z2933 121),Z922⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z992 u28 28) u148 148),(R u101 Z1940 101),(R u57 Z3014 57)⟩,⟨(R u1 Z392 1),Z1187,(R u101 Z2320 101),Z3545⟩,⟨(R Z676 u142 142),(R Z1496 u89 89),(R (R Z2567 u58 58) u178 178),(R (R Z4138 u62 62) u126 126)⟩,⟨(R u65 Z843 65),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2792 120),(R u65 Z843 65)⟩⟩,⟨⟨Z158,Z1028,(R u121 Z2093 121),(R u121 Z3149 121)⟩,⟨Z464,Z1222,(R Z2380 u126 126),Z3823⟩,⟨(R u7 Z723 7),Z1528,Z2642,(R u7 Z723 7)⟩,⟨Z881,Z1724,Z2847,Z881⟩⟩,⟨⟨Z264,(R Z1102 u150 150),Z2185,Z3262⟩,⟨Z538,Z1288,(R Z2430 u103 103),Z3981⟩,⟨Z764,Z1558,(R u120 Z2674 120),Z764⟩,⟨Z906,(R Z1761 u97 97),(R u57 Z2919 57),Z906⟩⟩,⟨⟨(R u7 Z336 7),(R u7 Z1139 7),(R u60 (R u44 Z2237 44) 60),Z3382⟩,⟨Z609,(R (R Z1365 u28 28) u155 155),Z2488,Z4042⟩,⟨Z796,Z1585,(R u101 Z2732 101),Z796⟩,⟨Z935,(R Z1870 u108 108),(R u121 Z2939 121),Z935⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z997,(R u120 Z2051 120),(R u121 Z3038 121)⟩,⟨(R (R Z436 u74 74) u89 89),Z1199,Z2333,Z3632⟩,⟨(R Z699 u74 74),Z1501,Z2589,(R (R Z4156 u62 62) u126 126)⟩,⟨(R Z859 u89 89),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2806,(R Z859 u89 89)⟩⟩,⟨⟨Z180,Z1054,(R u121 Z2106 121),(R (R Z3232 u64 64) u191 191)⟩,⟨Z503,(R u120 Z1226 120),Z2389,Z3866⟩,⟨(R u71 Z739 71),Z1534,Z2646,(R u71 Z739 71)⟩,⟨Z887,Z1732,(R u120 Z2888 120),Z887⟩⟩,⟨⟨Z287,Z1111,(R Z2219 u108 108),(R u120 Z3310 120)⟩,⟨Z548,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2463,Z3994⟩,⟨Z774,Z1563,(R u120 Z2680 120),Z774⟩,⟨Z910,(R (R (R Z1787 u3 3) u33 33) u39 39),(R u57 Z2925 57),Z910⟩⟩,⟨⟨(R u71 Z361 71),(R u71 Z1161 71),(R u60 (R u44 Z2243 44) 60),Z3388⟩,⟨Z631,(R (R Z1389 u89 89) u92 92),(R u57 Z2503 57),Z4057⟩,⟨Z800,Z1590,(R u101 Z2740 101),Z800⟩,⟨Z948,(R u101 Z1892 101),(R u121 Z2980 121),Z948⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1017 u92 92),(R u120 Z2056 120),Z3105⟩,⟨Z451,Z1210,Z2362,Z3665⟩,⟨(R Z703 u74 74),Z1506,Z2593,(R Z703 u74 74)⟩,⟨Z871,Z1641,(R (R Z2830 u39 39) u56 56),Z871⟩⟩,⟨⟨Z184,(R Z1073 u69 69),Z2148,(R (R Z3236 u64 64) u191 191)⟩,⟨Z520,(R u57 Z1242 57),Z2409,Z3948⟩,⟨(R u71 Z746 71),Z1543,Z2651,(R u71 Z746 71)⟩,⟨Z895,Z1752,(R u120 Z2898 120),Z895⟩⟩,⟨⟨(R Z296 u69 69),Z1123,(R u44 Z2224 44),Z3321⟩,⟨(R (R Z593 u74 74) u92 92),(R (R Z1336 u89 89) u92 92),Z2476,(R (R Z4015 u62 62) u126 126)⟩,⟨Z780,Z1568,Z2689,Z780⟩,⟨Z915,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R u57 Z2929 57) u58 58) u185 185),Z915⟩⟩,⟨⟨(R u71 Z366 71),(R u71 Z1169 71),(R Z2299 u173 173),Z3430⟩,⟨Z644,Z1447,(R u121 Z2525 121),(R (R Z4077 u62 62) u126 126)⟩,⟨Z804,Z1595,Z2748,Z804⟩,⟨Z958,(R Z1931 u166 166),(R u60 (R u57 Z3000 57) 60),Z958⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z970,(R u101 Z1937 101),(R u57 Z3011 57)⟩,⟨Z386,Z1177,(R u101 Z2313 101),Z3501⟩,⟨Z653,Z1489,(R (R Z2562 u58 58) u178 178),(R (R Z4112 u62 62) u126 126)⟩,⟨(R u1 Z823 1),Z1605,(R u120 Z2780 120),(R u1 Z823 1)⟩⟩,⟨⟨Z141,(R Z1022 u92 92),(R u57 Z2070 57),(R u121 Z3142 121)⟩,⟨Z459,Z1219,(R Z2376 u126 126),Z3816⟩,⟨(R u7 Z713 7),Z1517,(R Z2619 u179 179),(R u7 Z713 7)⟩,⟨Z878,(R Z1657 u92 92),(R u120 Z2839 120),Z878⟩⟩,⟨⟨(R Z189 u67 67),Z1091,(R Z2168 u74 74),Z3259⟩,⟨Z529,(R u57 Z1251 57),Z2418,Z3962⟩,⟨Z758,Z1555,(R u60 Z2662 60),Z758⟩,⟨Z903,Z1757,(R u120 Z2909 120),Z903⟩⟩,⟨⟨(R u71 Z330 71),(R u7 Z1132 7),(R u60 (R u44 Z2233 44) 60),Z3328⟩,⟨(R (R (R Z598 u74 74) u92 92) u108 108),(R (R Z1362 u28 28) u155 155),Z2485,(R (R Z4032 u62 62) u126 126)⟩,⟨Z791,Z1582,(R u37 Z2714 37),Z791⟩,⟨Z924,(R Z1866 u108 108),(R u121 Z2935 121),Z924⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z994 u28 28) u148 148),Z1957,(R u57 Z3015 57)⟩,⟨(R u1 Z398 1),Z1193,(R u101 Z2322 101),Z3546⟩,⟨(R Z678 u142 142),(R Z1498 u89 89),Z2580,Z4141⟩,⟨(R u65 Z849 65),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2795 120),(R u65 Z849 65)⟩⟩,⟨⟨Z161,(R Z1046 u5 5),(R u121 Z2096 121),(R u121 Z3150 121)⟩,⟨Z493,(R u120 Z1223 120),(R Z2381 u126 126),Z3824⟩,⟨(R Z728 u143 143),Z1529,Z2643,(R Z728 u143 143)⟩,⟨Z882,Z1726,(R Z2858 u103 103),Z882⟩⟩,⟨⟨Z267,Z1103,Z2188,(R u120 Z3298 120)⟩,⟨(R Z541 u67 67),Z1305,(R Z2432 u103 103),Z3987⟩,⟨Z768,Z1559,Z2676,Z768⟩,⟨Z907,(R Z1763 u97 97),(R u57 Z2920 57),Z907⟩⟩,⟨⟨(R u7 Z339 7),(R u7 Z1141 7),(R u60 (R u44 Z2239 44) 60),Z3384⟩,⟨(R Z621 u5 5),(R (R Z1366 u28 28) u155 155),(R u57 Z2490 57),(R (R Z4048 u62 62) u126 126)⟩,⟨Z797,Z1586,(R u101 Z2734 101),Z797⟩,⟨(R Z943 u3 3),(R u37 Z1885 37),(R u121 Z2940 121),(R Z943 u3 3)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z999,(R u120 Z2053 120),(R u121 Z3039 121)⟩,⟨Z443,(R Z1205 u56 56),Z2344,Z3645⟩,⟨(R Z700 u74 74),Z1502,Z2590,(R (R Z4160 u62 62) u126 126)⟩,⟨Z864,Z1634,Z2817,Z864⟩⟩,⟨⟨Z181,Z1058,(R u121 Z2109 121),(R (R Z3233 u64 64) u191 191)⟩,⟨Z512,(R u120 Z1227 120),Z2392,Z3868⟩,⟨(R u71 Z740 71),Z1537,Z2647,(R u71 Z740 71)⟩,⟨Z891,(R Z1734 u33 33),(R u120 Z2889 120),Z891⟩⟩,⟨⟨Z290,Z1113,(R Z2220 u108 108),(R (R Z3313 u124 124) u126 126)⟩,⟨(R u44 Z553 44),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2464,(R (R Z3997 u62 62) u126 126)⟩,⟨Z775,Z1564,Z2683,Z775⟩,⟨Z911,Z1799,(R u57 Z2926 57),Z911⟩⟩,⟨⟨(R u71 Z362 71),(R u71 Z1163 71),Z2276,Z3412⟩,⟨Z635,(R (R Z1390 u89 89) u92 92),(R u121 Z2516 121),(R (R Z4063 u62 62) u126 126)⟩,⟨Z801,Z1591,(R u101 Z2742 101),Z801⟩,⟨Z950,(R u101 Z1901 101),(R u121 Z2981 121),Z950⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1018 u92 92),(R u120 Z2057 120),(R u57 Z3116 57)⟩,⟨Z452,(R u120 Z1212 120),Z2366,Z3668⟩,⟨(R Z704 u74 74),Z1508,Z2594,(R Z704 u74 74)⟩,⟨Z873,(R Z1653 u92 92),(R u120 Z2833 120),Z873⟩⟩,⟨⟨Z185,(R Z1075 u69 69),(R Z2164 u108 108),Z3240⟩,⟨Z522,(R u57 Z1244 57),Z2411,Z3951⟩,⟨(R u71 Z748 71),(R Z1550 u126 126),(R u60 Z2655 60),(R u71 Z748 71)⟩,⟨Z897,Z1753,(R u120 Z2904 120),Z897⟩⟩,⟨⟨(R Z298 u69 69),Z1124,(R u44 Z2225 44),Z3322⟩,⟨(R (R Z594 u74 74) u108 108),(R (R (R Z1337 u74 74) u89 89) u92 92),Z2477,Z4017⟩,⟨Z785,Z1569,(R u120 Z2692 120),Z785⟩,⟨Z917,Z1818,(R u121 Z2930 121),Z917⟩⟩,⟨⟨(R u71 Z367 71),(R u71 Z1171 71),(R u101 Z2304 101),Z3445⟩,⟨(R Z647 u69 69),(R Z1469 u157 157),(R u121 Z2529 121),Z4105⟩,⟨Z805,Z1597,Z2753,Z805⟩,⟨Z961,(R u101 Z1932 101),(R u60 (R u57 Z3001 57) 60),Z961⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
