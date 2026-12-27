import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3539287) (lf 286739) (lf 286739)) (node (lf 1417261) (lf 138552827412566) (lf 1417261) (lf 1417261)) (lf 1925315) (lf 15638241481)) (node (node (lf 5435957257) (lf 3506559) (lf 5435957257) (lf 5435957257)) (lf 3959840803) (lf 186923151433796) (lf 110621361578709332567638062)) (node (node (lf 972865490711134344) (lf 15033663584) (lf 972865490711134344) (lf 972865490711134344)) (lf 16980123837) (lf 12839492374438441861196) (lf 8389615723)) (node (node (lf 11208532131) (lf 131954281152576) (lf 11208532131) (lf 11208532131)) (lf 1614019) (lf 1859683) (lf 3260687))) (node (node (node (lf 13221568645) (lf 3457381) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488437388) (lf 139653412798566) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1695823) (lf 16040943843)) (node (node (lf 1269907) (lf 1695751) (lf 1269907) (lf 1269907)) (lf 4228309015) (lf 999917878962176198) (lf 13577312605488510992432)) (node (node (lf 8117414157133615939724) (lf 123156845821996) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 69823216705591) (lf 9298167940976811344028) (lf 16846119099)) (node (node (lf 11611185315) (lf 15436636262) (lf 11611185315) (lf 11611185315)) (lf 112713432342661) (lf 13134568226422340206628) (lf 3309863))) (node (node (node (lf 40133852274697) (lf 3375473) (lf 40133852274697) (lf 40133852274697)) (lf 16040452263) (lf 62128917192721) (lf 62129722466349)) (node (node (lf 1745029) (lf 17046683655) (lf 1745029) (lf 1745029)) (lf 8120705049) (lf 136903762026697) (lf 974931)) (node (node (lf 14966579351) (lf 123157516910646) (lf 14966579351) (lf 14966579351)) (lf 105015911309471) (lf 140202833862871) (lf 69827243663455)) (node (node (lf 10847144907794593103878) (lf 138551887888456) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 7896134315035445444742) (lf 131407277777063) (lf 3522881))) (node (node (node (lf 918828892453707908) (lf 3506553) (lf 918828892453707908) (lf 918828892453707908)) (lf 132504104607919) (lf 6107603027) (lf 130307497500845)) (node (node (lf 118209782145171) (lf 126454038577176) (lf 118209782145171) (lf 118209782145171)) (lf 68723839311931) (lf 8255168603) (lf 8121147447)) (node (node (lf 106113677893777) (lf 125356808634426) (lf 106113677893777) (lf 106113677893777)) (lf 4362575905) (lf 1585320401457250336) (lf 3252619)) (node (node (lf 15637815461) (lf 16913129596) (lf 15637815461) (lf 15637815461)) (lf 7969930299079227113608) (lf 66527500738633) (lf 3342667)))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1335429) (lf 1335429)) (node (lf 33538393350181) (lf 131956428636256) (lf 33538393350181) (lf 33538393350181)) (lf 5436448837) (lf 16712016073)) (node (node (lf 10805715085) (lf 1277959) (lf 10805715085) (lf 10805715085)) (lf 1466531) (lf 1761367) (lf 132507192058031)) (node (node (lf 120409073885339) (lf 16644276344) (lf 120409073885339) (lf 120409073885339)) (lf 12684992669) (lf 123709890977949) (lf 8523833435)) (node (node (lf 11476983971) (lf 13422362691) (lf 11476983971) (lf 11476983971)) (lf 1613893) (lf 7181492323) (lf 3227927))) (node (node (node (lf 1613957) (lf 3424615) (lf 1613957) (lf 1613957)) (node (lf 7449468971) (lf 138555109113976) (lf 7449468971) (lf 7449468971)) (lf 909391) (lf 16846250155)) (node (node (lf 1253523) (lf 14228185172) (lf 1253523) (lf 1253523)) (lf 105015642841255) (lf 999917328870719638) (lf 132507192107241)) (node (node (lf 6375596059) (lf 136350985551916) (lf 6375596059) (lf 6375596059)) (lf 69823216672799) (lf 53332690034775) (lf 1711436586065690684)) (node (node (lf 11611185285) (lf 16912449603) (lf 11611185285) (lf 11611185285)) (lf 125908377182341) (lf 1062977070778040516) (lf 3424567))) (node (node (node (lf 10268778629) (lf 3482023) (lf 10268778629) (lf 10268778629)) (lf 35737416622125) (lf 123709085556937) (lf 132507057873125)) (node (node (lf 47832447000599) (lf 100065759117336) (lf 47832447000599) (lf 47832447000599)) (lf 94905178124558541550665770) (lf 123709622395033) (lf 679987)) (node (node (lf 53330676293663) (lf 136351656640566) (lf 53330676293663) (lf 53330676293663)) (lf 140200551833775) (lf 140202699612319) (lf 14093884496544902398014)) (node (node (lf 15503581351) (lf 14362001487) (lf 15503581351) (lf 15503581351)) (lf 44535120453701) (lf 1044962122311188646) (lf 3211591))) (node (node (node (lf 9961593105864873607174) (lf 3375485) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751766673) (lf 6107586579) (lf 8855504637150434525356)) (node (node (lf 7896026202252887867526) (lf 139648178307096) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12953559227) (lf 14967070931) (lf 7986798679)) (node (node (lf 123705863905425) (lf 138550948364346) (lf 123705863905425) (lf 123705863905425)) (lf 106115691421857) (lf 123710025212065) (lf 3350935)) (node (node (lf 127555161342088) (lf 123159530176596) (lf 127555161342088) (lf 127555161342088)) (lf 8560262142083443753096) (lf 128108608659657) (lf 3342673)))) (node (node (node (node (lf 1335443) (lf 3440993) (lf 1335443) (lf 1335443)) (node (lf 97318390292645) (lf 126459138850916) (lf 97318390292645) (lf 97318390292645)) (lf 14027432133) (lf 8255299691)) (node (node (lf 11879587985) (lf 12483354682) (lf 11879587985) (lf 11879587985)) (lf 12282388627) (lf 12618104422856248573974) (lf 8855513644349823500462)) (node (node (lf 981886983952621714) (lf 102266124582956) (lf 981886983952621714) (lf 981886983952621714)) (lf 1564735) (lf 123709890928797) (lf 17114833147)) (node (node (lf 8338730055520019054755) (lf 1695939) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 46734143692805) (lf 15369789603) (lf 3195163))) (node (node (node (lf 188423) (lf 3391851) (lf 188423) (lf 188423)) (lf 11879702699) (lf 1958095) (lf 62129722712109)) (node (node (lf 10537345157) (lf 15301640199) (lf 10537345157) (lf 10537345157)) (lf 104465887019174) (lf 136904298930391) (lf 1085498367919587536)) (node (node (lf 10805829787) (lf 105565330604086) (lf 10805829787) (lf 10805829787)) (lf 106115691405471) (lf 69825498701855) (lf 139105067180253)) (node (node (lf 15369281669) (lf 13893173320) (lf 15369281669) (lf 15369281669)) (lf 8412670170696942895236) (lf 1062977070777794724) (lf 3522875))) (node (node (node (lf 13490069641) (lf 3424627) (lf 13490069641) (lf 13490069641)) (lf 62126769446957) (lf 132505178579089) (lf 139104127639725)) (node (node (lf 84023517438318590189256710) (lf 13087473688) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 105016045559979) (lf 8265118743802991411352) (lf 2056371)) (node (node (lf 10625612834976808763408) (lf 12482797626) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 9371810785588483047582) (lf 9371950412022486253726) (lf 140204511707358)) (node (node (lf 8486322024707295297670) (lf 15302516836) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 12101532530700077023300) (lf 62129454243941) (lf 3408201))) (node (node (node (lf 1695889) (lf 3473789) (lf 1695889) (lf 1695889)) (lf 16174817457) (lf 14698602707) (lf 62129856929895)) (node (node (lf 1261025489527685128) (lf 12886179904) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 12685107373) (lf 1810525) (lf 206716307161192)) (node (node (lf 8264866511433774596240) (lf 109964048269376) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 869299194305052832) (lf 123709890961569) (lf 3547567)) (node (node (lf 58826892337187) (lf 136353669906516) (lf 58826892337187) (lf 58826892337187)) (lf 12175328519692063703106) (lf 16175145191) (lf 3424597)))) (node (node (node (node (lf 1089541) (lf 3539297) (lf 1089541) (lf 1089541)) (node (lf 130304812884133) (lf 139653278580836) (lf 130304812884133) (lf 130304812884133)) (lf 15906480325) (lf 16040960235)) (node (node (lf 1204243) (lf 1105987) (lf 1204243) (lf 1204243)) (lf 12617924772) (lf 122610110881943) (lf 62129856946257)) (node (node (lf 12684861581) (lf 11543371820) (lf 12684861581) (lf 12684861581)) (lf 69823350956091) (lf 139103053717709) (lf 17114816747)) (node (node (lf 1315075282931302404) (lf 14362894422) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 97926090784102505085681668) (lf 8634112179769926238370) (lf 3227941))) (node (node (node (lf 1237127) (lf 3244399) (lf 1237127) (lf 1237127)) (lf 11745452199) (lf 53331750395921) (lf 68727060930661)) (node (node (lf 14295441541) (lf 16643981319) (lf 14295441541) (lf 14295441541)) (lf 855784546461073558) (lf 136903762043033) (lf 1085498367650955440)) (node (node (lf 10671579287) (lf 12214460470) (lf 10671579287) (lf 10671579287)) (lf 140200686117047) (lf 105785658228184424664121374) (lf 139104999932092)) (node (node (lf 1368103) (lf 125357748158536) (lf 1368103) (lf 1368103)) (lf 98530627489893313900199942) (lf 108203214782563847118798886) (lf 3350935))) (node (node (node (lf 95118293082253) (lf 3408249) (lf 95118293082253) (lf 95118293082253)) (lf 11879702701) (lf 132506252353681) (lf 139104396091565)) (node (node (lf 100615985504407) (lf 116558433779736) (lf 100615985504407) (lf 100615985504407)) (lf 9224227824150619963546) (lf 6241869907) (lf 137454121795762)) (node (node (lf 123705863954585) (lf 13893058618) (lf 123705863954585) (lf 123705863954585)) (lf 35738356260897) (lf 53332555735073) (lf 1148555359906676926)) (node (node (lf 11879637129) (lf 16107823216) (lf 11879637129) (lf 11879637129)) (lf 128107668906183) (lf 62129454243913) (lf 3162443))) (node (node (node (lf 1695903) (lf 3383707) (lf 1695903) (lf 1695903)) (lf 1466419) (lf 51132995625029) (lf 69826572574767)) (node (node (lf 88520954929289) (lf 1278031) (lf 88520954929289) (lf 88520954929289)) (lf 139100906021037) (lf 53332555767885) (lf 16712007896)) (node (node (lf 2885984291) (lf 117660629778496) (lf 2885984291) (lf 2885984291)) (lf 565315) (lf 1013431976714764448) (lf 3326217)) (node (node (lf 129204227498147) (lf 125358687682646) (lf 129204227498147) (lf 129204227498147)) (lf 1925325) (lf 136905372803301) (lf 3408215))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3195229) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 26941055131685) (lf 139652339056726) (lf 26941055131685) (lf 26941055131685)) (lf 1925339) (lf 136905372803273)) (node (node (lf 5436088337) (lf 3539327) (lf 5436088337) (lf 5436088337)) (lf 3959840787) (lf 14295916741) (lf 132507192090855)) (node (node (lf 50031738707987) (lf 15302099044) (lf 50031738707987) (lf 50031738707987)) (lf 106115557073053) (lf 12839492372788973043788) (lf 8389615707)) (node (node (lf 11476967587) (lf 136352327729216) (lf 11476967587) (lf 11476967587)) (lf 1630403) (lf 6913040483) (lf 3293455))) (node (node (node (lf 1155205) (lf 3506533) (lf 1155205) (lf 1155205)) (node (lf 3288719399) (lf 136355548954736) (lf 3288719399) (lf 3288719399)) (lf 663631) (lf 16846282987)) (node (node (lf 1728659) (lf 1105999) (lf 1728659) (lf 1728659)) (lf 3691307031) (lf 999917878962176150) (lf 13577312605488510795824)) (node (node (lf 1302559) (lf 125355869110316) (lf 1302559) (lf 1302559)) (lf 69823216705583) (lf 9298154428528259072156) (lf 9372081034554964132026)) (node (node (lf 125905692565667) (lf 16107724912) (lf 125905692565667) (lf 125905692565667)) (lf 125908377215173) (lf 13134550210374361710628) (lf 3326247))) (node (node (node (lf 9739988966106397196292) (lf 3408241) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 16040583343) (lf 101553310987325458780586000) (lf 68726792429645)) (node (node (lf 954848893111255172) (lf 17046757502) (lf 954848893111255172) (lf 954848893111255172)) (lf 171531867439128) (lf 119311307448473) (lf 1007715)) (node (node (lf 14966841503) (lf 125356540198966) (lf 14966841503) (lf 14966841503)) (lf 140200551866551) (lf 123710025162911) (lf 69826438225983)) (node (node (lf 12282290339) (lf 139651399532616) (lf 12282290339) (lf 12282290339)) (lf 8486430125394151096454) (lf 128108608413863) (lf 3547567))) (node (node (node (lf 647185) (lf 3539321) (lf 647185) (lf 647185)) (lf 12953460909) (lf 5704933395) (lf 139104127393965)) (node (node (lf 118209782210711) (lf 131951596797976) (lf 118209782210711) (lf 118209782210711)) (lf 68723570860077) (lf 14967087323) (lf 8523800679)) (node (node (lf 123705863938193) (lf 126456320278586) (lf 123705863938193) (lf 123705863938193)) (lf 4362477601) (lf 1585320401323032608) (lf 3285391)) (node (node (lf 96768164659336) (lf 17046683727) (lf 96768164659336) (lf 96768164659336)) (lf 8560226109437932765320) (lf 66528037642313) (lf 3178833)))) (node (node (node (node (lf 1597573) (lf 3342687) (lf 1597573) (lf 1597573)) (node (lf 59926672416805) (lf 136354475212896) (lf 59926672416805) (lf 59926672416805)) (lf 6241787981) (lf 9150666052579048063176)) (node (node (lf 10805715081) (lf 1278087) (lf 10805715081) (lf 10805715081)) (lf 1466515) (lf 12618104422856248672326) (lf 140203907735727)) (node (node (lf 120409073868947) (lf 16912711804) (lf 120409073868947) (lf 120409073868947)) (lf 16980091053) (lf 139103053766869) (lf 8523833403)) (node (node (lf 15235080355) (lf 13423370312) (lf 15235080355) (lf 15235080355)) (lf 46734412161093) (lf 6913024035) (lf 3277079))) (node (node (node (lf 13221798021) (lf 3457383) (lf 13221798021) (lf 13221798021)) (node (lf 4228243495) (lf 139654620758136) (lf 4228243495) (lf 4228243495)) (lf 1712335) (lf 1941613)) (node (node (lf 14295441555) (lf 14362001415) (lf 14295441555) (lf 14295441555)) (lf 100617327796375) (lf 136903762043093) (lf 132507192107217)) (node (node (lf 4228112407) (lf 138550008840236) (lf 4228112407) (lf 4228112407)) (lf 96111964126363120197550110) (lf 69825498701915) (lf 1711436586065559612)) (node (node (lf 15369347237) (lf 16913031292) (lf 15369347237) (lf 15369347237)) (lf 8412670172896167502018) (lf 1062977070778040484) (lf 3506487))) (node (node (node (lf 13490004101) (lf 3506545) (lf 13490004101) (lf 13490004101)) (lf 62125695688749) (lf 132505178579145) (lf 139104396091627)) (node (node (lf 47832446984211) (lf 102264782405656) (lf 47832446984211) (lf 47832446984211)) (lf 94905178124558541550665754) (lf 136904298930329) (lf 13651140118577370775602)) (node (node (lf 53328528744465) (lf 138550679928886) (lf 53328528744465) (lf 53328528744465)) (lf 140200551833759) (lf 140202699579551) (lf 14093884496544365527102)) (node (node (lf 15503646887) (lf 14362992726) (lf 15503646887) (lf 15503646887)) (lf 57729796874311) (lf 1071984270166769830) (lf 3227975))) (node (node (node (lf 1187975) (lf 3391869) (lf 1187975) (lf 1187975)) (lf 132504104607917) (lf 102157552558725185994768402) (lf 9298226494919463764140)) (node (node (lf 1253401) (lf 11544002604) (lf 1253401) (lf 1253401)) (lf 106115557187757) (lf 16846151899) (lf 7986798647)) (node (node (lf 123708011454617) (lf 139650460008506) (lf 123708011454617) (lf 123708011454617)) (lf 869299194305052832) (lf 123710025179345) (lf 3416479)) (node (node (lf 127555161325704) (lf 125358553464916) (lf 127555161325704) (lf 127555161325704)) (lf 647245) (lf 15638257893) (lf 3195219)))) (node (node (node (node (lf 1597587) (lf 3473761) (lf 1597587) (lf 1597587)) (node (lf 130303739125925) (lf 131956697071716) (lf 130303739125925) (lf 130303739125925)) (lf 14832771277) (lf 7449960491)) (node (node (lf 14027071633) (lf 12885426183) (lf 14027071633) (lf 14027071633)) (lf 12550824099) (lf 122610110882003) (lf 9372026984762365821102)) (node (node (lf 103914654638235) (lf 105564659515436) (lf 103914654638235) (lf 103914654638235)) (lf 35738356244535) (lf 139103322218701) (lf 16980599019)) (node (node (lf 1351717) (lf 14227767363) (lf 1351717) (lf 1351717)) (lf 55530236715013) (lf 15772475619) (lf 3277083))) (node (node (node (lf 319495) (lf 3441003) (lf 319495) (lf 319495)) (lf 11879702695) (lf 1712209) (lf 68726792478821)) (node (node (lf 1286297) (lf 15301927012) (lf 1286297) (lf 1286297)) (lf 104465887019158) (lf 123709622509721) (lf 1085498367919587504)) (node (node (lf 10805829783) (lf 12214362166) (lf 10805829783) (lf 10805829783)) (lf 140200686117051) (lf 69825364451415) (lf 139105067180221)) (node (node (lf 11611185285) (lf 116561655005256) (lf 11611185285) (lf 11611185285)) (lf 8412670172895966150788) (lf 1892455) (lf 3244349))) (node (node (node (lf 13490135177) (lf 3506547) (lf 13490135177) (lf 13490135177)) (lf 62125695672337) (lf 132506252353737) (lf 139104396091621)) (node (node (lf 84023517546408279781031942) (lf 109961363914776) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 7010609527555859234970) (lf 9150562459341049888920) (lf 1859795)) (node (node (lf 106113677910173) (lf 13087752250) (lf 106113677910173) (lf 106113677910173)) (lf 9371806279240076607646) (lf 1843297) (lf 140204511707326)) (node (node (lf 11879637157) (lf 15435874383) (lf 11879637157) (lf 11879637157)) (lf 12101532526851584983048) (lf 66527500755045) (lf 3424585))) (node (node (node (lf 1302663) (lf 3506557) (lf 1302663) (lf 1302663)) (lf 16174686353) (lf 14430134419) (lf 69826572574827)) (node (node (lf 10805780631) (lf 1278019) (lf 10805780631) (lf 10805780631)) (lf 12685107357) (lf 53332555817045) (lf 16712007896)) (node (node (lf 8265006124671624773784) (lf 12885549120) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 106115624206496) (lf 123709622460577) (lf 3178761)) (node (node (lf 58827831877675) (lf 138552693194836) (lf 58827831877675) (lf 58827831877675)) (lf 1695949) (lf 136904835915977) (lf 3473749)))) (node (node (node (node (lf 4630814725) (lf 3375461) (lf 4630814725) (lf 4630814725)) (node (lf 6936768500368374268044) (lf 131956831289446) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 15906611405) (lf 15906726115)) (node (node (lf 1812127763) (lf 1597575) (lf 1812127763) (lf 1812127763)) (lf 1499191) (lf 119311441649815) (lf 62129856716849)) (node (node (lf 14832345229) (lf 13892943916) (lf 14832345229) (lf 14832345229)) (lf 69823350956087) (lf 139103053717661) (lf 17114816731)) (node (node (lf 11611185315) (lf 15033983072) (lf 11611185315) (lf 11611185315)) (lf 97926681079912863791333380) (lf 1876069) (lf 3309861))) (node (node (node (lf 1368199) (lf 3285391) (lf 1368199) (lf 1368199)) (lf 12819226795) (lf 62128917192777) (lf 62129722662957)) (node (node (lf 1745049) (lf 16644104312) (lf 1745049) (lf 1745049)) (lf 4362526745) (lf 123709622493385) (lf 1085497268139327664)) (node (node (lf 12819095707) (lf 13893025846) (lf 12819095707) (lf 12819095707)) (lf 140200686117039) (lf 105785658223678075989245982) (lf 1139548160517701820)) (node (node (lf 56628540137507) (lf 126457259802696) (lf 56628540137507) (lf 56628540137507)) (lf 98531217785703672605851654) (lf 108203214755541699262988326) (lf 3375425))) (node (node (node (lf 112711552966797) (lf 3424633) (lf 112711552966797) (lf 112711552966797)) (lf 106114751783085) (lf 8855446076609906966728) (lf 132507057627309)) (node (node (lf 118208171548823) (lf 117657945423896) (lf 118208171548823) (lf 118208171548823)) (lf 9224218816401005428890) (lf 8255152219) (lf 8523817079)) (node (node (lf 123708011454623) (lf 116560715481146) (lf 123708011454623) (lf 123708011454623)) (lf 4362592305) (lf 1585320401457348688) (lf 3187075)) (node (node (lf 15637815463) (lf 16643981391) (lf 15637815463) (lf 15637815463)) (lf 119310502125705) (lf 66527500755017) (lf 3195211))) (node (node (node (lf 1695919) (lf 3408255) (lf 1695919) (lf 1695919)) (lf 3959873587) (lf 1531274456545771588) (lf 69826438324327)) (node (node (lf 119307817394327) (lf 1695900) (lf 119307817394327) (lf 119307817394327)) (lf 139100906021021) (lf 68725987057749) (lf 16712007896)) (node (node (lf 2886000675) (lf 123158187999296) (lf 2886000675) (lf 2886000675)) (lf 581699) (lf 1013431976714698912) (lf 3162383)) (node (node (lf 1053937981860438178) (lf 126458199326806) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1794255) (lf 16175145189) (lf 3424599))))) (node (node (node (node (node (lf 1106053) (lf 3277149) (lf 1106053) (lf 1106053)) (node (lf 33538124898341) (lf 125359358771296) (lf 33538124898341) (lf 33538124898341)) (lf 1053962173398220994) (lf 16712081641)) (node (node (lf 5436219409) (lf 10200743943) (lf 5436219409) (lf 5436219409)) (lf 1499315) (lf 14832836821) (lf 140203907735787)) (node (node (lf 1270064574955216914) (lf 15436316774) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 139101174472877) (lf 123709890978005) (lf 8389615675)) (node (node (lf 12013838499) (lf 138551351017536) (lf 12013838499) (lf 12013838499)) (lf 1728707) (lf 7181475939) (lf 3326223))) (node (node (node (lf 11074117765) (lf 3359079) (lf 11074117765) (lf 11074117765)) (node (lf 4228259887) (lf 138554572243056) (lf 4228259887) (lf 4228259887)) (lf 647239) (lf 16040943787)) (node (node (lf 10403111059) (lf 1695879) (lf 10403111059) (lf 10403111059)) (lf 30239992635415) (lf 972895731106496662) (lf 13577312605488242360368)) (node (node (lf 4228128799) (lf 126455380754476) (lf 4228128799) (lf 4228128799)) (lf 69823216705567) (lf 9298167940976408625308) (lf 2072701)) (node (node (lf 15369281699) (lf 16643981379) (lf 15369281699) (lf 15369281699)) (lf 125907571875973) (lf 13134568224772871192612) (lf 3309873))) (node (node (node (lf 9740205138888510980100) (lf 3441009) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 8781505959783715651750) (lf 101553901283135817486237712) (lf 68726792429613)) (node (node (lf 1237015) (lf 10470227992) (lf 1237015) (lf 1237015)) (lf 1531963) (lf 136903762026649) (lf 1007699)) (node (node (lf 8191210140627843104918) (lf 126456051843126) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 140200551866543) (lf 140202833862815) (lf 14093884496544902529118)) (node (node (lf 15503515811) (lf 14227767375) (lf 15503515811) (lf 15503515811)) (lf 8486466157489704943750) (lf 1071984270166999238) (lf 3178821))) (node (node (node (lf 647199) (lf 3187075) (lf 647199) (lf 647199)) (lf 11879686289) (lf 6107619411) (lf 9298240007368016167116)) (node (node (lf 6715326495144419672198) (lf 136349643374616) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 68723839311917) (lf 16846135515) (lf 8523800663)) (node (node (lf 123708011454621) (lf 131953878499386) (lf 123708011454621) (lf 123708011454621)) (lf 11806208975238779502624) (lf 123710025212121) (lf 3293443)) (node (node (lf 127555161342116) (lf 17047347326) (lf 127555161342116) (lf 127555161342116)) (lf 8560262138234951729288) (lf 132506789404901) (lf 3244369)))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 1204359) (lf 1204359)) (node (lf 59927477755949) (lf 138553498501216) (lf 59927477755949) (lf 59927477755949)) (lf 7315529805) (lf 7449976939)) (node (node (lf 11879456905) (lf 11543830572) (lf 11879456905) (lf 11879456905)) (lf 12550856883) (lf 12618104422856248672278) (lf 140203773485287)) (node (node (lf 837756402579759250) (lf 17046929534) (lf 837756402579759250) (lf 837756402579759250)) (lf 16980091037) (lf 139103053766813) (lf 8255266875)) (node (node (lf 12013887651) (lf 1695811) (lf 12013887651) (lf 12013887651)) (lf 55530505183301) (lf 15504023779) (lf 3408153))) (node (node (node (lf 1105927) (lf 3506535) (lf 1105927) (lf 1105927)) (node (lf 7449468967) (lf 139654889193596) (lf 7449468967) (lf 7449468967)) (lf 1695943) (lf 62129722712165)) (node (node (lf 1286291) (lf 14362402902) (lf 1286291) (lf 1286291)) (lf 105015642742935) (lf 119311441764505) (lf 132507192107185)) (node (node (lf 6375596055) (lf 139649520484396) (lf 6375596055) (lf 6375596055)) (lf 106115691405495) (lf 69825498701911) (lf 14020088513050138345532)) (node (node (lf 1351813) (lf 17047249022) (lf 1351813) (lf 1351813)) (lf 7822338331541218279556) (lf 1044961022799544484) (lf 3211577))) (node (node (node (lf 10268844169) (lf 3359091) (lf 10268844169) (lf 10268844169)) (lf 62126769446959) (lf 132506252353741) (lf 132507057873069)) (node (node (lf 47832447049751) (lf 105563317338136) (lf 47832447049751) (lf 47832447049751)) (lf 94905178115550791936065562) (lf 136903761928345) (lf 2056419)) (node (node (lf 53330676293657) (lf 139650191573046) (lf 53330676293657) (lf 53330676293657)) (lf 7084410014100092207262) (lf 8265145767599913156766) (lf 14093884494345342271550)) (node (node (lf 127005875298467) (lf 15034081376) (lf 127005875298467) (lf 127005875298467)) (lf 57729796874309) (lf 1071983720075411622) (lf 3342663))) (node (node (node (lf 1302673) (lf 3416479) (lf 1302673) (lf 1302673)) (lf 132503030833297) (lf 14430150867) (lf 9298240007367613317292)) (node (node (lf 2214797335) (lf 12215091254) (lf 2214797335) (lf 2214797335)) (lf 106115557187741) (lf 14967070875) (lf 7986667575)) (node (node (lf 123708011454609) (lf 12885450816) (lf 123708011454609) (lf 123708011454609)) (lf 106115624304816) (lf 123710025179297) (lf 3449251)) (node (node (lf 58827026571307) (lf 126458065109076) (lf 58827026571307) (lf 58827026571307)) (lf 745551) (lf 136905372803303) (lf 3375445)))) (node (node (node (node (lf 1597603) (lf 3490145) (lf 1597603) (lf 1597603)) (node (lf 130304812884139) (lf 136354743648356) (lf 130304812884139) (lf 130304812884139)) (lf 15906513101) (lf 7181459499)) (node (node (lf 14027202705) (lf 12886007872) (lf 14027202705) (lf 14027202705)) (lf 12550824083) (lf 119311441748119) (lf 9372022478413690945710)) (node (node (lf 14832345243) (lf 13087637548) (lf 14832345243) (lf 14832345243)) (lf 35738356244527) (lf 123709890863261) (lf 16980599003)) (node (node (lf 55528357404707) (lf 14228676692) (lf 55528357404707) (lf 55528357404707)) (lf 55531042086981) (lf 15504007331) (lf 3178785))) (node (node (node (lf 581639) (lf 3457387) (lf 581639) (lf 581639)) (lf 12819243183) (lf 62127843418185) (lf 59930565189677)) (node (node (lf 14295474329) (lf 15436144742) (lf 14295474329) (lf 14295474329)) (lf 100617260679318) (lf 136903762043081) (lf 8892402629997261095088)) (node (node (lf 12819112095) (lf 13087719478) (lf 12819112095) (lf 12819112095)) (lf 106115691372719) (lf 69825364418591) (lf 139105000063196)) (node (node (lf 15369347237) (lf 117661166649416) (lf 15369347237) (lf 15369347237)) (lf 1630279) (lf 57731273482311) (lf 3277117))) (node (node (node (lf 7379382255801213173892) (lf 3252619) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 62126769446929) (lf 123709085524113) (lf 132507057823917)) (node (node (lf 100615582834835) (lf 10201194520) (lf 100615582834835) (lf 100615582834835)) (lf 9224227824150620029098) (lf 9150593986187708924056) (lf 1859763)) (node (node (lf 123705863954589) (lf 109963645616186) (lf 123705863954589) (lf 123705863954589)) (lf 1581121) (lf 53332690051105) (lf 140204511576254)) (node (node (lf 11208532105) (lf 15436734566) (lf 11208532105) (lf 11208532105)) (lf 12101532530700077023240) (lf 57731273498697) (lf 3457353))) (node (node (node (lf 1433735) (lf 3539325) (lf 1433735) (lf 1433735)) (lf 132504104607889) (lf 8043744303020015894674) (lf 69826572574823)) (node (node (lf 10268893321) (lf 1597596) (lf 10268893321) (lf 10268893321)) (lf 16980091067) (lf 68725987057755) (lf 2040040)) (node (node (lf 8265006124671490523280) (lf 13893107776) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 106115489988768) (lf 1013431976714764496) (lf 3211529)) (node (node (lf 96218878664867) (lf 139652204838996) (lf 96218878664867) (lf 96218878664867)) (lf 1679555) (lf 16712016103) (lf 3490133)))) (node (node (node (node (lf 1122437) (lf 3391845) (lf 1122437) (lf 1122437)) (node (lf 8707709976289488486564) (lf 136354877866086) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14832738445) (lf 16846266603)) (node (node (lf 5570256915) (lf 13422362631) (lf 5570256915) (lf 5570256915)) (lf 3691405335) (lf 118211661586583) (lf 62129722499121)) (node (node (lf 14832607389) (lf 116559775957036) (lf 14832607389) (lf 14832607389)) (lf 69823350956079) (lf 139103053652125) (lf 17114816699)) (node (node (lf 1351843) (lf 15301640259) (lf 1351843) (lf 1351843)) (lf 117111747322053) (lf 57731139018789) (lf 3211559))) (node (node (node (lf 1630343) (lf 3309935) (lf 1630343) (lf 1630343)) (lf 16040452267) (lf 53331750363153) (lf 68727060930637)) (node (node (lf 1286277) (lf 16912449543) (lf 1286277) (lf 1286277)) (lf 8120705079) (lf 136904298930389) (lf 1007735)) (node (node (lf 14966579355) (lf 116560447045686) (lf 14966579355) (lf 14966579355)) (lf 140200686117023) (lf 123710025195735) (lf 139104060407996)) (node (node (lf 56628540203047) (lf 131954818023496) (lf 56628540203047) (lf 56628540203047)) (lf 98531217821735768159698950) (lf 108203214782563847118569510) (lf 3408193))) (node (node (node (lf 918820095555379332) (lf 3449251) (lf 918820095555379332) (lf 918820095555379332)) (lf 12953460911) (lf 1728595) (lf 139104127590605)) (node (node (lf 118209782161559) (lf 123155503644696) (lf 118209782161559) (lf 118209782161559)) (lf 1548349) (lf 6241869851) (lf 8121147495)) (node (node (lf 106113677893785) (lf 117660227125306) (lf 106113677893785) (lf 106113677893785)) (lf 4362592289) (lf 12986944728738600452128) (lf 3195139)) (node (node (lf 15637733513) (lf 16644694136) (lf 15637733513) (lf 15637733513)) (lf 128107668971721) (lf 66528037642341) (lf 3244363))) (node (node (node (lf 927837191354318982) (lf 3441023) (lf 927837191354318982) (lf 927837191354318982)) (lf 3691405347) (lf 186923151433810) (lf 69826438291503)) (node (node (lf 119307280507017) (lf 14228357204) (lf 119307280507017) (lf 119307280507017)) (lf 12953559213) (lf 68725987057741) (lf 2056315)) (node (node (lf 3422871587) (lf 125357211287616) (lf 3422871587) (lf 3422871587)) (lf 680003) (lf 1013431976446263456) (lf 3211535)) (node (node (lf 1053944579064430763) (lf 131955757547606) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1925327) (lf 136904835899593) (lf 3473751))))) (node (node (node (node (node (lf 1204357) (lf 3211615) (lf 1204357) (lf 1204357)) (node (lf 59926403964965) (lf 126458870415456) (lf 59926403964965) (lf 59926403964965)) (lf 1679437) (lf 16175145161)) (node (node (lf 9731940489) (lf 10201653272) (lf 9731940489) (lf 9731940489)) (lf 1532083) (lf 990910679573217476) (lf 140203907735783)) (node (node (lf 102814874558611) (lf 16107405424) (lf 102814874558611) (lf 102814874558611)) (lf 139101174472861) (lf 139103322218715) (lf 8523833451)) (node (node (lf 15235063971) (lf 139650862661696) (lf 15235063971) (lf 15235063971)) (lf 1859779) (lf 6778806307) (lf 3211543))) (node (node (node (lf 1351813) (lf 3408231) (lf 1351813) (lf 1351813)) (node (lf 7449485359) (lf 139654083887216) (lf 7449485359) (lf 7449485359)) (lf 778319) (lf 15772442795)) (node (node (lf 10537345171) (lf 14227767303) (lf 10537345171) (lf 10537345171)) (lf 93696104730988573316399126) (lf 999917878962077846) (lf 13577312604388730732592)) (node (node (lf 6375612447) (lf 131952938975276) (lf 6375612447) (lf 6375612447)) (lf 69823216672815) (lf 1826911) (lf 1711436586065690716)) (node (node (lf 1417381) (lf 16644595832) (lf 1417381) (lf 1417381)) (lf 125908377247941) (lf 13134568226422339960868) (lf 3359031))) (node (node (node (lf 9731907717) (lf 3457393) (lf 9731907717) (lf 9731907717)) (lf 1450033) (lf 101553901350691461298487312) (lf 59930162339885)) (node (node (lf 47830836387863) (lf 94568200896536) (lf 47830836387863) (lf 47830836387863)) (lf 34638710399027) (lf 136904298930377) (lf 811091)) (node (node (lf 1318945) (lf 131953610063926) (lf 1318945) (lf 1318945)) (lf 140200551866527) (lf 140202699612375) (lf 14093884496544902529086)) (node (node (lf 12282355879) (lf 14228774996) (lf 12282355879) (lf 12282355879)) (lf 1646665) (lf 1071984270166999206) (lf 3227973))) (node (node (node (lf 647215) (lf 3219847) (lf 647215) (lf 647215)) (lf 16174686381) (lf 5839151123) (lf 9298240007368016167084)) (node (node (lf 7895918115861830975622) (lf 138548666662936) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1423172670715281452) (lf 14832853147) (lf 8523800631)) (node (node (lf 106113677861009) (lf 136351925076026) (lf 106113677861009) (lf 106113677861009)) (lf 106115691421873) (lf 123710025212113) (lf 3326211)) (node (node (lf 127554490237064) (lf 117661971955796) (lf 127554490237064) (lf 127554490237064)) (lf 8560262142083443769480) (lf 136904835916005) (lf 3293521)))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 1335431) (lf 1335431)) (node (lf 59927477723173) (lf 139653010145376) (lf 59927477723173) (lf 59927477723173)) (lf 6241755205) (lf 7449960547)) (node (node (lf 14026940553) (lf 12214919222) (lf 14026940553) (lf 14026940553)) (lf 12282388643) (lf 12618104419007622332438) (lf 140203773452463)) (node (node (lf 981871590655615122) (lf 100067101294636) (lf 981871590655615122) (lf 981871590655615122)) (lf 9298023808194401632412) (lf 139103322218709) (lf 8255135803)) (node (node (lf 15235113123) (lf 1597519) (lf 15235113123) (lf 15235113123)) (lf 55531042054213) (lf 15772459235) (lf 3522841))) (node (node (node (lf 73735) (lf 3359083) (lf 73735) (lf 73735)) (lf 7449600047) (lf 1827023) (lf 68727060930667)) (node (node (lf 1745043) (lf 15033491552) (lf 1745043) (lf 1745043)) (lf 855784546461073558) (lf 123709622509769) (lf 132507057856721)) (node (node (lf 6375858207) (lf 102266795671606) (lf 6375858207) (lf 6375858207)) (lf 106115691405487) (lf 53332690001951) (lf 1711436585126035516)) (node (node (lf 1876133) (lf 13422420040) (lf 1876133) (lf 1876133)) (lf 8412634141899923931268) (lf 1062975421309026468) (lf 3359035))) (node (node (node (lf 110511187435657) (lf 3391859) (lf 110511187435657) (lf 110511187435657)) (lf 35737416605713) (lf 123709085556881) (lf 139104127639781)) (node (node (lf 84022336846697872777953286) (lf 10201096216) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 94905178124557991190806554) (lf 9150593986187843240136) (lf 2056403)) (node (node (lf 53330676293649) (lf 105565599039546) (lf 53330676293649) (lf 53330676293649)) (lf 9371810785588751483038) (lf 9371954918371161129118) (lf 140204578824383)) (node (node (lf 127005875364007) (lf 15301640271) (lf 127005875364007) (lf 127005875364007)) (lf 44535120437257) (lf 1908841) (lf 3375433))) (node (node (node (lf 1433745) (lf 3441021) (lf 1433745) (lf 1433745)) (lf 12953460881) (lf 14698586323) (lf 1957999)) (node (node (lf 2214797321) (lf 12483526714) (lf 2214797321) (lf 2214797321)) (lf 139101174472891) (lf 9224371956933029675162) (lf 2039929)) (node (node (lf 7084274890716363292816) (lf 13087801408) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 106115624304800) (lf 123709890961617) (lf 3514795)) (node (node (lf 32438613270563) (lf 131955623329876) (lf 32438613270563) (lf 32438613270563)) (lf 876623) (lf 132506789404873) (lf 3391829)))) (node (node (node (node (lf 873787397950718084) (lf 3514795) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 103915460010125) (lf 138553766936676) (lf 103915460010125) (lf 103915460010125)) (lf 14832738501) (lf 109412288176133265261609002)) (node (node (lf 7674638256168252833928) (lf 1597447) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1548453) (lf 122610110881991) (lf 1974385)) (node (node (lf 14832378013) (lf 109962706092076) (lf 14832378013) (lf 14832378013)) (lf 35738356244511) (lf 139103322218653) (lf 16980598971)) (node (node (lf 55528357404677) (lf 14362001475) (lf 55528357404677) (lf 55528357404677)) (lf 55531042021381) (lf 15772442787) (lf 3457315))) (node (node (node (lf 1122439) (lf 3211631) (lf 1122439) (lf 1122439)) (lf 16040468655) (lf 62128917192781) (lf 68726792478765)) (node (node (lf 1253509) (lf 16107233392) (lf 1253509) (lf 1253509)) (lf 104465886920854) (lf 119311441666201) (lf 1085498367919390896)) (node (node (lf 14966595743) (lf 109963377180726) (lf 14966595743) (lf 14966595743)) (lf 106115691372703) (lf 105784551419033653416149022) (lf 139105000063164)) (node (node (lf 15369281669) (lf 123158724870216) (lf 15369281669) (lf 15369281669)) (lf 56630687899719) (lf 108203214782563847118798918) (lf 3277119))) (node (node (node (lf 112709673787525) (lf 3375481) (lf 112709673787525) (lf 112709673787525)) (lf 11216124826914795126800) (lf 132505178546321) (lf 139104396091597)) (node (node (lf 118207768879251) (lf 13892780056) (lf 118207768879251) (lf 118207768879251)) (lf 9224227824150620029082) (lf 6376104027) (lf 1728691)) (node (node (lf 106113677910169) (lf 12482895930) (lf 106113677910169) (lf 106113677910169)) (lf 4362592317) (lf 53332689952801) (lf 140203706269886)) (node (node (lf 15637733541) (lf 16107044943) (lf 15637733541) (lf 15637733541)) (lf 12101532530700077006856) (lf 66528037642343) (lf 3490121))) (node (node (node (lf 1433759) (lf 3359103) (lf 1433759) (lf 1433759)) (lf 8855301943827497320592) (lf 1744981) (lf 62129856897071)) (node (node (lf 14563877015) (lf 13423050824) (lf 14563877015) (lf 14563877015)) (lf 103916399599773) (lf 68725718605909) (lf 2040024)) (node (node (lf 2617548835) (lf 116561118134336) (lf 2617548835) (lf 2617548835)) (lf 1597507) (lf 8302034753247350751392) (lf 3293449)) (node (node (lf 102815948431523) (lf 123159664394326) (lf 102815948431523) (lf 102815948431523)) (lf 1794253) (lf 15638257865) (lf 3359063)))) (node (node (node (node (lf 11074084997) (lf 3424613) (lf 11074084997) (lf 11074084997)) (node (lf 8707655931444491223180) (lf 138553901154406) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 15906480269) (lf 15906726059)) (node (node (lf 1237139) (lf 13422878792) (lf 1237139) (lf 1237139)) (lf 4228309031) (lf 122609976533143) (lf 13577312605488510992464)) (node (node (lf 121508719730829) (lf 117659287601196) (lf 121508719730829) (lf 121508719730829)) (lf 69823350956063) (lf 8265136760400524181660) (lf 16846250171)) (node (node (lf 15369281699) (lf 15302418532) (lf 15369281699) (lf 15369281699)) (lf 125907840344261) (lf 13134568226422340206660) (lf 3227943))) (node (node (node (lf 1122313) (lf 3342703) (lf 1122313) (lf 1122313)) (lf 12819226791) (lf 62127843385361) (lf 68727060930605)) (node (node (lf 1745053) (lf 16912539772) (lf 1745053) (lf 1745053)) (lf 8120623129) (lf 123709622493337) (lf 974947)) (node (node (lf 12819095703) (lf 117659958689846) (lf 12819095703) (lf 12819095703)) (lf 105015911309487) (lf 140202833862875) (lf 2089087)) (node (node (lf 10846928735012479320070) (lf 136352864600136) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 127008023060679) (lf 108203214782563297027211302) (lf 3473729))) (node (node (node (lf 918828891648401540) (lf 3473785) (lf 918828891648401540) (lf 918828891648401540)) (lf 16174686383) (lf 5839167571) (lf 139104127590573)) (node (node (lf 100615985488019) (lf 125354526933016) (lf 100615985488019) (lf 100615985488019)) (lf 35738222026797) (lf 6376087635) (lf 8121147479)) (node (node (lf 123705863938201) (lf 123157785346106) (lf 123705863938201) (lf 123705863938201)) (lf 4362575921) (lf 1585320401457348640) (lf 3227907)) (node (node (lf 11879620745) (lf 16912449615) (lf 11879620745) (lf 11879620745)) (lf 8560262142083443769540) (lf 62129454227529) (lf 3260747))) (node (node (node (lf 1187857) (lf 3473791) (lf 1187857) (lf 1187857)) (lf 3691405331) (lf 186922681647172) (lf 110620845065368920025317422)) (node (node (lf 10805780617) (lf 14362574934) (lf 10805780617) (lf 10805780617)) (lf 12953559197) (lf 68725718556749) (lf 8523849851)) (node (node (lf 87650737709102135901454371) (lf 126456722931776) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 811075) (lf 1013430876934635680) (lf 3244303)) (node (node (lf 1053944579064422562) (lf 136353804124246) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1794243) (lf 16712016101) (lf 3490135))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa625fac3890c5616ba5f9cb5708f92fc625886f697df1ca45f6ca930d4d2fae0e18aa697d30edc2dd425b84d2096c03e4b018b3e2086580882097cf12f437b4be585fa0a623c7c6390e511dc63b8878e8efb1df40344be3876e2f862c185b697bf27d45eec0bf121904f609e811097b717cc3794bd98f820d925ebc23103f92f560e582b097a71bc440e8b6297a31054209873c979f1b445e6c1af05312f2e2f285aa979310ec2b14bc78b462bc423f4bc581c20ad251bc711135a230c3688a3712191f763ee83f097871b4414c4bc18d7e1bc25dfc0b312192ef62c1859e977703742524bb9871e177c2d34bb789721be25dac5a317671b1c23f4bb1871e2b625d7c38f09012eb618882b0975712e437b4ba989961bda5d3c6dd14412e9606e82b2974717ac2d540f981f2078a5d0c6070d752e7e32e85aa973b070c15847df874e16ba3b1c3f10ec61f7a5cdc1b90b752936366858f149a1cd25cbc3a50b592de65bc81b1172d2e6614282b4972f079c2d585ad083200841d64b9581ba0ad25c9c58d077e17a42e44b358e0a0c843738b350e512e4624183ac971f1684361872896730b5416987210272043a0bac1750e6e105c59c45f98bf21bd25c6c6e90cea14b4352848b10821fde43c87f689cf0284273810e9717059c137837297130ba45c3c28705311ede3c0883b0f6d2e162ee863917071bc45208728970306c40f34b7f826e024403e4b7d817623125bdc30115452de60d883a90b592dde29e847109412dd606c807c96e702ec47e4a7594ea1eba5b8c25f00f92dbe34381cb0b8d2db6366875296d7194c5244b0f8e222c3a5b4c27504c201f25b3c45700f91f66048823700f91d6e3ad87d907e12d9633a852d0e952d8e2c185a096c309545afc4410d4d2d761e285f707812cde37f872882eb1cf439c864b0cae2cda0b9c17300da05d2306c60d0c1e167a5adc45f091902061e9808107a11d36364847e8e971d3435e874a96b31c2c1644b5790de1fc642e87f096ab19d434f4b5391b22d4605f88c4969f16442d54b4d95c61a9a5a5c7db07e128de1868a3696930bc416b434785be25a21a2c345068e01f25a3c5410ea92d160cd81909687066c0f14b418e2e1c745164af3865e2bca59fc52d0e912c9e09882d705b604d45934b3d86860aca59dc609147d28de14c80ad146d2ce63898b378e2a101259ac74916672a444344b3186760cf403e4b2f83d206040f54aad89f6158a412caad10492cb619682b29657071c03e4b298992057c0804b27847601f2592c19f03cd2c8e2c685a89643068458a4b1f8ca616aa58ec1a704ce07aa58dc8450edb1db442d86f096330d2c1594b178396079a58ac30b05312c4e26586fa96231c4439a4b0f8d0e1d4a3b5c76b161b21643784b0b877e1292584c6ff0c8a1ca2583ca570b752c16382872a96071b143954b01909221c257fc263034e07aa57ec1c3051e0ad257dc5830ba6168a57cc3390ea52bde00b8af587020e0c1f2405d8436087420f805c95e70cc403e4af1904221243f94aef838e2bb619a82b695d7070c14782ae952f2a5c2ae4ae9846a2b9e09a807c947f133437d47ef8fde21b4421481d947e2072572c25d00f92b8e4218ae190da207256fc19d05312b76144829895b70f9c1f2841107652b6622f847e95af0efc2e4479190ce1e4254bca970fdd2b5613181a703c52b4e569826304ce2602569c91304e2249a568c65f0e6d2b3e5278858959b1304565c6090df526564ca80169593114c1f34ac7835e26e2562c4cd098627c2561c8a9138e01f2560c98b113e28da40fc85d103d254e4a98891002d2afe4dc85fb13792af626684b713fd2aee30081af03cd2ae613886b8956f21dc1b24ab58e8a2ace548880c956304f40874aaf89561bda556c87910812aae1908748955301a41f8877d10ce1f6a553c2b1056a04fc0734aa58a361ce2551c7110e6d2a862f386f4902b205c40a4a9f85fe23da54ec4c50df12a6e2af8a9990d62a5e436880e952b11b42524a9394c6210a53cca91108121de53c8876905321744144a9190f221da547c82910ba21f2546c28505652a2e42e885a951316342f585c6950f16e452a8856950b14b42af4a838a4e1d123d4c85d0f512a0614281cb056217242e5859304861a4a53fc48d14fb21f43fdc85d0ff529ee16e862b0e6d29e643c87ba94ef11b42504a7590f221a2426c89f131602ec05b80a9002e16442d685ab08320eb23b9c84d0d95011603480450ef621943b94a7380b208823c2c7cd0ed301a43b4878494e301344694a6f83120742536c15b02da01f2535c38908fd29a632a81b50b55299e139804d03d11fd625c89b48edf1dbc3fa4a658f7a298e436886a94c3131437b4a5f816623da52ec4590af5296e05f88f694b30c041b64a579036295643c88248f4f21e43d34a53813e0ad20c3c1870b311d8630286f48ebf000c3b0875e94a3212441047c18ee21f02527c86d0fdd293628385130809292e00183f10ebe21543ee4a4986021cda523c4030a45291638287288ecf000c3b4876694870b743944a4190d628fe4368858947b26cc05a88f69477069c14c4a3982c6055403e4a37833a06b400b4a358be2072c0f44a3392aa25844ad8a31871e11ea200c401002d06f60de86770b710e8e1d18486945f28bc50885d7142528be2ee85d31435) (ReplayFast.packedGroup 6 0x21e2537c0ad10f126b605688f4935710dc55445ed8bda1bd24d3ca910e8d268e00a801312a5268600a801310a124d600a89348f0b0054009886687230e4424043bd884a1e141de499f84a21a9a4cdc5ad0b5610641d649998d1a17124cac32d05d60dac12d899181b2326a4c7c58f0db1262e38e82d492df011c04b45878b0e1dca085c10b07fd24d600988f4922b01cc57a46ed8dda323a00bc8b7002d225e457889690f322fc43c486d910e21b2433c8bb10cd2196447886490bb225442e48f59152265242ac8ad10a9214e45a885290a3222c428484f9166213a424c8c31091211e4468846906b227c41a44ef8e2a13ba468c029172122962168b5c880b22942024809914620223dcc02d0f710e0e01e838286ef22641bb489b807629ba1e2c42d07890f0621683c0878710b41e14833914a20ca1dec42507790eee21283ba877310941dc43bd86f60ef21ddc37b07750ee61bd83b8880b226c2024015802a1012005c00b0809004e0098404802f268c00b48979336005a43cc9ab002d21b6468801690cf269c00b4865926a005a42ec96f002d21564cc801690a7268400b485191ea005a427c99f002d21264d68016908f245400b48359316005a419c991002d20264c780168f73225c00b43ff87fe005a1c1c383002d0dde1bb8016870b0e1400b43f587ea005a1c0c381002d0e1e1c380168f471ee43d147798f721de2034c80900d1000e40480028fcf20243f3477790121dda3cfc8550f3d1e6642a87988f1321543c447cb90aa1f2a235c86708d520be4338b4a8ebb219c3ae480390ce200a3bdc8650ef5205e42e882e8fa721743e947eb90da1faa3bfc86d0efd1ffe40b87fe8faf205c3eb478390921e0a0bfc84902fd20c642488469057212441547d590921f523cbc8790f2d1b2e42986ca905f214436547eb909e1b2a30bc8330c2d1e5e41786168f0720d430b477f9062185a235c7eb08d505fe3cb817e80d31e0c034477b8ef601a23b2c77f00d1000e3b2800296f31ba460e4b2780162de21f8c42907e105d61c0817495eb01e45934adb95ea2b6a022c02f008929361c38a4c99370a3415941bd8dd606f261ac607186913be23784ee97230e045c84b638ba62d8a5aec38316b92aee0298aba837f00cc0df40cf8062033a0e0c033038111ae1be846a8d0310a43404445884611121cdc379073519fe214867e8a77109c29d4537884e14da29cc4270a710e661bc8398808700bc02143bd806a0ef21ddc03507750ee601a83b88887108c22144478846111a069c03101a5034601880d0987310c461c47b786861eda3ecc4310fb12dfe2178b7e96430a2459043ad87020eb202ac03700a9116e215845a81cf00e407340e580720392537c23914dd1a46218869083a300ec0e8454f885e153a23ac38508e90eae1c083aa875f0e041d743b187020ec2349c4310d25061e1c381868b330e1c2cc4551885e15422a6c42f0a990f161c183c487830e0c1e0469588621a521e1c383078503a601c80e8986f08f461b40ff806e03fa273c11509cd326633a8c978b0616e264acbfb0e55324e19c837299230efc2e24c8f88be03242464c01877e30023c0c78100d11ede38e875886571edc195475d8eba000a646c04703c51f0e42f8a510b4d1ec63e187b08f5f21e43d74ae981222ba2645c5910321322607082b2990f176c378477390f21dca642c1f705a91f6e38f82d483f307e40c843f187e219fc3ed8867106d320e54888569903312420e802300c131fe07182b298fb1b443aa4c7b8c461d540e386d105612fce5f9872a98f303742534c3b987601f414682af807200ec1574c3b92b230ea63bca410e4d104e209841b0d6d31d636e8c738bae1bc2638c10f05ad31be29a8533155131b634386b28f2b156c1e4848a82a301a40a8877b10ca1e52635c06f00da0d4a634c68d0ea5319e217842b0af92db6520872a90771bfc39547b78f6e01a23c0c83b0f010b663438b6d183d0b4e16c86d105a531964af896b0a5a2572631c65b0d6d0ece1c083b298c317bc34386b898bf117c23e486b886210b42e5476b8ed621aa595c2b3056203645954c5d8bf616c262dc31118b319bc3a34c57827e01f25d3c6db174d2a0e3378a8298ab0cdc19a807c98a71b3c3a84c5184de2b92311c7570eaa10c436886230562072c3484c4f86920d2c03e4c4d81ba0402625c7f710ad31260268096948f0fe45234c47886210ac35c4c458bba2f065e085a0987b238461e88d298871b1423d4c4184de01f261fc45f091d14960e4868f0b8d148629283f70a412e060258b80987b072c5c94c3b912201f261cc58d0b1e1a5261bc62503f530d61398c3380a207a2618c4650a52122a617c86f0e4d30b637f874898571b7c37847c790aa1f1a614c6df184f17743784c2580a607a242dc85b10ba2112611c0c5091d3086266860900a60fa260fc6870b8930762ec83b718370f4424587f70f9d306625284a708e2153a60bca210dd6253260aca030dda2532609c26306d903fe045801d01fe0152608c6050df51f863f083f089df142c2774c0f887a0f52573c2b5056608fc5734c0d89460f6c2544c0b97fe2d5c3954c0985c22912603c8210b41301622f838f180711fc578859e9803014c1f24bff89f611f25fec603098e1bea5fdc6c508f92fe60dc82b4977b0e3c5de4bf78612)) (q (ReplayFast.packedGroup 6 0x69c5e187369bbf17fc37a4d7b8dee12d44aa8aaf12b61bd46ef8d7b0bfe25826bdc6f50b9e33344af86050bea25944b1843b177a207c422830116aa35ea6efc6f7096a2554557895b0dea173c2ff89610c0a17d44b289631bbe207c5de4ddf908a2554666895f08761bd42e78b5512d628dc477895911220c1c39c850d0a3a37744d18b310c321d4a6e6c9590e7a1cdc286851d1b9935ee551896a95cb37746bd8c5502a62b941b64ddd82c209bc1ba4ddb8e261cda6ecc45f08fa122c6eaca4f0ff1373e2fa8962999b333437a4dbf84861a42666cdcf0c56173c5f8895d17ce256c6668dbf12c217d44b18dd51ba225526ebc59f15e32bc423d4dd58b0630126e7cccd1b9d374e22f84771465374626386f69b9f256439b873d0e2a1c4c28989a29b9b1c4c4d14dcb815e03044a94dc98e6e1cf43898dba9b8f0c045e64beb85122faa6ddc9590a1636ea0bac6530e6e05d436685a89b8b1ffc4164dbf92b2371438a87131b7e268c289873c9b8b1ce439b85071b7d370e30c87369b8306b40ce89529b3b36743a84dbf92b2193c32e89a29b7b16342e44dbb8a32268a6dcc5fb163d36de49787051295367e1708d9e8f7f0d9435388310f7d2996128863f06ca29943944a77895629da6dac23f04821d4a11cc2391b6932161498c84820f0a5408382d69b6b06240fd4b7184e62dc26d9c38f0b061ba41db8c0515b21fb43f98a550faa16dc34c83d09b63069c14382f1053136be01380c29b5b0a141584b2d851a2cb26d5c1b9175936a61dc87cb0fb9369e09980e49b4b114c1f443af80520eba5bacc5505620acc0e78b749b4711942338a4a98c70a3c148838084fb09f413f875c84db09b42288c6294f31d1453c869e9b432cdc549ca930d41367e16e82e5122223bc68681a11a25367633785b69b370c2465d81a11359366652888710e51365e372852d0e8936563948a930d3d364e2408cf907162aa26bfc86f0fe235fa6c8c59f0d8e11ea6c7cd4d124232ec0d08d429b1b12a40728d8b827e0dba6b2c2fd1ac92ad655a855a9a8335146a04d89920a35a605e8d689b0f23b405e88649b0b02f441a4b0b81c211cc5854d7389f635cc3934d838faa1fca6c0c44102962ab2307c60f0ee535fe22f8bfe9afb13ec393886f0fe2207c65d81930b421b1c5ff4d7b98aa0dba6bcc639071e1ca44378d778fe2207c5d9cbb30b3d0f762bd83dd0af135d6531872a9ae721bc3f884809ae302b44244d6f90b235b65278ad89ad721bc3f8847a9ad3241405688529acf0bfc4774a7384d229ca6b2c36f06ea09a45984d6385fe23f24d6c0bd1359358614184630fd5357e2c2859e9abb1b1c2dd4d278d0a1c643a849d3885210942c0858d1a4e274a6adc0ad017a2022683c88911e62aa2193c82f064e341c5544d5997f61c9a6abc911061223ba6aac595039a171a686c29905160a246864be5836a2f926a9c3210e8d3546184890c9a9f241c18489269a9b240418489209a97091c3504d498ce61d1a6a3c3390565351617f82fd11d5350e48080ad017a225a6a0c285053234fe0db81b5034a34f642380ad11d534ee21184270ab534e614588649a6f0df41bc847a9a6b118423e499d884610a434f48b1939e26744588aa89a6711c436c4d318ce216da680c3751a020dba697c3ad1a5b16442d74d2b817a21e2694c2ff1215349e36e85b69a4b0a1419c82b09a47278400a800b002621e2690c5270e9124d64e389349a3f194c39a4d1d8e261c5460e4c9d9a2e327268dcc1d0cae260268cc44d0af5345632c86631a29345e329865d1a2b276400a800b0026005a64eca1313a2195c00a800b19390ca636f8b5a864f0ca4193877c9a2702b4686c0bd12a51406686847d081e1402688c0ad017a21b23e2c4f30abd102e205840909011d6e185830d11d5161e1c283870db10e6e3f0875b0ece1f1414085870735103e23e840f08fd14063b188050a01343e1be837908fd343623084d708f9049e09281270e91342e21484270e8933de385853119ed342638583231a0f19e43a34d05902e21f2681c3191979340619b8b6899ff0b7416f8cbb1256242c537c1b3034229ba67ec63b125533ee33a86e30e891f9e22187e70f4118b631685850b4133e623084f308f933de192874899eb0e7c2f485a899e71b944ff4cf194f21a82677c30d121133b65c88908926b002c49a4ceb8cde1d4a674c30d0e71339e18688fc99cb0dd41b7833704b5338e24d82b48573031415c4c1d92ea3072670c97b096225e24d0c00b1341337e18e831f0ec9337657087d099b7293c5d74cc58602331266cc70b06322cfa66bc1b919ab0ac415a813f19a7027c0734cd1829a2402667c93b002a002c0098864999b0c344774ccb949e1202664cae30d41331e056885c998b0c344784cc38fa2293c5708bb499831c2c59f4cbf8b1a179c2d54cbd8e1632a265dc285053132e62e285c904821a4a65bc74514fa122a65ac2370d2132ce1c785a290ef21dc6544cb18616231a59fc6e5167d32be14c8cad861a2312655c4b517b532a637186750e8d329e2c185ba9347002c4d14ca586021ce2651c9dd0e7a192c32b878519431c5439c478580161e1264fc52b0a622aa22abc5570d4d3276009884e991f118c23e4c1d802a004c005885c972302f4056886696bb18ec5dc4b4b8512068414c4af58512) (ReplayFast.packedGroup 6 0xaca739c93d017e23b2738c90f04a2251a737c29906122312736c05303d539ae02881ea8f27110434d87968e1b1e043c98aa9020a1c3416541398272039a734c28f039a0ad2733c01d0201269e37f86e30cea2cdc6d0886906b6269a010c0210765399614783829cc7079404681e6978b0a445e24e618b1a06c40cf83830b912d261438b48934323ec4d04e5f905221f441687ff0dca122c36287449bc30edc372852d1bc21b0c3638cb69cbb2774327865d0f09396e4ee86570c961e1272cc5f7077e172a72bc7170e42348a72ac07900f60d4a699c71b1a65314e216842f0862314c2544e53834a2b72728c33906d9393e38086330e5139360dc81e29c9709bc12e8c5500fa392606c82b6895b03742568a94980f301c5844b0f8e2222445878b6906762d9a723c81d0b411a3e347833b0ea5391606c8100964717945914e1d82c23872721c6830b263242720c27103c938fe34185930b8d38760a9807c96cf31844488b6682bb05741ba47d986720dbc1b68c7d0fb1343670e872891231a1c3a881430ea52066448892f10320aec686894e9c7b1bd43048de704c635940d382fd05320db414480ff067638ee0e881e29acf2ccc3a34d138372079a31bc7010c6e1ca2686cd6711de34340ce8d129c7309bc12e827116620dbc5bf87550eae1c646f386909c6f007402a4e358ba23282719c639166d38c6488864512c12c0e4108b36900f298c52784fb16062ffa29cc8070a7129b619d8a6c9c5f0a2414589529c5b33e429d4e2b89f6157a559c7491566157a60cc46d09563062714c6eb01920edc61f4cf199e21d1a711c87b1be72b842cf4dd389ee2aa2650cca90cea33c2519c5fd147d206646588191676255240cc8cb10322ea44af48199032258c2fa8ca112ba2a8451986f8994320644b18bb78bea2eda40ccddf112224bc37583c7103225a44b085d51be62edc4ae83b71942256c27d8dd31c461fb41518dff8fee30fa6f9c5d50b0618146ff896508762eac4ae83b71be633762cf8cdd07a137fe40c89690c0a17fc6ff89649c4f17fc37c4e258bea1be260dca4f08f528ce4b0881912d2132c262895f12b6117c51985ed12c92a3e33a8a8e8a5f0e3c60d45298a5e14a45544e238b36160c6e985bb1c4320ac3f948918ec2224270fc5271b39224644889649c3b1b0c2cf4e1b9ace253a448cde712c61bd430489551bbe258440c89690c72173c448895b177a208c3b7838f1c361bda6e5c3b7091d22465308aaf1122372c0578bea8b831b4438c871b056215343ab85c10c0a1a4263ec133026e31f25f6cbed0e5d28ce1c785df078e18e42cd847709f628cc3f987f114a221bc2cf86c30e4d386e40c896915b212044ae84fb0962257a70cc49905652e6e52a8b9b0569385e0a38e089c2b18bc38087289c2719e43398aa895372a6c3954a9995321caa708c01d004e079a707c43b0bb22d52706c5f50b950f3e1e784809b07360c1eb4d738c720e3c6b94e0b8c72177c5f74acb896a2b2a704c63908762ef4556881510452a3e6548a8f0b79381e22f8c0b89f6302a702c86f0fe22ffa701c8150f2a11ea700c5d10dc619d45f04c998ba232625f1c6e50cea2f8a6ffc63912c137f635f86c318ef31dc3784df394c237ca6fdc3890b3d37e633a8da09bef0bf465d4c7d98fa0aca6faca4f17fd32fe6e28490983312942508141013e03925c6cca90d8616da3d5c69b08821c1c3a347a98f561ea43ff887d17192de625384a518321b5c0a18c7e962b069c58a4a7f85620ad418880c514fe1d2a2d4ccbf16f216a25fcc43b0ac109e613c8bf88e131c1c3844df3871e256a6f8c45f091537be1e885b714aa1f3a6f6c0c5020137ae23684869bd319d4654874b0e0e327a384c7091551378e1c683d09b9b21ec440887f15c21f5c41885a307ae1a946dfc193007e091c0f14ccd8d8e16da632c0b9070526ae3848744888311044d545a58d8e16925c6c48d0d8a2cfa5bcc02b0759206640c876112c920665bc894f1032094448881a70616343447748199b9e25546f389630bb233344af843b16f2253c34b86f50bfe25845c688cb029a2064352884310962b8440a85610ac6149c2788dbf0e7e3194557895b177a23bc315830d1b9936fe4b58a370ea21d5439a8a7b8c3236fa40ccb79129e33344af8b8d119605346e789551bce258c2ec843b0cde19d44b58a370ea21d4c29383110ac2206440987c110620d9453d86a6971b379c4b186f50bfe25842c186f71b9e25542ec8ccd12be10ec53084b912b625741c786e9076e117c6f18c1b171a19bc2938c65146e1d426f3c5f50de9378e41286a49b9f182437a4dc98a4e1d426ddc63b0d41328605a88ee9787173c37a4b798dea373c5e1895d0dd20c045bc8dc90c5632844b286f50b9e33344af85ff0c1225844aa858308760edc6f1896b146e1ce42858dbb0c321d443a9833d0a99378e33a8b55104b20942db4b79978633345bc86f50c12378a6f2ca4f18bd32861808bc3199a2de437a86031942378e26886f6994325646e4864b0cae36ec65089a296f32f0c4ae86f7098a256c22f84cd12aa1bd42e78ccd12be17fc30285f512c225944b18583071e10ec37483b707a22de43e7852718ca29543888d9c9bc316dc41688290ffe21f42458d7b8d8a365a5e1c6f51af618ac6ef89610c0a259431d891105fa))) (q (q (ReplayFast.packedGroup 6 0x19c433b88010ff21ff43fb87b115c21f54415880d177a16ec4f9829f17ce28342a6843b024604dc1ea836f008203bc16e8aa90aba1374165454b93c2152a6cec6971bce32c437a85cf1d0e1d543a985270cde36744e08a1f1296160c6e18a010a97152c03e826f121638741b94dc38dd60edc0648cbf0b6d36767438f06996301d445f87110ea60c046e186908b830ce42e08c41807200ec15b45c186721bdc6588623085e1bd462085c099630ce403b8aef1dfa1b4414887550932039a620c6f717e2310403b8aef1dfa0a440734c418672188c217856d0a8a31046494a7b80de01dc12e8e7c8b83170413781db00fa050415b45c18672188c37b86f506e631f453d86d11c32170253dc33906e631f43118de70dee2be434884031df61532536c263111a38e224bcc1f0d0e0f0424b8750910f38e41b68a6d06e910fe6e788d31bbe237c3b088e31bce238421f8a7b11ba0b7437a85cf11ae221c65888e70e221ce439b8aa30c5638544664cb19b9e234c6ef88df0ec2238c6f388e1087e29ec46e82dd0dea173c46b88871e222b7c4668c051c72236470b8374980b02bc060886c94f7160c37a85cf0dee12f45f888d911b630146ce863911cd10fe6f388e10dee1d8447186f50b9e377c46f8dcf11a610fc47387111e1a233465887390e6e18ac70a88dd0aca1d5453d87509c2b1c442c1855308763c545de88d9155e142c46d86e9076e20943378e149963237c47188d31e263c6431d8cb09e33234c47188dd0876233438888df0b061bd42e78f15177a236455788db0dd20edc412866f0ea61d440a1854d07ee100c2858f178e6a0c2c3344825904a1a7a78ac43b1046207c40a88450d4e1a7c1b1866f1b922fe2789c6f70dea173c25e8bf111b2236c6cec3b70dd2117c1c787110b06301423f862b0fda1cd452a85651b393c3646b88871e0f0c04551c7110dee1d846ef8e3915461ce41ba836d083615c409a8b31067237747838e3d0cd13c1e20d84030c32147c3a88aaf0a9938563a987510286153221fc76111c6377c46f86391bce23842c186f70dea173c6e788d3087e237421d8dd311b22abc46d86e9076e36fc39486fd0d8a1c1440c8e150eaa1d4c293866f091637142db4e159bbe237c1998f0d119936fe31c858310d221bc4388a550fa6207c41885bb07aa3a5435381b91b7d374e27d8f07177910fe31c8583119e221446a84bd17e2236446d838f177a117c37483b71036208c40f8cdd0fee29543b7886f086a10fc247848b0b6e11ec70a812d0cee374a786cdcf11a6177c7868f119b3e0b94787cdb1118d3c3631c8b5317db10ec27d8bed0e5e0d8c439881515593c2e0c98ef09e1318e455381b91de71ba42c18ef30b76031441382b314c60d0c76cced90e513c1e410872e9e0b00e401d82b49e0702fc4814b618c721ca4437881f0b06167c1c68379177a21c4418899d10e6205421d8b611b2a2fe4338867711fa2224293852914ee23fa75ac30911ed39c621d82bb11da02b475a82bb05e60c246db8e711c153c064a582bb13093bfe4b882bb126d09de0f28e6304ed3bf60e3834905613bb61a18eed1df712645464ef9916e12ac05780c117d6005a77bc0bf120d3bd637486c30d8a16ec6e2848e9de71ba431c85830b76209c4168a630ffe1ca4362848e9de318e46cc8e949ddf079400f81e89ddb1c741a1828d0f6e0ac415981c7092a1a4431086d8973b0a3c5ce4d5d9aba123a09cc1cb0569029605281389d3b3a7415881e900a23152775c6e30cea18e42e88e350d420c4442082b114aa3ba60dc8e7695070efc6488a83094105ee2c186e314aa1bfc55487650c6619ec3cb879f0b7e05ec0df4ee78dc60c7433e87469dcb012c771c1b103d53b8620c86ba9dbf32b476ecadf1d6538d637f86391c693b6e16e8b871b3d3b6638288189bab1b946ea4ecb998e3b2a76bc19d035a212276ac9ad11f93b4e2e88da09da3240417f8ecf815a02f456f88969d9b02b405e885515bf0a2456f4dd58a5a3752765c8f1053202b414480bd10b93b261908cc09b4318e46d04ec7815e2192762cd9b11f93b0e1438ec19b620a64013819d1a79363e394863f1b1d3afe503887790ee0d9255bc2dd05ea206466c8319156d3af642780ad12053aee38b828705ea0b5a75cc8ed061a3ade0568eb59d6a0a246c34eb591da02b414c819d1b0d3ace68888c49a0b1c2c66c827b1a092c7e0d78b1e9d6313c467488ec9bcb331427887389bab117c6f280ed1baa2ffa757cbeb10f13ab61ae8a9a9d570b945844de589f6157c6f2880e9d5310641d94ea78cde172a6bdc45f0dd214b46bd8675037229fa752c97704a22472581c63916063a526bdc6750dca39dc6bd8829018a21f4159831116c937566ea8b5a9d470c8465e4cc7998e23c2738c2bb1ce13a864c382bb12993a7e42e80ad11e13a7601b803b03d13a6e196836c998f06740d68cc69d330ce41588373038e387274bc33b0d161d4a74ac6391d27160c2e885a09d231b9429687f715222d6c1508b3e9d1f2954746c6e31931037e06f886c9d1702b447e4e89802e02b44834e758522315473a807c9d0f10c421787509d0b0bfc4834e838c321a52740c9771cff02fc4784e7d82e20dca6bdc52d0cea39dc41688290ffe21f46bd848c9cf70bfc4814e7984f60c841534e778b0617442dc4e7581be) (ReplayFast.packedGroup 6 0x1d12077c7610a9603bc45b89d9144a3c1c077854b144a379c37b843f1b9e260415d8123128d152e077843f1bbe373c365854b03b61d844c08a09137a0aec37a89470dee379c2e78a1b0a9a0b943228dd31df227ba2a6c927034e353c65d454b81de1d842e08761116e27642a588191c7a249c1718ddf142619143828de71436160c37a85cf1b3216840c98e850a991b2e077843f1bbe373c36587610dea1bdc6f38bf10b8222dc4ec89bd1426173c25e8a1b13fa251c71e89ef0b0638a4493838f0ff219146f946cb9bbe10fc07781db1b9e1d8437a86f71bce2fc44c089bd0b9e12f450d89fd057627bc2c186e9076e251c1c782850f7e2b641a587ed19a62e6a2b5c0c51bfd076e3b08a1281df10fc6ef8dcf0d2e1bdc6f380ef03b615ac4be82bb12861b2c5f88ddf050a1efc1a58cd3056a070c454c903017a3af2365c9b9140a10ec0a686cb09a222cc05780c117d6213a365c69709563bb44f588191b3e13ec5568705153115ae0ed80ef0dee1bd42e78de70d2e10fc6e786390d9612c425588ad1dda206438288a9136e25c44d9856b029a367c6be831114ca3ad448b48a990321c1445686391152281c4bd89e9177a367c4108d8e91532064382843b1ae625dc45489ed029a367c1e18b611c16366c75248ad8c723bfc53d8b4109f635cc1c786c30d8a375a365c6cb115a2b7c05780bf14a7030442848b58e3a0d0c3a948ad85ba03bc0ed86f70d9612f431c87250dea173c6f38697087e373c4568eff152e2d04738843b12fe23c437483b71b7e2a7a456c2850d2e1efc05f80af01820d2c66982b503862142365c1db0dea173c6f3843f1b9e1b2c456889f11ee02b405e8beb106922b66e7843f1bce1bd42e781db01de18e43658697115a22d44f389ed076e0a1465882dd1e123bcc0dc8a5299630a1437a8cbb03ae1efc15a834b19a522d631c86f50b9e379c45a89fb177a207c47f886f1d9a2a7e16e82f31db122d61c786390dea173c6f38db3120a221c16e82f310321c1439488af90de1fc456c4887920a2b7c6b446cb9dfe2a5c53d8db3092725fc15d894483b703bc37b86f50b9e379c34b843f1b9e17040ed8493097a2fc436588af115a221c4ea89c71b66272a456c8b5115236cc45648af9362227c44346cb85fe0ba440c870511ee23fc476890511fa03241db845f0dd209ec2c186ca8927076c6f384931362227c4dd8e3d0a96245c40c870505c63bc40c98a9f0a9b379c56f8e390a9a0dd4037808b1c75124e24989cd115e240417f8ddd0a99152e17483330a951b2e24787ff0d952a8e0f98616892718e437a85cf1bce10ec24982dd05fe23b448286eb1ba623f41748aaf103223fc38283b71b7e1ca2249c49311f629b656f888b815a200605e88328927124c6f386f5100224144458e390a9a0dd41b6806f01162b7c19981d11032078c38282e31e1520066ee854d116a29b419988190e0a35cc4004a6d8b9e0dbc0a38e09100302fc454454d9662152e71c836c8927124c40c87051ae6152c4e380bf11f5152e2a68a6d0a9618861ba836d067638722a6c03700762b54446454b911638f447544938e3a0ccc7438a6d06d9076e6ef88b313a239ec71c837506da0cec70e890281df377c07788b313a2285c7838ddf01de285c6f386f70d2e10fc6e7897d0576250c091c1db096212ac249862081df1bdc37a85cf1bce10fc6ef8dcf0246152c4008eff01de2a5c658897f126215344bd84bd1b6629ea2a6c97f0b061c4434b855309a22a8c2a687550ea2090c3488619198a1cda2a6c5270a9a370c0a18cea99630aec75c4aa387ee100c2858f170e712a5e4bc82bb127d03be38886f70dea173c34b84b1095618842938a7b168203bc75882bb1bc903be21d8aa301de2a5c5d74b4192820aec4bd4aa3871e10ec6c18bae94f724f415d89768c431c443aa875104861882400c7111bce1bdc34b8dcf050a076c77e84b10956124c3a886218d220fe420186190e6a1cdc186851e89271bdc25584b1050a1c446f386f51bbe12642a38493056a1b640e181d70b3232ec1fc861b061a147c39a456b850a3bf454684990c45076e1428efd0e223a1c6f386f70dea377c3df834b19a60ad401d81c303ba076c62788010b0e030401184d10ad61d4434884030c4215b623a86d88ad715b42b5809690031c4405780a309a21b642cc86210c361d442b287348f7f0a1477e8a8d0c4615760a08cd28a97048c37a85cf1bce1bdc34b843f1b9e270450f89851e020a1477e855d151a188c24c854b140115762e783110686206467f855d140212c4506890b0f7e32ec184892b04a218ec20347bf850a075c0ce81ad056a038443c455d8b9e152e24488bf1b6627cc05780c11d5d13763ff8822880f053421d87be824710fc6e7812306760cf420388bf13c22cc448582ff1bb9101e37b86f50b9e379c34b8ddf0e223a1c1808aa30e721cdc01b803b00d6227c45a84f10c56106c56a8669080618643a885270aca153445784ab08762b0c1c78bbd1aee208c40887d70aba03bc1eb41238d2e170437b843f1b9e048c12e836d06e6101c38883070eaa15b453d440784ba34a41b641238d2e379c65886f50b9e1cfc6ce86fd146e2d0438c871b117a277c4d489e11382287c4a588190d22348c2c186eb04f61d5c20385271c7a24ac31d854b14020edc0648dc30922)) (q (ReplayFast.packedGroup 6 0xa62623c267086210ac35c85cf0de21b743708c469e2b0af449d4c4793aa072c49d4a5994b2063431589d907fa10ac1f984311e3e25d41388c470d72274433585cf0be2181c0eb89d51e2a0c0414c86d11e2d3c7e52c8f1f13ba0b0415e88d71276070c7854f21885a01ec21886d5050a0a242e281d09e3f1d844ec4a5993b20ff41f98a590cd606bc1fe83f30cd62ae44ba85fb0ec227740f382bd12760a1415a80f50582235a55cc5fb035e390252cc9d9031a0fec1fe8c9d1e2a296455c893b12ea1d8478cc2bd13b92ae655c8f189e3b1c447434f19850a2b7c78c82989e37064c65d4e5595c22c3255cc3f307f60ff418689a094b33c4c4ea862b085610c455c82710b9e181c1808f170da21c4456f8a590532395478cc1ad056a027c4194f179362160c39c84f114b23c5c1428e871ca93c5e56f8299032606b42d08833104602bc3b78baf138d3c5617a82870532067438b828705b60a640d68f09814220ca0c6c3fb00f60ff4784865103fa07ec0c681831e193c4e2f8886a9e1b0bd414c4f0987fa0fcc7848f0d0cd60ff403d81fb07f60ff41f98e5305e62682623c5fb04e2311a786c21504262e1c7844f0b815202dc4194f0980f60ff40ff81fd031a060c10a82989e0f235c05989a09dff059428b857a969b177c21d8b4c8f2728443c98a049df710c4217875113c93be61798ade9de70bb46ee8af309253bb62e0833f00f93ba626384b107812ee65dc85df103e211421d869e9993332474942f78526068417b82989dcb21f46544ed9949e2b845d94ecd839a0ac26d0c71f0e3a1a4a3efc6751b41198650a8a230c7228a20d1c1a30cc21f7a75aca27144a3ac637f8b3e9d5f12e426683c09d4b1c44750c73708361ce274ec6bd0e513a5e3788e859c8621624c5c3331315332633a8cc89cfb312c3784e7b8da23a5a20ac6b9082a1aca73cca41161139d627d8c769ce317846b44d39851234e2730c749045e1d1241ec0691079395e1ba836f04ea2cc2721ca4f14c6356271dc27106e938de32485aa8fb7187c3ed4c578c96333a3c5c64b0e6d1e0601b837506de08d40468c5681a71e043c580d29c5f1704158819104760d3a391c58708020ffc3914e178a4e1eda6d4c0ad15be34aa532c65b0c9a348a3f1ca370a161cd23d5c6e91c2d1e5621187aa864f1b9c19345019a1e1402365c6e90d951dee1728a648cdb0dec6d4412b89f61bfc39588691522365c3fb845f0dca14b4245886f0fe211ec43988150f2a2cfc1178b5b025610a4018855f0ab6020c3b287cb077610243bd87e30cea1112333c66707f219b21cdc3790735385e2ec8e16864f342c193469d88461a726c9cd371b2529fe3728a7e8a03109c2804d058dca341256cc37915b12a663728a989c2710a4709444188461102294c4270a5131be2138c6e996f1b9465b4c9f884e327a6d4c4271b5136ce0068e749b470df46d14d078bb236ca5c0c8f91a0d2b9e7828ae6964f2e045934e298bd639825f5c00f17d52f8e2e88be298fb0d2c63e41a984ca06a25dec5d5177934c63008ee499eb1b9c73c443f81d610fa5e5c58d179529ce2c68cf486070c0c53943bd806a0ef248ac06d122934562f78e429647194c59149ad817e26b2688c0b31a2119463288d149a2f193c68b49998b2626624d1c95913451e164ee878492cf1c7c72b48a5850e38ba3e6c03d11490f1601e83c4878700f41e140139032259a005c9e50016004a3b3c46108c61d9c3e687e1077234c2710c2ff1bfd05d618081749c33160c22f83b7071e16ec23fce2108fd2f1e22f85830baa0e3c5e34c1b98361f4270bc3b71036208c3fb8ccd0fae123c33883d1086a368a70ac6510e6d382613386b48027279400a801310911e4e4dc8d8313f11a7634e87929bff02b456f80bd109137ee2c185d50b4137ce19782db030607ea666c5d9076e1fdc52a8ccd091d37965c082b11bc30a444334dd78396366a6e9c26f1cd532361378c8c9b9b0e3c23f4dbf865a0a3415841a983523232694c62b1bf52b5e2fb81cb077e2b5c2e4826f04ba34a21ecc4a907b2128a56bc1cb0bee36fc56b4da98a5a14ac6d44b818c022e026dfc6d5039617dc74e4dbd94c61c9a6cec63b04961a826cdc5eb1b793666414887d1979363e2c086c714d616b2155c6d7055612a2694c6d519fd2a9e7828aa68b5316342e28cb907f218642d443c1807a0f0267fcc5518fe01f2658ce6300aa079a19fc28d038e0cfc1584c138dae12825a0c30715c92a5e1828c12915b09bc02381ea8a9732f42c1887f1b9a20ac774449386da0dbc12e8e1c887f1d840778dcf1dfe3a846948de7092617646ef843f0a962d046c18a97155e22b47808eb919620aec1868adf015a33fc42e454b8bb22fc454b8be30a962f9c53d454b871e152a6c1c5d90cea37826bec009003a384401481eb0b5a08cc2c681d09aef2ccc65e4d738b2a07142e34d6d85ea2b7a6b4c38f176534a64a382bb130133fe05e8cb191da0aec4784ca78baa329a5f5c01117d51efe73187be97d311cc07084a8887b10f40a78562973717542c18be896c333144c24ad9871a0e4c5254aad8b0617541c78e2909ba168a54fc97511ae0aec49d4a998a5a2cfc362848a8d970edc1c785d50b061b2a3dfce3703cd1b2e2a585ba8b830ad409f82b08a9735b4413443f92fa0aec4a141238dfe) (ReplayFast.packedGroup 6 0x275433a842d085e29dc5f889c7139a0e3c21d854a855701c44f083f312ce279441942a785562774153879a85f301c41f989670ca21cfc4f0807b00f20d4417a89e518ce1cea153c05d05562774328867500e20fcc153895912ce278442f883110c2205442c8a4f10ae2a444c688a1085a108421783fd12761f7c4e686d3139629dc56589c71362176421d86a50d3e18ac419897506360be412a824d0e8e1d2c2aa8de90d8a0e2c23d483385de1cda369c2ab13ba194402e87df139a0ff449d867510ae2a443fb852d1b2e360c36189b10da61bec51f84c111ae1bb44e347df87fa24ec02e82ab13ba194433a885717e2272c3ef8dd1148626c446b80c919991f7e15589dd17e2272c1fe893b00ba194433a8857152225d418d87470d861b4c5898a9e8da7017415589dd0ca219d442b8a550b9e182478b85b685f301c41f9896713c201742ec843b0d4a1a7c2b182510c5613c448d82f90e750ff615589dd054e2564146805d0ca219d42d9807107e6259c42b8a5507fa377c37b86f513a218247008e77136206e41db82b51396125436c85991df223ea153c2ab13ba194442b8a5500ba0a9c4ba8de713aa1b4c49d8ddf0dea27443048e0113620edc32a89ca8da7017415589dd0ca2379c4ea86750e16215c5488d52854f0aac4ee86510e16215c54887a700ba10b4217843106aa0c64681874913aa3cd470685f5127606e42e2827b054e1b4c54f80c509522c4c4e5852d13991946038883313c10aae15589750ca21f7c78a49e580e2278417a828700ba1a5c1fe83f31b6227923efc07113c2017434b83fd07e60a1458a87df12b2259c17a873b13cb0a640d786688fbf01c44f0885715220b143ef88339e3a2792328c2ab12ea215c548865110660af449d8efb0fbf25644ba805d00f601e439f8d03069e1f7c4ea483392b201744ba8857152201c44f0807b00f21c4451b834f1a06275415e87df12751946419820100e2278417a828707e6259c03d807907fa35b40fd865094db1e7c66f43fb8bee0fea435c38907c51e0e339878285570aac43589e5067229b2435c2ab0e7e21ac4e5807113c201ec03c83fd07e60c0456f865506a6259c1438b891b6206b47848df28cab01c44f0830115be10b42178be90caa32ea435c07113c210bc215886b05560c4442b8a910fee27346608b3f0a5a2564362832d091a24ec0648bed11ad308658a866897db01c45f689e085570aac536c07113c229b45f6c30115be3c2a536c93b057e235a155c05d00e2278479189e50fbe275433a85d710ae2a4452a842d085e36b40dc8e770b7227443618cfb14da0aac6e34a6d80e22784215842f139614b4445c9cd10d73bfc47d47df885a10c40e582b10daa1732038c07112ea23ec17f8a6c8f6f18e42ee8e74813b2f8c52b8bbc80e3017404e891b04a20d544358071111627443db89d50ba21f7c62347b790d61edc4ee807106aa10b42188e0d038a3c2c54f409d8f6e277404e879b9bce275204ec86b00e224ec6d8895906261c1413d888b13a2017431c872910d21ebc16482cb10de207c100898d1142160c2e88e950dd6167c3b9801b02f20274001c0030f3606623dbc86b0f6d222e6ef888a90d721ac6cf488b93ba222c4ac8f19127621ac038488b85c21eda435c2e5106736c448d47b79e2a01c602e80710b9e0fec4ea85d70dea27721fdc1cb10d501c6142842d086201c44ea81cb1e6a173415a89dd0b2a027c41982c11d0d01c602e83fd07f60fcc03889a31b62246c31f8251086210bc3db8df913c901c6162807113a20fec1fe83f317da070c44589a097db0a140d7829900f60ff415a809f1e5e0c2405e81fd191620ca038c07100ba18e4394886f15162fb44ee85dd0582235c05b80a91066070c5cc80dd1856272a5f6c05d00e218e4394886f103e21a4548842b1e6a27542e885831a06167c4f2838901de3ce45d48c21138e27345f689b09e7310b42178a77017602bc0608beb10653cde1db848a9e6b072c2fa886a9e6702f44d04f318c7e1ca2797c3f307f60ff44d04f2d9be60b5a795c42f08620c44190875713c93ca6660876d8eda21f2793c87d1e4b2a2c63a4f23885e10c438887589e4302b44d04e87816e235a5abc38f0c7211ec5ab8726988f311c4f24a438996290a623c07b00f210bc21887571d0e1c741a649d9818a124202ec9d9188e18144ec8431085601743584f1f835e36e278bc3b713613c4e059830e9e0f035415a4107820e02c44194daf85ea1cda633c28700f2139c16b4c4793ba311c1fd83fd07e60b047834c53829e1da2623c05d13b210ac218897504e21ada5e9c3011b5e32ea5c1c42d085e10c436d86dd0dc21b7c4f289d51276272c3ab8e8718a61b3415685cc960f0b7465d4a658dba2f4a52cc50f0ae9290e0b58c668cab009c419465189ce0b6a0c6c583076e2c1c5de405d93b2296402e818d07f60ff41f98309134106364ee860504ce069c14c8f2103c901764ec818d14b20fec3288a65148619544e8862b00b901c61fd83fd085e0fcc21887050dfe268c3db89e480bb3c4c4ea85d30dba099c21584310d72311c3038b8300e20b740d381e3003a0154059805c9487276452c83fb0ca229943158a42988f1bf437f8efa9487099c218842b0d7217c40eb807b188e21645318db112b21c1478b81d114862b7a78bc2851486)))) (q (q (q (ReplayFast.packedGroup 6 0x3cbc47e4a9f90d227663fb89d9153d32fe5cd83b7197d36ae33a8a55152239dc6d58b649f0324144838d8311ed24ee06e893a9eff247c48b8d83124d3df606e893b1cd23dee0548f79816e0e0a7bbc0dd1cd2380a3e2c52b0f892cae36b8b2b17753dd638285cf1ee71dac3954f71906e1a0223fc45f071e11fc5f14f6f815202cc05b80f715fa214279dc52d1e753db66c189ee9ed733641db88810ffe3bb27b4cd83002d3d9e3c98a129ecb06740d688969ec702dc44b4f618eba1e740df4a9f95222a7a7afc19d035a21727aec5d30ed53d6e0ce81ad11e93d660ce81ad10a93d5e40a88609eab02cc4824f53815202dc47a4f51815202dc42a4f4f95be3c5254fc7f714aa122c36286c70e922a7c2dd4f4d8bb61db259ecc41167a0ada690c45d0d8a34842544f4b8e8e3b9c33d8c9e9e9302cc4784af18b060e3c57885a29e8f02cc4804f2f9e5e3bb27a2c0bb13e13d0e05988fc9e8302cc4854f3f816623fa79dc12b09f63cea79ec909098a23f279dcc2d06b2157a79cc37b06fa265c296848a9e6b3c5c48f4f2f920a3cae1db88f6809f00dc0274f238e16316278ec38704861f3278cc0a9016e217278bc52d06513c560548f0b816e2142784c2851e0a1c5c0548eff816e161a77dc0c506513be636981e29de714b40e58b3f0e8a0c4433782b10daa1f32776c52d1be13a9e0188035187e22aa74cc8ff19b223ba5e5c4171646194c1d6802b17953a1e05989089c0702a405b8866998304ac4854a7d8a5a330453e8b5a8bcf117c43d8881149e1ffc70145a98bce16a2732c0a7016221e272bc0a7016221526f2c19d1bc9392e0e582850b2a06747174e3d95be379414c401f803e00ac1f14e3993ea1b944f34e1d921a1b9447f4e11815e03042c34cf399e628aa633c3d30102010a5a0c6d50396319c5a04e0d805216b268dcf33002a346a6cdc7190e360052666c1cb199a366c59582b49be7072c15b4b1981b22c624e6c1cb139931a638c8c689bcb009c4334de182ce055c03e4db3944e1b944fe4d97945a1b8c50f4d6b8e36151c3a84d658362067c4334d1b9e4221b2682cf331e4200544274d01900228d25a1c1a904ca2d0c4334cff8d620254359465f8cbe16ba672c07d0caa31fa628cf050caa1712592c1c316492b8e6288ae2809f013c03e4a9395261ca2518c6c11461305e60b86e30dce251260acc150dce1b9449f4ccd83963842633c5eb164d31560248e670da6009c0f14c51871e2c02627c5f50c120f0a623c3b51d4d170e5ca85c3177530ee6b5883a953b2a7437186e513f52fb647486e311c12e9e5738c8910cd2e0e0e582b105222e746f282f88f9b17343e685c696f317c434385ca96ef1a342c985cc96eb2e9c5154b718e221f625b4c64f0b5d2d9e36a81cb0b923bbc595498f8e32263a587c519161d2d165a28a130bc226f25a2c5e30bba26e25a0c1cb1656366a59ec1c700f92cc623986d896570a447324b139e663c8400a8854961f3c847998015112d0ea6222855a874f0ea41d38b0b880a3c8400a838095f30a3459e4af38d0e17bc3584ae9802a20d2573c28f1bc12b964c0864b1a352b8e35e878e8fb31f6457c4aa5946e2a9256bca05177a281a52cc4f114b12a7654e8a20953f06e418882b6953b1ba45014a81814a0b5a52cc62b1621293634385c6948723fc37489049473286c37489fc8a77202c29d49e58a4e2a6a02ec05d1de5278602e8eec8f0301743c049dd80ba2b5a4eac05d18a105d602e81748c43017431049d180ba395a4e6c05d1c95124e02e8492939701745a049c780ba36ca4d8c05d19fd265602e8ae4931b017474c497580ba38f24b3c05d1c71256602e8b66927701745bc491b80ba387247dc05d161d235e02e8ce4914301746b2488b80ba2dd2400c05d16e11f7e02e8d0084b7017412d401580ba00523d4c05d13291e6e02e8c548da70174574465580ba313a1a2c05d0689194602e8b308b8b0174595455580ba30ea2a5c05d15cd10c602e8b68885f0174526442d80ba2bca215c05d150101f602e807c8843017451c43fb828604fc25143f383522d1443342f98bd60be2153c1cb0bee12bc58583bf16ee17242c985950f0a0a9c43343a18052121a1a8c50b0a321e1217dca510b3d0be62c68e29164e32c2155c08f012a07a2153c3a108920f7a083ca29141a12c4500407b851a0ad2038ca1d0c0a286a02ec05d00e2277432886e30dce275479a893a80e32e0c02ec05d054e01c44ee86f118ea178c4ea89b107f624ec15f82bd11ae2fb44ba4079850a371a038c07113c210ac2178079139a01ec4e384bd14b101ee6f389d507e61bd402e85ff0c12274468389b080f30fcc32882ab12ea1cfc03889e1085a01ec03c84310842275479a8e0d0bea171449d8351038a160436682f911ae152c4e3845f1a0a256447d82fb020d0be621089d51e6a24ec1f980c905f1152e2fa8a9c85f30aac4ba86510842275479a893b063610b42188e0d03720fcc2a582f919ea25622a5c52d0f5110861f9865100ba360c6e789b087e7272c5d583f287fb2ef4571869e87e701c44f089cb085a10bc1f98be911f60c3456f880087e72a7c155c2ab12b20ff44e58acb1bbe1bd44d889d10b9e0fcc795865512750ff603889e11bce2754328805d085610bc37a86091362360c44543f38556256402e86511bce) (ReplayFast.packedGroup 6 0x350a6c9cd931bd621dc7974f67835a067400b487785ea206418c870b061a0b740a6875b0ec2379c483890504a221da797cdeb061a3cba75ec5c11002078a744c2c1121137ae6c98deb057610fc65d80271ea63af440c8e8905be0c640a6825106ca1eec5488d0315be379c6c44ebd9976009c74482870532009c38b807b15be06bc6e785871d7a02b458b88f69ea73d4c75c4f6581423d92744cadf0ec23a227b2ccbb00f6009c0c185869ec702b405e80169ea72b7c65d8f3b004e34f279dc285162937ae6f58f2f92120b046c94deb9b260aec16080ad12920a1471e4dab88161112206c409081a16926c9c0b51dbd2f2e0ce81ad10d90ea63b48c9f0fd20ea2115c22b0b711de63bc87e8971b14742868c1c952b1d1c54a874896d3118c3b94b239a3e2f2c5914b1f872a120254ac5311c2502d605a8bbe94fb02a405b884894ef1f5c1ea45e78cea29545488b8c8a9f163c5b440b5816a3d1a0eecf8111fd02d60ee847716e602d40ee43d38be22c7a1d7ca7d159629dc54a8e270282153c1fb850b075e37aa0eecf4307a63cec16e8dab03ba26140958bab12f107766d58b3b1b563cec16e83d303ba3cbc5d58f530dfe13ec095883b115627244da836110d221bc43985310f5e2a443f88815087a1bdc18d87470dde0b742f382f3103209ec5ac82290c26364a7a9cbab140202cc6604f2f83ba252c0958bab127d3c264948eaf8612242274cc5a510dd37b611f82d48b4b207c3f885a508f536ae0ee8f49189f3a1c15e89f6956f02cc47543d387a63c2253ecc4f0df10f4e53e83d3198929f61e98e2e907f094431d8cf08b5318ec65043d39e7620fc18d8dab0b52304471283d3061a23fc483890505ea1d6c1288d8310322adc47b8a7d028e014c6f643d39b563cec2d48c111c4a2b2c37c8e270b9e0c3447b8907120a240c1e9875a8b5312e42668eaf061a0bd43ad88f711fe3a64440887f0ffe20c479785a90bda240c483899f8bbe18ec21d899e9e7b23dc56588fe9e772b7c0548f1d816e3c660598850963f163458f4be18ba62f8212bc563044e095a784cce71d5b2b7c7a94dab9b5639de6628e2f95be3c626d5c83f057a3a1a6bac0a910a12d3621484270e952c5e31d8251169a2d7241fc1dd1d71110616a8b1705b510e6220867f07e220fc21c87689adf24ac1708910997f19d47b14c1b8bbe0e3c60d83d098a7384c3848746962f04ec0874b0f85aa0a6405480b7030621923d2c1a110a11e56325893486c31bfc1b083571d590d8637f8c2d156621ec1b08d7484af021403487950f4a095a56dc0a9016e2192502cadb00560f924fbc0b311d9258e2858b0e8bcf23b479e890b11fe23dc18d85e69277052462945a98bda16a22f3c52d09f6179c75842fb8fe61b0c17d485386360c64497448d871e2bea0eecbbf1ede1bdc0ee43d38cea10ec31d83fc83bb3d241428f6f091a00dc024804d017607747be81cb0b8a2e642e089e101aa01f47258f1c83bb02a47b7848d00a60f0c49d803f03ba214c5058a0713d226dc4fb8a050ba60edc1c786f107a6257e3ea885e90a7014c0268049006e0a144af8853143a3dac43381c313c1214e296885313da27644d94853850a17141888b1710a6070c57e89e1018a29f44b14b178a5a276452f495f8092215407a8afc83bb014c0248037050a06bc14c80f505a22e641c381dd133512361428f6f015202ec4af81cb00f61704680848d0bee10ac58b819d035a0e0a246c2850396170468080a91c523df405d848d141627a44db89f7140a28246148859149e2ec2246c285039617046808f7d078210ac2e78b99018a3a1c79f848d14ff215c37843a581520f9456d8abb164a0e9401d838092bf32fc7b780a9050a01ec71783c518c635bc53f8a051412282c5038f650bae19d4378885710be295454888311cee340c0dc895f03c6278412382650d4218ec4904a7f9e7e3d54296828514fe3c244f889ef18ea36ac42b4f098a5a0a146bd8a23145e1bc442b88610fee2a4440a832919b23cec0628965144a2bf47844a7f850a28544f58a13145e117c33a8c7514fe215c0dc8f6394aa2a442dc86c319f535be63182850c0e35bc56d81ad03d538be06e893b15fa3de270cc1af0bf602dc4cd4cbf87863dbc054893b197e282c50389e9136e27dc2ed83b70de2215c3fb8c3f018a2bf47b14cbf9ede0f0c49d807b01520a1465f8e191ece3cfc7aa8e2f136635ec4de4e2f8a5a360c4ec8a229c330a140d78299016e3e34168c1c3173a164471782d1032132fe0548285197e35bc0f58b2f035a06bc7ac8de510a6213c7c388349adf200413980d90a96391265fc5cf0bf632fc50e8a1113f627b44dd838f1ade1bc265fc5fb0b9e3e1479f852d016623dc05b80a91c32031406c8cbf10023e3a70ccb9915fa06e470c88f49f1f06e40f18193178e3d6a7c2ca1513f23e144dc4f8d90aa20d47b488529f1718147c64f5796b63e2a632c0ab18c927662ed83b713b13bce7ab86f0891b14b43fb8a91091a1b147794e29839617ac7148b169f1b20040f44f858bb63e127c5c491076e26ca7c4c0b910cd3e1e2e98f85876e14b44ecc9d90de1318e0298601164a0f9c1f283a515ee318c06a81010126152a03dc039007601cc03a8c4100f60d3a4ecc9d910ad3dae4df89f11ed6004a7c1cd83106924967bf89249e5f)) (q (ReplayFast.packedGroup 6 0x23145e582990612344446382d11612237a04ccf11050a006404c88d30c0e114c06788df035e0a6446282f3061234440e18591006207940c8864917ad033e37f85d30de2215c42c8a9114c61d1c3948eab0cde18ac70488c68133236c37f88d5119e221414d89d90bb60edc29985350de2215c42c88610fee2a4453187d7187e1d1c773872b0e5219ec27f862b105e31bc3c38081019e0e241c7809911be2f2c62e42c38dfe027447281a50bae1db4654409d8dde0a6c0d280190e7e0a143b08dcf0586238c46987ad0c7a238431788e7162a2fc46ef88c711b6237c31d809c8c5f23544678f110c5d18f62fa8e251dd210aa317c6ff0bb232a44d3887b0c7a18bc531882f0c2713dc395459d8cea17642ce43f18cea3b4a113c4030e3e31c20d2c31b0622089c0d288531192252c14382f50e2e2c3a0d2c227034a080418c8311050a0fc43098297015237040548c41050a009c059819d10f210041ff87171d760b54087807703f5184e46588e705ea1c5c75d802705aa02840c1886c87e30a14113831907e20a6418883190c2602dc0548b9d12a5184e17a85bf816e02a45ce88788b3b0edc61f8dc50b790fc6465808511cd089e11383f1063627da1f8c22707e2167405480b315be162a2ceccbb07e30a5c1f8458b835a21421f8c2270e4a069410083551e26089c0d282f30622310414280b7015221440e18aeb01b203d40f181e710020fc22aacba900310fc62e78357062221444838ecd0c7e269c482431f93fa269c4fd4227863211dc4658227063d0f3e5ae88de863f0c64465831b11920c445c38287151a0ac404f8027063e030a0d2c1a50632355c178c2f105e623aa0d2c31b034a0f3c4298db1121d0f3e142829901520cfe0d3819d035a211a0d2c3191e1e232a00cc01906aa1cfc05a81a505ba237439f83550582282c6e78761136e28246a68251067e28344a082f5061a20646688de70e163afa19fca090c7e2cdc6f38ddf10de207c56b41a58032350a018c1a5169d006639f8355003200c41f883cf016a064c07882c105760cfc4a444a39b52242a1f8c0310032064c1aa83cf087e32ec43b8761144a373c37a8ddf1bce27042e78a17143e10ec4858675061233f41fe43cf806200640c983550e7e02d44738cad05320a24759438b86320d860c9831c867f0a1414c830d1d110c76078808511960b0400940f191ce0b045144085850e3c32022cd5b11f100c6018801907160b0427d83610576252414285311baa27fc4ed88b9134a053437f835d1076201c43787bd0f1a203c43d87f10ac61204219840b003601143a383650d36091c0428a23067e3d2c2f88070808b0c4418c831d05620acc63f81c7018a1554078807f079e01121c5c03100320d5439f80b511ca0af4464828509f6064c39f83551e220a6441d886f0fe22a2c24086f10b3a237c1688eb2806313ec37f8355006213ec00c83550e7e02d444288cf1e2204ac46d8acb11a60d84251881909f620ec4348a910dfe0c643a3852b10e6205421e886f0fe21ebc5ff84810d920e2c5ac8a951e9608a430983f08947064c1438299044f0bcc46240d385e636a200cc73f06aa02d46c9801901a6089a1b1c30914de0a621adc309053202b401381a10e45089e47383551e020a146e78761138228946ef8a1712162c5c49581a717ed034e39f8355003202d437f84fb01a63c44095872b11b621cc565881511a61d844718bc90876377c1b18e0b11bd06d617881b50531034e27d86ff0e7e0d5400c8031857605346ea843f06c20a14213853106b60d74395886910ea21bc4398a910f821dc43f888150e8e0d946478563044e021434d8445079e03c401880d286bb0b741728ec11b3d0d6e1aa843f050a37540a684fb0dfe1bbc188835b06320d5c3a182b300261cac0628db110ea21bc43888730ee21fc441888150ac60d74251863f17861a82251c445079e03c2222cdcf0ec226f21aec35d179210363b0892686bb247c5658916867f1bfc35c86bb0cde18ac2228746863f0bcc65d81811a21095e23980e1094500666c980b504ae0c4418d8319063e0c741ae8357081a0b044ed89a5117228a44a480130dfe13ec6ea8a9b050a20ec4ff874310d221bc4398c7f05622e7419f8a550fe220542aa81b903962e9c647856300fe287400c8cdf0ebe1f2c2c585bf0b720f2c1dc440d91aa221447388e51192232c27d812b050a20ec46d886f10e631fc3f88a8b102a0ac419f85550de2158c0e5807f11c21da42eb85db0fd236aa12bc2571cde053416089db134a22e451486ff09f60b94559877b107614c4511886910ea21cc54887c1102a1d1c1b285630cde091c124824f0866103474c86b89cdf095c05a88e711ca1bfc27d82e5057a20ec464886910de0a145488a8b0e8e1bc433785cf118a3b7414b8d1105a2355446f85d311c1095e737814d0582276c4d288b914521bfc27d8ab30a5614c43e2825700251f163e289289cdf02d447288c7057a23240d382851cdd095e170883b10d221d44398a910f8220543a3825706c93a662fd8a149a572e746764c2f815a34aa3e2cecf121111165998726881b1da43f484fb0dfe1f142b1840d15521114319838f1d321c9a206c643081a30ba767c2f717212506188831b063225046f5c819050a1c5c17a8ebb1eca0b526c9cd9312020c347674d4395be) (ReplayFast.packedGroup 6 0x2fac6ef8de70ec21bd42e7828519aa06e40eb80851032362418c870b197a2a3c43f83b7106209e204ec355013210fc142873f00f600643b08dcf0c7a034c4dd89bd138202744dc8ac719760b4418f88f6813b174404e40d381321d841aa843f050a1cfc03d80d3035e32ec16880ed120e0c7e1798107815a02f439140ed813203ac00c8dcf01a606bc2ff8355087e1efc0dc8cbb05ba389c39f87610c7a0b042a9831f117a26a450f81070bb219d422f83b706c60c442f387bb0fda363c2db859d151e397c076870706ca103c12a824d18dd0d8e1428a8d056203140dc859c863f0d5404c843f035e006439f828519760b4407587610c7a362437f81af19760b7439f8355050a0b442ff8dcf00f6176433a89a70c5616ac2d885810d9a00a42c38cb1013e06e454685b9062220a477240d38e7e006404c8355087e1d8431e80d31436289450983cf0a99034e04c873f00320d5421f87610c7a0a1403d831f09621be42e78741143e285c33a890b01a60d8c40c892b0e160c6441f47418e7e1bfc1ae8d791422269c31f89231b620d6c481431f81d61d841aa843f050a2fac18f8a01143e341c50b431f86ba22a437f8639071e177c39488af063d15b674388e4834b328c28985070f0a396c6ed4099813206942b68741189d1dee344807c8e83006404c81a50ada132c712456d91920af4299cde711c9069604c81a50a66313a2aac937057a26fa299c55503490f3e755864510de207c5de427993fa19d44fc83dd04f22c5448f41a58132069400c88c911c20af447286f71b9e234c3b088e30bb212c446d83b70bce206c29986ff0e16239c4658db1010a377c4638193079d14ce6548a8f11020a8c3ff8c3e8a0337cc369810087bb09446dd4279940227e41af89fc82f729542c18ca704f21dca04cc09900321cfc23b8355050a05ec3a08f55039601ec15882b50b8203541d287cd04860d3c03e804d1a020f72217cbd910c50f763498da1080615b21d2c6cd0b2a3bfa0bdc099034a006439f847706aa16cc217817b0a023a1c1ee8741035e02dc1e280a90ef614cc1d289550e161e1a1d2c4c900a618041d247878ee21e1a3bdc9c110f2070c55d47719e4e32a2299c1af01090f7600c8e870b661cfc1aa8741078a1dc438583dd016602dc3bd84c900a602a42998a2f0de22164570878d0f5a021447747ad83260cfc7b3863b16c51e364278d6d12c11dee4aa82f501522b7c41a43dd8b661cfc3a083c5142e27042e984c900a61bc4299885710b2289452a8a91149e19d464c874b0372149c1ee45bf833a21e21eec4c900a602a445f8477016e2fec1d2887909e206741ee8ef90b7d1d0606e874115fa3dea3b8c5b300320f1405988f70992014c2998a2f0de2215c5488ca9120d14060bd85b30132069400c873f06aa0f1c1e1877b0a021d0625980dd177601ec57e869b816e02a41c245018bb61bc442b8a551e7e27641db85010d861d042db45018bb61bc442b8a9110b2293c00c85530e8e19ec22f850082f710bc04c81a50d3605ec3b847878b362afc42647718b66006452f84c900a602a40678533078a037457e8b291e1514ce3038ac882f7069404c842f0d3611dc1e3817b016e02cc054890710a2164470c417b8b660f1c1e186ff01320a6c0d280190ef6176c378885710b221843fb8a9115c21f5c5a68c2d1dce149c3b88ea70166240c47988ff071e2ef41db85330a6a190c040817a8ef710bc74380988ee312cc63c474d8e5221bc40f8a8b177a1bc450a469b8dfe32a443e8a8b18e63a1a1afc5d10c721bfc4d3835f194110be2aa809886c3117c79b40cf8166241a04eceeb0c720d7c4d340998e7e0d5404e88e5050a02644738b15118e033c47081cb056210bc471836111be06bc2f58a89048609da217c2850396170415a807b0be21a6c6694361850a072c15a80c50d2e0d8446985f708560ed41df88db1852312c61f43618c760c762ee838f0de23b6442c40cf8132239c04e828500320d8447180cf11be06bc329842f1b71033e00c809911ce0274472828506c2238c58a88c7034a1cfc1aa85d30b061d34469860708a61dc4257807b0d3606e40e181c7019e0f9c6d283b5071216ec413882915c221f457d859f032618ac18e8f230d611dc600c809d11ca0a1404c836111c606944738b15118e1d3446984530c0e174c2d9873f06aa0f14378885710b229545708771186a01ec15885c1100201f412186b88ee3181c2c181b90b7219bc35886b90c560764435859e8e9b174c1c786f110ae21643d78a4f15c22bec5de8193041e081c18e874d16b10d8647288e7162a231c0d285d70586237c0d78cae8587094431d8ca119921c2c1b04099813a239414281a50e7e0d5437f809911c2072c03d82b50b82031416188e30be2200434d81e511b606bc0d388df118e18be1728b0910d21fdc5488c3f188e1d1a161c28503960ad406286ff0e7e1a5c16188d30bee10ac1da83bf11b630fc3fb87fb10ae21f4614874711be19bc54442c38dfe178c378885710b22a445278ae10e8e19bc54488df0c7235a204cc09d11ca0694161809911c5033e257804b00a218bc43640998e7e0d54788809900f6033c46986070d36070c759469b850a17045e2880117960792317c07d0a86095a067c5b3050a1cfc1e385db07861bc442b88591522298c616852717d2))) (q (q (ReplayFast.packedGroup 6 0x11144f94a1f8b1216da504c0bf11d50f5617988fc86bb0d5421f403583723a32017c035005e0f52038c35d00e2111605f890a86bb0d74781807086bb11141708013050e0d723a0c0bf015e03043a0462f815e294a222c44506aa10fc03d444580e22abc52d8071088a379c0ed444597ce2acc3b085d50dc628244fe862f076e14b454f8eaa83b702fc4824099817e2402038c07100f6026437181db1bce27b20edc6e303b6379c50f41db84f2076c1aa843f04f21b8c360828506ba2b5c27d8c3b071e111256bcde7140d02663b08098958f0a6414489ac80e31d8403846f98c8a301a038c0990dc62b1c25886f91c4a27b413c8070813301ec1aa801913d629ec00c89f313de0a146f3835d013227b2564c5ed17e22a72563c73f1c7209e46d9458f8b1e38da55fc0ab1f112a5632b8c5680f72a5405d807b1e862a52559c6e301312a5603d8b52951f176c2e989b894df17ec05b80311ae916fe0d685be94db00d401985ba80f71cfc00c86e30dce01ea313c6430b3d09e613c8533858214ca2ccc2b305322b7c62080e1004e161a0c7c627031e166252fc71705ea0a1c16a8ebb14be0a6456f8c41004e02842004a5f9e7608e415b4a1185762522443ca4f15c235a213cc88704f127ee56f8b9084f309e400c86e71d71221e443827913770a14484830d015a38f2443c28504f21a5c39f80190dc626ec4fd830d110e17d40e58e2519c610aa4fdcde7120926ee37a85f515391a6e39f835506220c646f546619e6600542c345c39c1a266a13cc3550a6609e400c86e70db610fc4a442798d2e006436d86e30d7e1af439f8355050a170c5148cf3143a072c5e282b10b82379413c80131c960d3c1708867048608d45448e591dde285433089bf0b9e2b8a13cc1cb115e398c2f585f7142a09e44df45c39bce0a1400c86e30d7a1cfc6cb8a9d159626ec0768ddf142114ce00c86db0dce1b8c39f807b8a6601ec6798a1d1eee252203dc07b0b8514ce00c86db0e7e14cc5f645c3982e2edc60a407b86aa0a1403d80b31c3a241406e84b91cd21be434d85c28ecf117c3b342c383ae0b0a168c19f05a127de2ea8af0915f0a34457418d8dd20632429c5f710a50ea669d83a88ecf1b043b349e1969a314a161c1cb058510e6214843885a30a3c16849a78ba233224c8cf051d79258e3608d2087fb17641fe49618dc632fa255c75b1ea50ebe25583ae92a71ba47ab49418dd23d32467c00518a9170e25c85c2917f17ac66648af9e0a27820c6c5d5031921de0d88d7c90d71b947764853896e30021b0c6e906c121363748b9a907f1c4439c483385fe3ada0d1c591034520662878962900f0c0456f47e98e2e20ca3e2c2851a711efe02681e28f7b02cc146871705ea3aec16a80a91882021405b818307fe264408740398072038c03e47bb9952160c71147a5818a30fa3c6c0b31b6223aa3c3cf4111cd1d3627f86430e4d1d063d288ea86ff0dfc47b42559ec6241a126c1af197505de22f8bb102ee1fb20bdc62b0d6105de1db87f7184605ea04cc5d10cea18e437f8b3716060fc46ca886904aa09342118a55152232643a3803302ee0c6c04c463d8f3e06fa317c9071a9e179e56f8f628b3b3c847998ae88a6f1c4c38a89a08717272422f84250852109c65b437f815a361218fcc2f12150a9e1bc837f0b3d06d64fb88c8834b202c29b40d389ee11845f940cf819e238a04ec2870369026653681be8033006404c82c1013a034c0d282a68587071c0e986b90d76192c34a42a7813a026416082bb1292034c075873f08ee0d5451182c3143a072c15342c385820aec4a48f3b12521c9414280eb063e094450a863b0ba233241c582c2834b33bc0d2431f835e33bc14c42a7850a0ac415a85c1013e379471e8085061a0d3c0618235003a078a069c09905760b0404e89490e7e034c0d7828505320d541688cec81a7027404c82c101a6288c07580f10dfe0aec4a482851176285415385f103960ac415a85c10622031440081e51bca069c5e289290c5e27fa153c2a7063d15363038801079e071c0f243cf8c0e2004735807c86c7070c676435f838607921abcb9d174d0c7e04c809d0582034c51189bf0c0e0aec4a48285117624245c881c3033a170440081e4854f0264160809d143a03ac07880990582027415d8949050a28541e78929034e3abc14c40d3813203ac04e80f105760b044a482850032034c4df831f0c020a9c15d82c112920a140d7829906ba1bfc1ab872910d22a44681801305e624221abc62b006233b218fc09d01320b0406989bf0d2e03ac07882bb12920a1400c8a150cc20c7c153ca1d03960a9c66a431f8ba20d7c1ab89a681a7026415d82c1013a252414280eb078e034c50e81cb056a0c7c04f82f8863f026415d82c1013a25240698a1d01d603c437f873f142a09e648485df06aa2e446bc8e4b05ca1f12076c5df06ba35e2069c09901d6027407882bb0582252414285d901a606bc1ae8299134e18fc78440d38bb21a5c04c80eb013a03c437f82c1142a19841af83570e9902761aa8099087e006437b8bf1098e1d846f38ddf013a0a140758a1b137a27f45098cd70d9502761aa8099087e006404e8ddf1bce3cec37a85cf0dee131c06989bb122e26e433a82510c760f74664884103262a440428d031031034e1aa8099087e03ac00c809d17e2) (ReplayFast.packedGroup 6 0x2dba351c97d130a244c4a7864514891a6e2f88c1e868f0d1c4c2891305c6253a348ce4f0c6e248a2d4c6f1148216a2330c5d3109d16a6395872f0e0a38c22ccc13301cd151e0d785fb03d50d665b68c74830b06040c282b082a30d640a844eb8dbe0edc2ed85ba895710a441e8680889f0dec1be848e86171c4418585a90ded1086382801288170a4464443af8a8e13ba1abc00b14b50b7e0e58b788577067c0f2424d85e602b456380bf1eb5011e05f89ee80172c3c02382dd00162b7c594890c8017011c58780eb05760b04390800b00260b8416f84ab06ad002e1a18db10015041e05e8d3c814b0a3416b8599014a297a076c2e111dd011e587804708162c3c023872106aa28b40768107143103b60238b0f058228ac07587611b9e270c5138721050a03b4382896b121a2d641d741079186093448682f3050a0b44083440b921a0c346ff43d989d615421e6c5df1af1093e22b8ba081a720745de405789520f641e140478e420b04075804706ae03bc4dd404781d603bc02b82c1008e2c3c07589091172276c4d28a0b13f6053427d82f30612004c5a7870515361cac43a886f10e61f043f8881506ca323c2b1824f04921c14395886f0fe221a43d780d317e6102c36482cb02521c3202bc0eb01de1c841608b0f01d624244fd828505e60c2477e8013169e1c1402b8a230c7e094434d88bb0842150467283cd0cde35ac3a887190f0a1454227857a879b1ca4438883110de1fc454986a3086615ec2be84f1095e12041e689be80af24241428efd0d3622ec2a0805719c9157627c8b1e8a93345c64e864b142513a609a834c88eb01441f144518a921d52157c343056109561428a3a80af22ec2108a5d00ae14243c287190ea21a1412a85151a31011e5878047055e28b44868721061a0ebe14280ad1dae0a62189c6cb13790abe58780eb008e0d5c51b872105820c441428313121224fc157435b813e37921abc0ef01e10c5e79d88ea86270c343a98ce91d421cdc286861904a908f6312823d0d2109562028254831700440c586d909d211d2157ca8d0aba1d5212acf210cc108e64858515141905de213890082e71fbc3504097939222aa023c311161e08e41d786d10dfa011c4b58315062e0c4c4a68097058228aa04bcb0f12d60b844058a8d018a2c3c4b582e111861c9404b8a2717e2280c22f890d06b624b431f872910d21fdc5ea8dd114422a746e589c2812f2ff456485ed0bf2270c5108bf111822862023c2c1008d015e210851514b9011e1d783110e4208e400982e10dfa03ac0bb804701de27fc7038a0a808f1b441598efd173a1c6438d86fd01d600e4023869701de282c311814d09f62792023c2af06aa03ac023876104a9011e63f878514460d5c400845100ae011c04b80bd02e505de1888721075e1b44159817712861a5c77e80eb0c461514669494386221c845ce8bf119d905de3688bd50dfa34ac3b08dd117e2286c4fe8a391bbe26f40bb8a12875f0b041d74901884a37c44e443af84720c440098313075e2402460c1771405202e507814d09f61cac54d886f10e61fc440a880b1c0e280a405ca0f09f6278c46084891596270c21e880a92032c3c486894312990ebe11c801306260c444a4835d1292004c1d7893f12861c1417089011c0e23fa4a1c0ad050a2e744cb493f951a1d5424c86f6875f03ac5a387550a4e15141d7870505c224fc3b08ddf0dea379c4a389430c1225143c7893710d21fdc1b0494992122524075869b017a0d5a558c4ed15612ca605e8d70932f02f46c382af0b0d22ae4cb88ab155108e61888b0f01d62ca410082bb0582002c39040a18c4a08e2005c287055e002c5ac82d705aa0ac40508189047210040138cba96b30bcc48680ef12111c8616082bb06ba2522005c71d0e3e1c84461894d121a002c0568b9d017a0fd2405c769101638b25a7c92d01de24a2594c2f11d852c7669e80bd11d5184e3818612962f342c37f89de85030a040f78b58924b1c7c49243479ade0b941a34b0f85820062585c30d1d592bee05988d895e317843784ae981522b7c05988ef0b160212559c0530c0e02cc58e88ea94a7181c35c4a1d801a00144364a118a6627aa503c533136f3d0c46c45338a6600624aec8cb12ba24861428ba480f71c5c17a873a80330064529807a8f77030405787938386219a03dc01913e201ec508801914391a6e5f58cec87432b7c76a439d8742121c1ce8b0a875f334c54640199b9e0062038c5d10f75006600c807100f60aec1d78949143a27c2203c28515650ebe15d8ab3050a2522038c01919de01c200cc01900e21cfc5f383af1bbe1d8420345a9890a1ce2203c0191dee01c400c8be70d3601ec1aa8ae90026101c4da89b719b2053444187c1087e3cec48b82df04a20d92203cbe706ba0f0439f8f3b080e17d421544078e161e4c49085df05be18ec12885a9080e281a574cd6d017e0214057858a803301c43b0801915c723f41868ad7817a02b456f88f4803309e400c86e31bce286a492c61f05b51a6e03d869b00e1248649289208d371a6c1ae4a9f818202bc433407180e22a7c52d4ab3815e38f254fc07100f628440388a1d84f2288c39f80190dc633cc1428a1d0272072c2f88a9f01c2097c6f281e4953f04e40e585f101c200e46f28e6294b727c4529c0bf121101c66ef8070888b)) (q (ReplayFast.packedGroup 6 0x22860028994912f00144c6488f800a25d2445c00512cd21d600289589003001448d47df800a23ea3d4c00511ad1e6e00288a08e97001444546d3800a2002362c0050fbd042e002810a84b7001412d4381800a0e021c3c005070d0ffe00283fe8cab001457b4401800a10021c2c00507090fd600283f48ca300143d445f5800a1e6a2e2c0050da5161e0028654868b00141a24475800a1942218c0050b8910b60028430880b00145bf43fb800a10b203ec00500f90bee00286d706ea0dbc1fd89d4824f3adc47640b58a62049c2af4075800a1f142c3403d800a0d54582886d15261cfc05a83f507fe100401e8a0680d701ac428407385ea1d2a035c86d001602fc47a403d8aa612fc40c84048077181c22b8474805b17c40e585c8801f0c041ba400d89f6177c1c7863905f61b143638874800b22ec007800d000a2b24436803b10ba00b444b88b7163e182441a843b0bfe213c2fa888f053601d4039806b007a287439f86751b06215460c8ac307fa18ac31c863b10f2211c3f48353152d28760078005001a212445d8ac901dd17d645d85f5163d00b645d800f001a001459484cb10da01ac03a8073097a2b0c26384b110aa00b445b48bb943a22ea45bcb0f116d2a4e36d80188b6716cc5494a398b6628e234dc5b31969063e2d9818e83b71a6c0ed49e593ca076a11ec5b3047927ee4fd81da934b26940ed442b8856076a386c70d03b5293652681da80af16cc02b42df85be076a280c50103b52e866b981da97372f6c0ed43a5874a076a09cc13903b52e4e5ea81da972338940ed4b8d9bae076a591cb2303b507762d981dc87a70f4c0ed4b839c52076a5bcce6903b527364e681da95132a240ed4b419682076a5bbcb8303b52dd668081da948716cc5214b6f8b662dd254ec5b315392db66f981da96cf31a40ed4af395e6076a5accb7703b517b62f681da90a7214c0ed48bf917e076a3e6c7cd03b50be617c81da93bb27740ed4a839506076a5a7ce5903b51a3e34781da892f125c0ed495992b2076a5a3cc9103b50b6616c81da955b32e40ed4aa19956076a539cd1503b528d671f81da945f379c0ed48919122076a47dc8fb03b5222e44581da933329cc0ed48b398da076a451cd5503b5227e4cc81da8a4b14940ed489b98c2076a44ccb9303b5073e0e781da839307240ed41c5838a076a0e6c1cd03b50efe1df81da8d131a240ed468d8d1a076a341c68303b516562ca81da8397072c0ed45f18be2076a2f5c5eb03b517d62fa81da8bef17dc0ed45f38be6076a2f4c5e903b517be2f781da912b16cc44d41d18b6607422e6c5cd03b5172e2e581da8b8f171c0ed45c98b92076a446c5b3145d1a1e34381da830f16cc0c345938b26076a2c6c58d03b50f162d983c48d2b16cc34a460b8b66182a1e1c5b307851eae51a81da8bcb17940ed435d9542076a17dc38f09f62d5c17d847a8077287445d888f05360d7201bc0eb01dd00b60058895111e032444f8a1d117600ec01b8899114600b46f38ddf15aa076c459888d155a0e3c31d8197032a1eac5de4b0580162c12594ca1d0dee22ea58fca1d0dea22ea587ca1d0ec222ea552c30d15492876002800d001e2144059800f143a0afc447414b8296158a582c9ad10a12b26007800d000a3c62447c88f000a1f147824ab18016281a555c5e30de107fe00a81fe904320843c742d785de265c1b7826f08590a5638e87530eaa0b5c61b82d505a60a5455842d780220a4c55882d695371c144924a9384861a5252bc05301ba295c5778de094eb1c4419c875494bf0c1470a4a5d86220aca52dc4fb1609197e0d5865e81f7378407d8aee8e13384c38486a094af12dc626426986ea0dbc134842c93db1c5c177873885db0bb451d8161123610b44f64a3b86de0dd413a842c9473115c03786070d723a0c1274a2184e2324c5c58de11cf6314250fc0491dc50aee0e182ba89eb1c0c27a872693171c2c555492585c63cc22e1c2871315139e14c86d50b850cc614380850662139c4928f2c94370a1c5e649ed84c20db23dec211046207ea052c7bd0e2e0292470c37506de0cdc4ea41db9b123d540ed88e10022002406182ff15bd25fe17286451a192386470897e920b207c50647bf851e070c3df8c5091c3241405f80b313da002c4704a0f859629d43944a0d8c72177c2cf4a0b94821cba41ec83d10b1280e6fe85a093f7014c2fb81e693cb16345d149a78bc2177c3c1c8b9130512b606e84ad15fa3192276c70b03e61e0a09ec4ed027922b60d888ac934b17c45b38bd481af11cc06b84a4932f0dd41b68167085925ae05d896a8c4f119c2328da315b2189a4b5c76113dd25364268a571bf503a604f80e8929303cc04f8da6928b0af446449438b2e187c0c84405880a00547998f2107020e14243493f8e16354a046c08d07c5230e34085b8918323c43258b8c91731d844c046ed8a5a117c3768df50ff122ae17988f090eb2c0439347e58e0218cc39347c78f8e1f9241eca4f14c6325211ec71d05aa08f43a9477b83fa0642215c28502722f5409f81cb0bee10ac2e58c350ef50c965a88a0682530c9416581290e9113f639784fd0fb919c63388a1e903b3d244664323803227d400588e884530c8c16482290e8d202e51b87388fdf0fdc20186688e971c5c39c472b8c76269a384c7450e960894384470d8be2) (ReplayFast.packedGroup 6 0x28fc45883d313c61c444ce8736947f109421185e1071e0f444afc95f0de126763158b2312af2fb44eb43d3947e0f4c18089730fbe2fda1e9c6f3135e0f4c51f8957133a0a624abc6db08520a14143893912ae2bc4641893e947f267421384290846276c00c897306020a6465d8b870dea17b4368893912ae173c4eb87370dce1c2c3158a78933b267451f4aad9c7605ac0ad816d11aa10b415f836d0bea24e24cec6f3135e0f4c2f086db03262bc442b885915222b845fd8d0b0d861c2c2d089570c5636ba1e9c3ef00c6019c1f583ed00ca22c437989af035e0f4c4f289d70c56267451fca2f13b52676213842908461b6c2f18a790e1602144ab49998db61db63b687448bcb1794180858d179a17ac4038079051621dc2008aac9023150463c47df81762042379c7df12e61bcc4e2800b102723541f783ed07d6019c032806301662e02379c0bb11aa1f7c4b982c10de5204616088d48de71f7c4b989db0be628fc37988d509822eea3efc7df13b617cc37a47df87de0fb41f5806700ca018c3ef8c07169a275c2f288b08fbf0c0460a89990e72109c21184f10ab6204c418881115161cdc315899d0de2275c36d87df13c52d362138c1508460c044cc873909e2156c4068a910bba275c3ef827113c60db41888b4c9333109c21484230dfa1c4c38a8a370d9e1b6c4cc8bfb156a273c43e84f115161cf437886570bba275a60ac3010852108c1ce89c5182a305c37e8715146e0e2c36786db077e12bc224851317f61cf443f862b0832195c41883df13ae173c34f4c178e723a8428386ce982b0c0438987370c56192c32789d7139e301c4ce8843108a2b8454586f1188a1b840c98cbb12710e761ce8c0f8a1e1ce2603c30107de0fb41f5806700ca018c2ee88b1179a06bc403858d05163006594880897fb13240b5857e8e13267438449d98dc62762507c705141d08a6385822882a304940a841298e1604a2351c3470d452ede0198f6096df1ba479b498b8c0e2eda099c1350265035e25b80d68883059c220493f8dce24fa2bec6e713150e7625d839c8aa71b8c5b744cf8aa6133a26ac55309a905c62a981708a3f154c28f44d18aa6134222dc55308b514862a98520813315f404c45778aee02622bdc57b013115e62bc80988aeb15d404c457f8afe02620b4c169013105b60b6809882ab055404c415982b202620adc15b013114f629e80988a13142404c45078a0e0262282c505013115c62b8809882d705ac04c44b389660262257c4af0131132626480988adf15bc04c45738ae6026222cc4590131115622a809888a7114c04c45698ad202622b3c5670131150e2a180988a8b151404c453f8a7e02622a0c5410131113622680988a2b145404c45138a260262224c44901311446288809882bf057c04c416382c6026228bc517013115962b28098897f12fc04c450f8a1e0262265c4cb013112c62588098897b12f404c416582ca026225dc4bb01312fee21384290dfa1c443a289e2933319744cc4bf795622712367c0151e423ccc404439d8d9e1c4c38a839c8b930efc2e44bf1977623525f6c5e3163626725f3c4fb1a75131e26380988a5f117c2974bdb97b2273a412c6390b0620925ecc429084a108c2c185d5071e37ba5eac5830baa2ea25e4c7f714aa122c5e1c6c717512eee00589c4976f09c46124ba9884a10a42db44fd9c9e13f23a1c7430abd061e0c38d32865f0bac13481531002096c197836c959309ac58f425984ca096403e40f992ea071c07c8aee8c7b2b243d545d98b0617643388ca70b6e1f74116863c974f098c17e836c88a31c6c22841338266326a5d1c375100208fc0f281e30c12015211ec28d068608f25bfc0d515f12dd60268c5096e3181c73647c785223c1a221c19d038a17c4720439988120e643e3844294831af43618e470de12496382892514822aaa594c601172d2c7e46b836d02ce11d24cbc2e9132d2a0e2fb8a82961f39e45784b0585be259c02983c093d30a34157497b839609c461a85f51349170e2c88386893f1a1c3a940998132127a0c1cb870666170c38e818284231bbc37e870500260ba45c383330b86060e1b687530306084461b4099813227a40058ed112f523760a1836e90332c140abc157085917962f2817481af0efc06b449f9e8e2372217c251085e1bc2228c47508a201f21cec81907390d3624f8100846b165414786d8827f1a1c2f887530ea21acc67f8143068a08d42c3834c81cb039409f813306e12c16362836d066a25d257bc2ef132d2b264d2804d0be92b0e2fa83729527083c10486a094af072c4fd48a3839a228c51dcc5b056128861db86e9187e13745de40418082303a119c7f714aa3572048c36f046604cc048807c943b02dc0548016888309bc62442f7802207dc17b84408ccf080433348e188da1b62002c00511c10b5e00282d693bb001452b40fb800a03ea134c00504d10bb600282ec93ab001451d49d1800a2882215c0050855265e00289968a03001428043cf800a0f3a2a6c0050a990e9600283a4939b001463149cb800a3e2a4d8c00516e1265600289cc931b00146724975800a37824b3c00516e91f6600287d892b30014708405d800a017248dc00513b923ee00289d48c4300143104723800a1c8a46bc00513a1124e0028492917700144e54497800a125a45bc0051361))))) (q (q (q (q (ReplayFast.packedGroup 6 0x273a0bdc1df004214bc4e783d313b615244e2842508461afc36d808d13c626bc34385e1071e05ec66e41df8a5e273c1e989db0a92271421284230b9e17bc4d7838f07a204fc3e88a4f03a61afc36086db08ba337423d89e30c5613c4343857b0d6e17143ab41d387a6276c2a48a3f138900862978549071204fc01085ef00520ec209fc04513be15244e284fb17ce332c4074021871214bc2a489c5027e0eac01081df03a61ae416c84c911aa002c138897285b30f4c4ed80450a922714213842507ce0efc4e486df08be37c43fc87fb149e21f423d8b1709e2278c2ba857f0a7e17145b386ce83a715244e2804513be1a1c30c81d283bf15244e2804513be1ac4579868303a7278c36786ff071614f423883bf095e128209fc52f139e0f4c4ed8549138a01144ef841708321ac435d86870d12278c37f86db071628fc4d784af03a5025e29789cf07a6276c2a489c5008a277c21384290326180c4d7813f13ae025c2f7802b07663aa42088af30d76278c37f86db0e8a220440a838b17ce0efc25781df1409074e2bf84050ae904fe1e989db008a277c3278639108621145708a8b1889025e29789cf0326180c4d78549138a01144ef85ef011a025c225845308ae2f9c40687f7152205dc58b81a7077e29cc4f181db05b219ac3668475027d025e29789cf0326180c4d7808d0bde15244e28045084e025c48087fb10fa2c5c4f1889b03a61b4c52686cd1121025e1e989db0a5e273c0c98603135e17bc1df885307c6235428582bf0d0e10ac49c408d8bde0f4c4ed83ef07da0fac033806500c61b6c36f86e113c6025c49c8687077e29cc6b582d90d9e161c225808d082920961e989db008a277c2a489c51de62f9a409c5450ead0f7e1df84af07bd1bce2f78549138a01144ef87f9101e05dc5f383bf095e114c1ef460387a6276c2a489c5084a108c2f0838f19860f42297c52f135e15241e989db0b1a180c49c86e1057e0af446a89730bd606bc4cd8487143e09c44eb46038a5e16342a489c50be625cc00588d5016e17ac0d7899a8be70a142f585f28a5f0f4c4ed8549138a17a429788d5001625cc15f8939050a17ce0d78bcd1726072c1b381e48a5f2aec054858d035e0714600448787a6276c2f1848687a714bc1e98813135d14be37a85cf07a626bc1f783ed07d6019c03280630be61bdc25889c90dd214bc37945f38d8201144ef8549138a13ec69d8df5101d0f4e56589c90dea173c30185fd0be6275c4e786e907a514be02289df0a92271421284230a5e0e3c35f86e919ba17b431c89d6902715244e28a2f1bbe2f6a404c5dd1636193a25dc5d309751f7e14582891011193e02289df0852108c31c85dd0d3d152605f88f88a171ae40ec85ca8977160c5d444878852109421186f110ae218442f8a550fae20c44e983d117ea1a7a22ec3ef07da0fac033806500c61b6c36f895713c50f663438d6b0d9d0f4e02289df085210942118824874715e40498574873b12c437b41758a261cf2022c17512e6201c022430b816e20220bac3a302ea276c00c89e3006e2eac46a417593920f4c374839d08ba142c4e78583175220b43ff8487138a295442083d90976275c0ba89db084e10a430489af1b06278c388830b14c2246446a899f1b8625cc49c83010fb1142e1ec81750bfe276a25dc17513b618141ec4487884e10946f8445d8b9e0f660ba86f513b505d60ba897307470b04409417593920f4c374817508ba215c1d1417587a6175c0ba43a387a631d4378817593ae0f4c1f783ed07d6019c032806302e90e761e989c90dd2109c21283a307b225cc180848713b60e744e28df10fee215c25d8aad13ad05d62e785d302ea22c225dcc7507a50e76180839c890f121c4e4448b89961bda243c3d30dd20fbc1f683eb00ce019403186f7098e12f44d789c517b2377c45843d987b2276c37b84cb097a2fc21ecc3d30dd2109c21287df138a002c22f88d509161ff43fb882b10ae31d44eb8a79135e114c37884c90aea026428381590a910e8e24383a313c627241ec89730a162fdc1cec50f07a61ba41ce8739135e25045fd43d987460f62243c3a313c600644b983d98602121c39c83d9026e2372243c5070ad223742a843a38746276c37b8711099612f42b288d5138a32940058972874714fc2a289c9133a26bc2a483a288bb1ba4213842517910e8e38883d30dd2109c212864f104e20b457087ff1be2122c4e2845d0d8e12ec28783a30e6a121c69489ce8a930f4c2e785d70ba6275c2a486d3169b114c35d464f87a60fbc1f683eb00ce01940318429084a2ea42de8583037222c4327897305822aec46a464f8e22193a4cec3d313921ba42ed899d14fd193e1808b7b0c9e305a53cc3d30bb61ba41f783ed07d6019c032806317522f542c08f1f1161267637484270fee29545e18b6e92af150404b452f884e1094211852e8a170fbc031806700ca0fac1f6850a87a70fbc031806700ca0fac1f683d30a170c345c043d387a6278c38883ef07da0fac033806500c628bc4ed850b0dbe1b8404b8957133a271405f8b80933b24e465d800b11aa037401380a916f201d24abca2f13b6142c370893907a6278c38887d912e51bce1ae88b08a170f4c4f187110de626bc4ce8ea10e6e1ce4315850b0d9e192c4ab499d87de018c03383eb07da019437989af138a) (ReplayFast.packedGroup 6 0x15143aa465d88a626ca327c15b02da096c23a836c8c4f3d0c077423b85fa095444740898442087404481350475180e15e89768b7b1b541458289165223d20d9c5bd12ee0bf45a58e8b11ea06cc56388fc8bb30afc49e45c58b3200622decec50e4226da2d4c2bd127a31d461482c113ce23640e58b9488070fdc20186648a17142c47e45998582281a2bac2bf11b115ce0ad816d00f9152640088fc8a7b27cc29e8ce911f914f64f987150a5e339c39e452f8cae1e52285c2c115f510ae4f787370e723a84325842a89fb27cc1808eac897716340d785eb15762c9c4cd44a782ba23f2250c45307cd121e18089f2890711642b98ac2847708ec03e44718c0e2d3222ec5410ea90bae3df81eb0092013447a8587052210c2134c2eb04d20db40b683fa8897141c289803c8857141c49a442985fe0594362442783be2daa212c2850db1108e3af83b08043008427e44198042176220bc0210c4d0546010815088230084525440f804224ea195c0210655102e0108766880b008456c43ef804237a21f6c02115510e6e010839a87d700843b143e3804220ba1efc0210fc10f66010876887a700843be4069804201a21d9c0210fb90ec6010876487572e340e58bc507810e9e0e58a8887171dc449341df835e077a185cd0f08be103c63742fb82da17d20efca3703be006438a87130da21b346e38983183a17fc5cf42d1860232ea0efc6cd05f619742d7802903be1c44368829906020c2c4bb82c1057a236449e80a905a20e02185c6d105320c0436682fb0cba16bc01481df146e1c5c37e8ab1129e36e44f289810ee20c441908931173a2a3404f83f485f71c5438986d10d9a3c8400a8f33070216bc399829885b30c0439e403d983a3c8400a8f330079077e3898715074e1b340d785af0e662f3a0e9c8190d8905ee22a83e0827f02b405e80b301b60c2409f8b4b10b904fe05980db0166002c05e80ad10da0c245a540db918e002c4894097835e11d419d8339115a398c0e882890b2200c42d6899b0832120c6cd86d8811b11d4137833b0672173c2ed85d7011a06bc4568dd31cc607ac4de81d1011e0a242c886b90b5a266c3a784830db102362e985db0b9e22344dc8dd3186a06740e8404584de374c53881ea807f023401f8045012d00fe0318339008a00fa046c33900c500fe01f806308be1b741428bcd111a1bc46fa8858808b13ec16e82fd05fe0ba4022890718ea0d6442c8705011a2442022c2e905fe0bf416e803f08be1224138804506e6151c04580db050a351c77e89d1138e166206dc2e905ba1c946db8c0a808b1b7402285d31205025e138836c811b13ec31f8e4280cb19dc12586a4807f00fc031c83311d900fe1428d4700ca00fc47d814118f500fe01f8dad03860a1436e80631b8e2f3416e831f00cf13ec41e86f080c700fc36e8285174e0db444b82dd06020ba40314065807e0a1477e86dd04e239446498ba7112e0b7418082e918fa01f4045854700c7242c022c4fb0b5100fe1428efd0b9e176c2eb85d3007e26d44fc89fd035e09c46498c7d079d00fe6d681c3050a3bf44c6840b04de00fc649808b0a8e07ac0d6884e807f284c45680168043108c213806300ca019c1f583ed07de01144ef8549138a0f4c4ed80210dba00fc27d88250ab6173c2e9880f1162293c53181af027e0e242d8862b1ab100fe0468973084a109c1e989db00421b742a489c5007e27246f887f710ae31d44eb88f905fe2ab2046c3d313b6008436e8425084e15244e2803f139237c41f7806300ce0fac1f680650ffa20ac25d88b10fee215c1e2800b0de2235415e85db127226bc26489cc807f0f4c4ed80210dba011404b85430a82278c58b887f105600fc0bd8972807f00841f7806300ce0fac1f6806507a6276c36e84bb116200fc47d89af1a621f7c0468bcc812f025c4d780db12e600fe1f7806300ce0fac1f680650a9227141e989db00421b745ec88b10bb610a42128423035e121c4eb8ab904e206e42a385bd007e29dc41640db80420fbc031806707d60fb40328549138a0f4c4ed86dd012e26bc5ec88b10786002c46a84b318f2129c6098949179a15e408e88f8812f0f4c4ed80971272036c15e897282f715245fb40db895e00841e989db0dba01141f783ed07d6019c03280630246036c23a89e3162e21fc41584bb11f222c40b282ff05f62f3206dc09712720f4c4ed80db057e235206dc4af00a605ac080837301b623ea04bc4af0a9227141428257012e23540058973024605de45b85f5038e36b2091c45502da026204bc0dd15fa0c2a046c3ef00c6019c03283eb07da0bfc5c0402187a6276c02289df0a5e273c04b802113ae193c31c884314c620243708e9d160e24e2010c52f139e0f4c4ed8549138a01142128423011a26bc2f0838f07a21f3c548802113c61b6c58b402188460f4c4ed852f139e02344d785e10a9227141c7842507a21f3c3fb8177004204fc2268687024505de1e989db0a92271421389c90dbe2402091c5411ad6349c367408d804215244e2804513be109c214844b08a62f9c09f880d07121fdc548808d02ee048c53983d913c500862a489c5008a277c01081df02f6074c4d786f314c60b644f186ff162e0e2c44083df102a2f9a16cc04513be226c579827104ce1b4c31589731232224417286fd0e51074e0bd852f03a6)) (q (ReplayFast.packedGroup 6 0x3464db829b14f6026e01889f50136358c46b4097835e17ec13883730676025c19e83ce8137026c1308548813700c44fa84a702c223f2018c0310ec227c4049842713e60344371873f036624740d785fb157209c404d80e30c562cdc4378a8b01de024c39f81af0bf600c4138876113e20344736842b0b7a34c446c8bcd057e0bfc061893d013e17d415940e38b561acc1208c388063024c4bb801901c60b0446c85fb016e02a401888f481c725dc00c80d10dc6024c0d9891d0c56194c4f982e5166e21bc54580e301df321c4d940e3812625dc00c85fb057a0b0449e88d9016e02a40298b2511e903464db8093145e27c416082bf12ee17cc49e409381de08444f880e301260d4c4bb409b85c623f4176895a812706cc48e89eb01de08444f880e30126101446c87250be209c431e8997127a256c04d89f50d0e2c7c45984150cd6186c30e8d27113e2d9c292847506d221d40268497069a0f0204dc70505c609ec37086450d2e0c845848a0f10d21e9c3d78a9104520a04164857d127e04a40f9866f0cfe1ae441c87890f3e070467a809b01a22c3c296865c880b0afc49e828512f6072c5c989b31b7e0ce44ad89f505c61b6c587409381c608444f880ef13e60d4c4bb8301080a024c077821113e2038c1a984fd12ed0d4e16082bd11b2281c49e89f505a70a14214813901ba2c120bac30102e9024e07780e30be227cc1388301094a003c1b6806f00da022c04982d312ce1ae43438352880b1a5c20442c38a0e144c49a40e39e86236410889f101c60b0c2328977057e101449e44a788ea358c1b642c39e86236410889f101de09c427640e39e86236407189b3042227c4077842b05861762252c9f30602003c56b836d026a05c2215c27314710b0e4fa80e3136608444f889eb0ba6160c07781b3123a0b0c232897704e217d434183730856056c0c9854c88cb3d0c46c8211058227c2161c9f508ca0a147a188d9042227c44f585d30dba03bc0d9891d0de221644308a63102a12944bb814d1d5627cc29e8ce7053213c47ad82c3150a2f144f344a581de27ac0d984a5123911967a188d901c626cc10889f113d6174c36e80ef0366247421984530de221644308a63102a11944bb84a584e217d41b682dd06022c244f94465829a3aac2b184f10a7910ae16e83010df227ca214c2851631061e0548f5a81c703bc0c3897701c609c46b184a6881310ac38987150a5e05d449a40e381c624f4108857513e10f561718a44830f038c49e8211057a27c2071c28513d608444f881b3123a038c4bb818705ca19142048eab0e5227d437e870512b60d0c45a82af01420f5416a44098ba6093636e876a830f09344f3828513e610244fa8a3719ce03bc14c87370a5e192c0c3440981c625dc108859913e1038e12689e7078e0f0c10880ef01c627d420489f306020b440e986cd09aa3d6c04f80a381461292204c21113e227ac2e986dd0366247437f8b0d0c8a298c39482dd114223f2071c2851a8e038c21684059ac63942126c3c7042227c44f585d30b061b740d9891d114e0edc1268285081227d421489771a8e0ce40628dad037213ac77a8827105a20a457087ff12a6123c293846508ce29d43aa875713e61c74337864512b625342cf819515461012214c24d081227d414289eb0b0608444f886dd01de0b0446c8c5104e6013421481b909d6295442b8af088532e640f180d51eb51026126821113e21b74204842909db0b044bb4429842227c412680ef09da10a447e46cd81de27cc301c3010a531b1417dc2fb0d0513b629689d8881308444f880ef13d606cc48e88d9140e25dc0e982dd06022c3c4f9424d842227c436e89eb01de06cc48e893d049a27d42cc897704e20afc46c84fd132e2c3c171895a87bb065c1c985a2849b24f410889f101de0af415f897711b209c46b18b1e84231d8407741338c12131c37d40ef87ba25dc07789f306020e82077c13313e227ac0d9891d13de18ec07789f50dfe060c4ad82e3153621a4437887114aa2a4440f8a2f0b06174433a8b031bf2380467d859f09da36540cb82530792102433683988307093447e40ef87ba25dc077895b05d2060a077c13313e21bd430481b3123a0b8c09989f107ba25dc37a85cf042227ac4f7863b136603bc21d8bef048e23f417f8620882f160c20b852916dd03be09989f10dee132c07743dd826627c400c89f507ba00dc46c43dd93d604cc1ee895b13e200644fa89ef0366247437b84cb158a26cc4cf843b1086212c5318815153627cc51b8ce7107e1cdc75084f10cd2156c30c8dc887bb0f5400c89f513e200dc75688d882670f744ad8133127a180c243c05d11f90b4e0d989f30e2e1fa41988ca4847b0a1c1b6813186de23ec48a81310e3e0b4c5c48adf0f7904ce1ee895b090e08f41968e9b06de04cc47d423d92ee121c1ee895b047a16644fa45a9813e3d6a11ec287068608f45c9448787ba0f544ad43dd874227bc4f585dd036624741ee893d0dc21bc442c8a63057a2a6c243897687bb27bc1d089eb0bba06cc48e828507ba1b3454d886f15161bc42d486db12ee0ce44fa46cd99ce27ca1eec2850bba06cc48e8b930dba1bc442b885910be2a445318831153627cc18089771a060f744fa8a3719d51ade3708b848d070db41b7815b11f519de0d381cb0be2099c0f246658696) (ReplayFast.packedGroup 6 0x2152049c63d0bb60d9c36e831301f21bcc34d81010c36070c0dc800505ba0a1425684b3174a0c4404980670d9e176c36e871f120d0d9e34c840486271a64202863d0d3203e4002861b03861bcc34d810104e22dc41b981eb0b9e17ec3028e030aa60c4416e836701760c4c4d980670d9e23da1b3c0f90c36070c379869b020202c42598f508627154c1e182dd0176133c18989eb00ce1b3c48143138de2215c42c8a91149e258c6e6809281631ccc30d81c3143a02c43a280f90c7a186c3798313098606e41b386cb11ed0d9e34d80f9000a0a1437982b306ce07ac2fd890301631ccc07c8005050a186c379869b02020c4c15983670bea070c0588119014e1104241801687ef018420e83f68e8b1a6c07c86f302020c4c25f80928e671a6c07c861b0de6040418984cb0386380c07c86f30d36001431e82850d32186c159836703d6173c18886e90372101438fc6750ee21b0e37886c3150d1a6e30d80f9009a076456144c380a6132408043138c7a1bcc07c800505ba1a6434d831300a62cec08084c30e3e0dcc1388a2713de04ac1688a248e3f1ba418885f5065a0d9c51c8dd3144e288c4b285cf1e510c4e34d84890de6186c0dc80f9000a18f405d871f0e6617d41b3804d020207ac267860512d60c4c50947338de62a3238fc6f301f20a146ef84cf020201342fa84308de7186c0e386f28c3703e4002861b11f60d9c72446f381b20ab45c5807c8d371a64142863d0d3629846ef8b3b0de627d44e18a19001a28b445d890c8de7360c4d98d7b13711b3e1838e648d9b3e0c424469b81f21a6431e86cd0c360dcc0dc81c30bea1b3c34d46cd81f2001434c863d11f60d9c06c8aeb056e06e436686cf8bae1ba4378885714fa14b44b046cd81f223ec06c800506ce0adc0ec86cd1c8903e612e80f88cff19fc1b946cd81f60dcc47d80d90d4f2bac701469b8c7a1a645158d83137e014c14280eb02ce09bc5c5804503c60ab43008101142a35ec5624699850a314419c8b8a8cff391447d465d876e176c36e823314fd194e05d84ce8c7b072c4ca863d03c60134329463d932a18f40e5865300de0a145c980a9033a06b45ca833908020e1c34987cc8ca70a143a5461b83c603e40268ac283672e340d983a7117e2d045c983c1009a090c01c461582d2056403e460d801611dc5038a36868b12cc22e875107460d142bc445588aa01f2274c7510eaa0d162c38345048613a22f2c595038a17222dfc57b0af2114c26943f787ee11342bd81430aa116d615f88c487970af447843bb8152201c785431b84e2151a150c0eb019b02ec50340cb9ca63c5202ec0cd01960c8418d852d0c1a117c15083290ff237d44c2896900ba242a167ce1b05d222aa12ec25d12e90a760118120819b0afc06583210636074406640838106157a065c0cb0c19074617a8301129d032e16780cb057e0af4296873f0dc20a6c14e86f110ae1fdc5488e9106c23b247588b651d6a1bf44b4898511ce2704138860713160a1c1748053165e074444a8dec853b0b3c15f82bd0776117c065852d0dc22cfc43d88810ffe0ca4435829d0b6a1faa167c6e1057a0afc30d830108be032c29685bf10ae1bc41e5887b11021ffc194886b053a16d416787ea87970c041e545bf857a0afc30d830115220f2e76480cc81970af415f80cb0776032c385860d057a0afc30a861a8197122406583c10c1a1b8415e82bf0a5a1cfc59f8e9111021fb440688570ffe1bc44358c5f0b7e186c18085e5168a09c400781470ac20f2c469815d11ed032e15e82bf0c1a186c0658a911d223b241dd861586020332065c2bf0c1a117c3f680cb08fa16fe27d878687771bfc38588e7015216fa065c2bd057e183430d830101960b3e38580cd95d23b7a065c6e1057a0afc306861b06021fb41e3845f0a5a122439f8b3f110621ec44087b10ffe3ce4194886b019a032c14e83b507761fac2f287c90f2211f427984f907c6041430a8585059e2ba446f461b919a38bc16e812b16c1183615f85c7936e02ec5a844fd89fa23622dfc9850b7e2e244b440838106156a2dec16b06e516ae05780c107e916665a5862e88730b045be43bd8e161b6c378885715222cfc47f87490a561d1c3378cf710c21f5c44488f30ee2072c684867313c20ef421c8b4f1bc623da2a4c9b1121a0bec36d86f110be20c42a4836c8afb072c6d64549848e09c41378263120e17d4475863b0d4e1a8421d866f0cea23dc0e58b930bee1b542e342fb85f6001229ec2fd04a913b614286db0dba243419c8b9289ab117c1db8c1a894b129449644ab839636fa253c28b1661129637784a517ba0c8a252cd51092f02a405b8b4b109111960d7858e880b10145ef440995c2293c2ee8639176510164868bbf11d2002c710898686a70edc2c1838f10ae216443087f714aa2b843eb8361187e21342db8bbd01020f44096822d0c1a1a64255434d850a072c2e0896685d717c40e58a348593293c5708d9085030f8c7b842618162029c42442418a1e1cd20d9c8bf01aa2e0a0c1c1b30136024c4bb8ae30582060c46c8f131d59084634d881311f507060b1807c8253143467440ef8b1a17ac0d78e0c81a325dc049c09311fa0bfc72989ac813727c46ef80928063024c01885f913e100c6068893d050a026c4bb803113ea024c16088d9035e17ec628827305d5))) (q (q (ReplayFast.packedGroup 6 0x78a0d4c00911ca07540d441fd8c0206bc13b41e7815a24220eac8fb06c60a142e040118012004447281a986ae260a008c19b002226fa0cdc1cb0bee36b4045c3370bea23ec61940118012022c25581cb078e075450a819b00220a145c982d106720cd406080af19aa1c8c2368595032208d431481fc8023072c6d6819300120f1c0ea8a15033600442ef808b125218ec255801303960c4419c8a2b0e16101c6f281a906022f145148cf3166e1be44348581152231643e641d583962ddc2f583ab0bea3594731419b801227c4008808b125212ac00981cb050a2e4c19c8a2b033606a617182a883370a140cd8823103e1dbc4378bb11c6627fc5148bc5060238f20cdc38f0bbe18ec5ae8bb303261fc4168886f1c6628a2045c1cb011617d46d6408b839606a457382b503aa2f144338b4303361654045819103ce08543c041e7860624220eac1cb03522b9c66a401784ce14a410c86ba8023288c2f881cb050a04e42e086d306b60792004c009144600440e585f103a900460048a2303ce26fc30381d50386071c06e8489078a004400b8983003228ac214854d157e1b4c03e81ad08ae00ec75486ba83cf002451180dd0022285400b8983003228ac13081c7038610a4369807d157e01340f389f084c30a1400b8983003228ac3e38009144631440268de51321075600b8983003228ac5338c510b0e2b9c15b8eef01b21b4a0cfc60703a900462fd801713060064515801118a20134139854680231b541488ae71aca3832004c0090022380a004cde504c2005c4c1801914560374244800915ce3bf418b819f039627ec3e383c10626219a0cfce03055a285418b8f4508ee2b9c00b8983003228ac0e187bf033e322c3008bd707f2187c69742ad81ba12241e28929002e260c7a2845f003228ac5738c51009a166c31d85830ba20ab47018afd0f7e025407b83e10712300a18bcae7002e260c00c8a2b16fe1e4c15743138b2a2d643bd42ad937e1a5c50a860b0c76344c0c640098012380a154c9bb14510986701801713060064515828f16ea004414781c316863142118c53f0a0e15ea0bdc75b1215040603e804f02d205ec08083b50f490466156823f00fa013c08c4217854210a45df41e7978e1b2c0c98e4c83c30f8c29c41d580a61324250419f851e067c7318c50805700ec01583ce83631b7c61485dd0c76094442b885f085e1fdc418855716b503760548f3f01ba2bf478e4187850a04e207ec0fb1e7e037425980fd16562e540e381cb023a152c03e84c302860f0c63c411d809a04660b4810081fb3cfc25980fb01ba399c46781690552152a07dc9211e7d03ce0598316819b17442c186390e0a20842cf40b998ea216c4cf40a789662042024c0a900c21b7437780a7137a03344e1804901722b0405b8835051e070c3df8c5103ce0abc132860b12aa245c64586f117ae21641fc8a63075a2a6c2a789c0817303344e18049158202e2024c049009a20d41478c50817302e40e180f2817303344e180a70dde078c0f3860b017220d41478c8b18a20abc1328bd707f2187c4c788d11a59033605380cd137903ce05c8834819b00144b88279147902c614787bf04e63142053cac1014e0a1405b883503862642053c285000a25c4075804d18a203344e14093838606740f340618b9e175c2ed85d3137a26e403080a9016e20d2030c28f0386067c64582bb04621b4c13380d9056e0d042c781fc800b01840548005002e02c431e86dd0126029c0d786611caa06bc42781930f5a12344c58834804b00944b74005838e25d4079800481f31b7420e40f3852e024a06ac8ff19822432058c0930176061a053c1ad012501860ce8092802f01840538017012602a456040a7812618f402989dd0c122b3451984cd078a2812030c0930152379200bc01701ba2bbc0588afd12ea0c4c08040178126029c06a8de5014e018407e80fb01b223ec06a83c7012618f42658c93023a03cc0d8819f002e1b3442a40f3814e036403080fb01fa047431e88fb19262a7426584c5018a024c0c980f3023203e41db8c3f09ba03d208ec8fb13960ab41b940f58b06175465940f3814e03547ac809280c3029c07a80f300c1046650c8d83142503d607a80a680c3029c06c88fb012601842fa829706d5018608c811d0166029c06c88fb0126009c06a83c7034e06741fa845b00c2312208ecc110126029c06a8de48233029c06c88fb01aa19fc15681e9023214a43028459168615fc08e8c808233024c01380a701aa0f1c31e86f710ce067c30540a795de25d40588101014e1a9c05389ff03aa12fc4f88093004e2b9c6a38a2b0c7a0464511847f035e285208cc5f504de024c5778975004e14a42418c49042e04641fb41d5814e0f1c32940a7814e132a058c09303aa01342fa82b6814f1d840498aef12ea02c405340f99eda27d2058cc9303c21bd2053cafd0c7a0f1c04980270162098472b80a71ed102c60ee890c8127186c0e180b11ea21bcc07c869b0202024c30d81c3062712e470140ab957a1fd44df40938626186c0dc82850c7a1b741b38093015627745d289bd062210762eb871e8157024c31e86dd062602c407c86f30d36040430d81c3000a0b744da89fd015613242eb89e700ce0b44500409386ce18f436e831301621bcc30d81b9050a176c04989fd14ba1c7a055c0ab0172) (ReplayFast.packedGroup 6 0xc442fa807f0779008619680428003160c36e85e10002395401040018b061b742f080011caa168a000c3b70b061b742f08195000201a43fe87d5057a0b041894001876e00042c185e1104e20b452a8ae10fae215c2cf83d1010231d432382c1088e1de46334069876e1b742f0806912be0202034c84d0bc2160c0ca82bd076e1b742db822d14da08d403d87a106fa113c034812d16dd010e17a80a4804317841ee40018dba178437888630f82010c1c78021000209242c1885714aa03ec05c814d02060af473940b986ca0b9410340018042010c1c785830bc21b74378885714aa21645318ae1017216e4000879d040e19141728b8f057a06540df40018dba1784378804310ae29542c180b90b6e0f24010838d071e0de45368861102a083c000879f0f4608241ef81ff0292053c1d841ff83fe158a104c6dd0de221645318ae11516160c31a861716c6081431b820680031b742f086f110c220542c1885714aa29b40218379071e0e3401080b90b6e0f2410785b9072608ac3b9822f08d60004104420f9006083c1f187010e0e140c2b1855b0292103c29d422f89be13642ad422b82fa09f40df420f89c2136c2ad420d8a5626aa0ffc4d70ac102e605c86dd0bc21bc40218379071e0e3442c8a6303fe0084103c2bd0582083a0ffc2010b36191475582e509ea1a44140402180860de42c185e10dba1bc442b8a5510b2298c57087f7076e30c40ff8645057a0b945b18021032a1e7c11a41ff8dba1784378885915c202e442b87f71522218440a858314aa29b40218379071e0e341db85b71862213411682070c6a2d8c0ca8393041a200c3ae850308ce10f40ff827f00f50836116879d04130af40df420787c60fac1ef8837100a103c34085030e862a62042c20d04122d8a03dc6dd076e16dc1168a6d046a2edc3d0846700d2123c0968f368087160c2f086dd0de2215c52a8a6d10b22b8452787f70b46167c0cb81950c8a18d4323807b010a053402183e30eba11a41158207076e30c2115c4f308f5081e081894516e602fc58589f2808705340a786dd0de2215c52a8a6d10c21f5c42c8a4f0eea319c02183b707ae156415e8207041f040c105ceb91295081e23d846308c21042081c0dd16a503ee117822a810b160c2f086dd0de22164570859f0c6a19142d1820f041606540cb819310ae295443087d710c61f0405c86ef06ca0af4160831106260edc07d81030f3a20dc0428319062a06fc46141038dde1b742f086f110b22b842c185a30b3e1914107820b057a218c3e083650622215c52a88610fae065c0ca82c106260edc07d807b0c8e18d4103819314da1ebc1f1875d010a1c3c1418103059903ee07880fb129502161608eb9010a2572189c23518ce1ddc3d0407b8c8a18ac36e85e10de221843eb885915c2218c3e0858306f60de44d485a307a2082c107831309e21564588807b06ca101418c895086271b742f086f110b2293c69b88f3017e264a0e0c15503810b5e1298b5e81a302fc068425d84ba0b5a15ac3010a1e1c4c39c42ad8ae615e42bf854508a909d634b8ad30c0e1aca0ffc6110c1d068e02981a283f31e7c1d841e78bc20d443784185881221620c0c27f16d1036e0f38181121e0afc06d41818626060417d81fe83030c5c0ff8181125a0ce40c2828506ae351a0c0c181018a036c36d8275122e0c5c0fc82ad067e215c07087f71e690606142831703020ad213ac275062e0d6c15b818183022c721adc317013e0cfa1abc027013e211a13ac1ff0bea0c4c1ab81ff067224b419689110e1617d418880db06ea0d6c13a838a86b7022c0ff433586de0cd41b6410188be13240378a6b02010d5e0b088ea86a32b3c5d7409181220db219ac15b08590c5e65d83139a8a07fa181c285053600fc77e818e855b07fc06d86f10bc2176c2f989228117072c2fb808a8553072c5a082b0806b2e4c01a82b0852323ec0c7426d8372325c0e542618b0619d4700859f07921a7a11ac5b70b7608b40df421f88da0a1405d8beb12b106a611a8958823317dc2f241078992046206dc929081a06a448b8107122624a430486fb098212d448e891f11d6351406d892b043e079c45084931bba243c23a86ed125906a608389130d2e036c495821f12520f1c0d48923001a24745578a2f1efe24b4130888b0c4223aa130c1071a8a244a0d4cddf1251041e0d481e681b7079c0838913003203ac06d891d154a23aa083c8eb100e041a10fc21f0dee24a210fc9291bbe087c49189290962247c25e891d098e245c6838a2e843f249c0ff88eb02ca08666a28e3a842b12f437b41ff83ce03ac06d81f9941224720f3cab7118d075652c8cdc835324a400c80371259068e30081ea831f15cc1b9410d885617d2043c57106e500466bb8a9a801300240f38de4801333b40048add05fe2422004c1a90022002447289830032002c51589f1050a02fc2038efd042a27a42e082b103aa01f410c81e5015e335454f810d08da09841878087131e164464581a31a6607fa043c1e3010e0794305818f07e61b6469981f903fe1d3c136418f831e165c10f865b0d5235ac3c2426188da1c441d786d90b22165c30583511cb62c4210cc9830012239400589f1052e101a10ac00911ca260c00587bb13e1075600488e51306006451582851dfa002c4f884070352170403e8051052e)) (q (ReplayFast.packedGroup 6 0x6ae0d580da802f005c06d41fd840207f21ebc64f01b508ee11d80da84d309a406d43d18b32036a1e4c49701b50ef633b80da8113022406d42f785ee036a12cc25901b50eee56480da87632d2c06d433184020cc21d7c65f01b50d1e1008346875b0804351425584aa036a050c2010141027604e80da8757321406d43a99692036a1cfcb1501b509de100827687271ea406d43918f36036a1c6cbe501b5096e12d80da8717194406d437d840230da1bdc20117ad0de657f80da86ef2b5406d405980b2036a0fac1f501b50d9e100866a8427084c06d4365840219a20fbc1f701b5098e13180da83f708040fd405b80b6036a1b1c66301b5087610e80da8443088406d430f84020c3a1adc64d01b50d5e32c80da8343068406d426584ca036a133c26701b5069e0d380da86130c2406d4351865a36fc59682e901210d166fb80da867f0d0c5c9431985d2265c11e826f07f50846347814c824705ac09184750b7a15e4523821082e30ce477e81710c45011e483804706322602023c0b311c6002c023432f850a3bf218cc2ff0bcd08b611680da862f3664746425d84ba2bda18ac1e303ca014c305421b8436036a189c0dd12610bf636d82fc860b1b6c33a85d70ed90bf63788859149e33e217cc7071a910bd609f88f0821f02a405b8b4b070216ba085c10b021d0bb679d80da85bf10ac4bd42a98bea0db2128c3251199022e04582a882f3160c0bc410d821a022a0bccbbd02f2206a0bec3e9095e0f120b9c1cb0bee398a00fc6dd003e238c36d88e905da1c3207ac5ef168d007e176801f050a1b7c46d86db11d20b7c36e86c105fa0ce4466817d11ce1c4407a88e1084a23644698285039604e458a82f9093a036c46f85cd04a218ec6e6866f02e505f617e8b530db623a41a188cb067223341708587003e234c36f88db0dba1afc35e81cb178a0bd42f588df0f1e0e3c0be42fd850a1b745c942f59796398a176c6dd05d906de0db85e9172d0bb62ca8eb2803f1b7c46d86dd0db6007c47440f58e22129a00fc3bf050a072c08c85f701ea0aac5e28e63003e21b216fc6df11b61b7416f88e30bba178c61e88de85bf1b7c46d86db11d21b7434382df077e234c2f083a711bd0b7e36d88e90dba0b7a166ca63149e0e54621874c807b192c32b803c854b2c8406d429d8bfe285a14ac6dd17c10a462a083448507146458841ab8c0206ac73642818152100213fc45317f909f6389878a809f132430a839f0892013c1f4426b802a3ccc7908382809f02642a2804e8493002c46f423994d2036a11ac595070d08ae46d800b13cd051e4d984fb1381010627d86ff0dde00644b8887b1102298c40a8727107638ac0a3837506de010400982ed065e26f431f80da80831c9417180db015a08ac5a5825b008220d2117c5fd11ed08b60ef8ad0845708ac11681170a4215c437b422d890a1bda115c2fd04c60dd2107c20f0a2608e2107cd230a2e2682104c63f0d4105360c7814d0ea9081e36e86c283ff0e9c0e58b41147507e636d8f5d161107560ef8b22818f031c38441998756072c17c418589f61c9a0bec90510dd05e637483b70fee295470f836082e31514148415d8e3a0ccc3a9414f84d6036a0a6c54511f504ee0bc819881eb161c158409b810639841d4407b86662a5c14a405f80c6010e0348908808304ec14e401183f206fa001c00f05fe02f40568adf109e000c43c87050c7202b417f80bd1bba124c517831108ea17442028ca10022091c19f815d1745000e17f80bd15be02b41fa8401109e1a5c0018ca50e7a1b446104003917620cc51782ff1bba124c23a84050e160c440208ca910fe20ac74681bb106221ec5708a4f10fa1bac13d8583015a2b7c05e83770f7213c428d8ad71ac2205c22f8855159620d41c88e0f01ea18ec001404185fe02f456f80ad07ea05943418ddd145e01ec1ba8311080a091c13188fb1c6a017c09d88790a2e0482007c2c511e6240c0218909001e242c31c8705008204cc1ce8a2f11ee23fc2c185d114860edc10a88fd031a0e3c5de845f103633745108b570ee6295421a84f7054a05f420c4041858a010c007890b0e0a240c31c890911e6222404d80c905ba35143c7886910de21c43fb8a550fa6207c41886f5159a29845178aaf0b9e23dc462858314863bc447f859f08760edc0cb8195071a01943388041082d032656f862e8137240c31c88fd09f600343938d7f1e79003e484890306aa201c6628a2f0c5e026c0078b7b0e7a1cdc48686d10dea14dc33a8b150532182428980db032623dc31d8bb8801f0eec4628a2f06aa3314481862b001e04cc1ce82fb11ee23fc47680c91441003e3158a2f06aa33144818697001e20fc652890d0da21bd433a82990c12064c5dc88f6801f201c317841b0e62147c3f78355198a3a8465283bb04c63cec54b8a5f0476003c09a8c6b134205c428341498c5618ec39b830501b5040e1db85d10b060e3c0ea84d4814b160c1c783950815010e48180431216040c382814911da14f405282e301b505262da8b730dc21c1431c85dd1cea1b842ee814911ee1bc41c78184829305ac2618d8b11f60dd2081c04312161c1448182dd014a1adc47640b986420042052c4ed1709010e4818043010301a4476407b86de0dd419e88fa80d30afc1dd88c4808717741aa8cc513620bec48685490bba) (ReplayFast.packedGroup 6 0x96402681eb03c6173c0dc86f110ae21643fb8a55149e040447b84eb06c219742c4812d03c100fe1a1871d05e20ea405483ab016e10a40854023806e242403c890b00f6020448180cb0046176c2eb80db11ee241c27884fb04fd008e01b890900f2242c01f802300f6020448180cb05ba093459b4081812201ec0118079121600fc37f803712121b742e98e7502d607e416e82e3010223bc4ea8906812301ec0118079121600fc37f803712121b746a280cb1206174c73a816b0432241c040c6750dba1bc43b8885f062220c46a5836a80f700dc48488c500f60d54142808111de0b3c19680970122008c03c890b007e1bfc01b89090dba174c0fc8e750de20cd442c885f120e2b84418867515263a5204bc08111de0cb41aa82cf006e24240118079121600fc37f86dd1a8236fc48181b90ba639d4378833510ae3a3c4834081850a00dc484802300f2242c01f86ff0dba222404080971a82240c2e985830de2215c42c8a9115c2298c6b08bbd0b3e1ca4393874d072e11e427b877307360b1c33d8746812f00dc48482e303f202465e6890281030a1401b8909004601e4485803f0e7e1b7416e8d45166e07e4437890315161bc463a81af0b9e176c4838e4111ee09c408681c71ba6063c45b80d4804701e448580231a8a1914481863f120e18ac01f873f052e09c42fd80e31571008e31580791216008c483863f0c72240c729838d0516024442840238c560204011890308ee0244061828b17990246013802905321b542d74023810218ac03c890b0c8a069c0a784770442008c061828b0531020631580791216032c4818645016e053c0548851034208740fa8975043100fe03c890b121a020427d803f118a024406d80970c7e033a06dc355006e242436e82dd059e1c141ac8f73120e176c2e988f71206014c18d4097807e23144868097019f241c46b8157163d025e01b8909121a020403c890b09f63a1463a4091807e231401b8909121a020403c890b09f635141dd80cf18ea21645278a631ab218ac31c8903071a34fc36a80da807f00dc484890d010201e4485803f011b00dc15f8908810300dc4848081120e175c03c890b0dba02344768285067234946a38351012223bc6a2876b1535023601b89090b6a05ac1c88081120e01e4485803712121b7423b831911de003c49281af11ee068c26488fb0a8a048a040c079121600dc48486dd02060ccc23a833911de05b44768705043209ec171808d012e240c04086f0820701e44858037121204fc08188ec827f00dc48482710b7a16d2081c33904e20c0a040c85914c62b8442b86dd0ba6160c322859f0ee611e43964079820600dc48480790101040e081890706aa09c40a68cc502922dec39e836d0e2604fc29b414d8206241c32b853702930524081890704e2240c1aa803712121b746628ca50fb20db427885f503ce0b7c47b4149806e017a081c0371212003c477825d0042231403dc2bf11d900de517807b11e21bbc00c890d006e231405d8ddf120601ec47881490dde00644868037118a23f40818b3b11ed040e3b08907087600344858bab020623fa0a4c07b11e21bbc00c890d006e122c462407b945e377c4818761120e003c477807b029a052409988f70ec2241c31d821511fa2ef440d8a5517c60e7447f414d84c609a20a4cddf12061d84483807b026623dc2ef800f11de243438e8333029a084422e821502ba08dc47f88fd04d218ec0bc407b9bbe1d84483800f11de240c6e781511216097438b82ef004228bc0a481a900f624320d4c3c30ec2241c47b843b1206077433a8c1907fa23f20a8c3551bbe1d84483800f1b9e23dc481800d11fa04ae16780c880830d5c3ad8040820b04143c883d2810713ec37f852d02562cfc2af80831cc2054209fc5b30825043e39f87e3050603a207fc8e7001627ca036c8d3001626ca015c06d049e00ec0158ea881d300541ee409d850a087c0d440898ba617741de804680af16b42d785cf0c5639d2001c13f1a8a0ec40018d111e2a04fc6a283b11d66000e6e7800280831cdc368839e800704fc6a283b106fe04fc0208d450762043c0c180ff034e0f7c3688057175e000c3f985ed029e08645288bbd06da18ac044405789e213ec39c831e80071bbc09f81a71712004c020859b0006011a020c13f1a8a0ec445480ff01d6043c09f86f709a21bd411d81831a8a0ec43778d3f0bf20e34116809d06ba0d1436b828b063e011c00986750dc603a427d870500ae149c67d8ab508760104117423b827e08ec202413f821e060c09f88f1021e060c005813f118a1bbc00c82a507d2242a152c75b079202a405b810f01fe1d6c1528ea5107e0ffc28f43e9821e060c07f84fb0dde002c46280b701522eac42888ff0342117c76d83e908422fca1fbc931127a002c46443f3815223121f4c28705e20a621f1c24913d502961cb80a487c30e5c5da410f8e8211dc0878d45158e0f42087c10f1cfd0f7e6a28298821f0f7c377810e87bf02ec05f803711890f767908f3300d50f5e05d8c0481ff1bdc265821501fe060c09f832311890926124897c8647002c47840ff81fe35141eb839081ff04cc10a818306460bd46a281a70d06098c1ba857301fe08fc0f143238dde085437b84cb0645080617088f0821f006425240e981d2252424d84950932363206dc10f01b5)))) (q (q (q (ReplayFast.packedGroup 6 0x3540058edf011e15ea06ac7110192033c274857a819f141c2898c1c819701b44b84001871e0002064c64b1622030e28b800e817b00644c140b18ec2011a056c0bd001d029e056800e812f0edc119409589f61cba049c129001d02462c085830059023e0af800e811b080c298869c811719d41fe40819382360c500407b85fe003a021c4b7008501e6288800e808b0c34007403782ca003a010c0bf001d005e059800f802e23f45be8037121200841aa801711fa0324662890b0256011415f88ed00f2241c54d800f10de3c942f94079806e242415f88ed00420d5400b88fd01923314485812b008a01e44818645009e0f540e585f112f621bc72088f7103e2a2c0c985e1178101e60108271002e23f42fd80af01820aec428404f8dba19142e9876b07a90116010801711fa35141e84021804223c2011c62b0439008600b88fd006e10e44844017806e24240118017008a23bc143802111e209e415e890d067e23b2010c04f118a011447780170042242c011803712120ba406589030c7201e447686e10102022c03d819d13f60c7447b408b809e0fca040c04f118a008c0e280a900f7013c78588c480f30ba4143832d1b7e2cb43a580a9039e073406c8b3902ce089c0fd838a809f01144778023006e242400582bf11e212ac4764045802e008c02788ed008a231403c8322808b013c4768045002e00844858023006e242423b807b0402296c43781cb01ba2a2c25d8c29120501ee027800511d9013e022802112161c1400b802308ee00dc48486e1057a0afc3db88f1118a240c2c680cb097602a46a281c5124a21440db88f6808b005c010890b004611dc01b89090102243404588ed0dc20af415f88f1118a01ec00789250b1a06bc2f588f70a4a011402784c9055a1144291408b8102243400b8697050a022c462800b02e223c2045c081121a00844858705002e008c23b80371212022c10081cb01fa12ec36f8b851205022e14280170d2e05c2040c021121600dc48480170a661b6c478808110f621f45318a8b15362aac47b808b11da350461389028117005c01b8909057e231400782630355020600b853311e200dc4848023010223b415f893f118a19bc00785eb01522e8407788508103008400b853311e200dc48486db12161c1401181ff001d01ee0b5839080d3064c5c4405f8bba221a021c5f700a6046406b8654802f005c478800b118a008c4838037121214cc48682d30101005e01189070be200844858037121209c400b890d0d0e22cc0ae84150d7218ac47780430e0a0ce423a88ed011e116422b86e11cea23dc2f0809103d5005e48380230886005c78a88c4802f005c04688ec802f00dc48486db0042242c37f890704e2008c2f884ab000a072c4bd88ef1dde23dc3d581e5134a015418882ab00be005c35d86b90c5619bc6b383d480bf00dc48486db0042242c27d81e70121010e24f8b670e36268201fc62b1765008601b8909004223b415e806911e1008601f828d0046008419f88f10a66243201fc725004611dc01b8909007e33140bd800b1562231448682bd11da072c06e82850f8e122405b83a510a21f340ce87bf03221a341bd403f806e00fc478805f007e23c4021890703a6008c23b828517a6027c09c4043807e23c44778023008623b403cc005001e022c0cc4043806e010a01fc00b1e9e2312011c02311e2002c462803f05ba3d3a01fc02311e200dc48482bd004623c423b8ab1121a01ec01f890b11da008c478800b118a0a14306803712121b7423b80b701ba0cbc6288615015201d40ce80b10f7e2bf44838095018a03dc63a809910ae01e429387f712a501ee01188f10016231403d819d0152162a03dc02311e200dc484800b118a23b4142847715622434628804d007e242c05b80f301ba183436e80a900ea024c05881c3173a2bf42e789070622031437881b110ae240c3fb8abb1e5630fa03cc66510b2293c42b87f7020201e42c38db50eaa0adc2938efa80f3216452788570fee040403e403f804623c400588c500f600dc484803f09f601e401188f10016231436e847715621cbc486886f057a2a2c4768c750de210a448385d300c21534048c1af120500fe01b8909004623c40408091078a23fc01188f100162314142809705ca03b4150803f1219025e01188f10016231401b8909012e132405385d3139a240a053c02311e211dc558890d006e242403c86dd0de2215c42c87f714c6302439488ef055e2be40dc80c5040e0ca43378e16812f008c4788477156200dc48480790dba23cc47b8f2b0bb61bc442b88590fee298c1b08c3f0e5e1ca4309812d09fe1c040f04091804623c400588c508ee02441e1809711da029c558890c812f00dc48480230795024601188f10016231401b890901020a1410b8921020e2e5203cc02311e2002c462807900f70b943c680ec80f301e401188f108ee2ac448680371212002c46286dd00f600dc48482bd11da069c1428c51007e099402688ef1eea07aa03dc62b004623c400588c50c7e19144838a6f120501e601188f108ee2ac4486803712121c9400588c509e213ec03c8645120601ec040c2bd11d901ee05b81af050a02a414c8851061e1c741a189e90522062c3aa407989ee13fc27d802311e211dc558890d006e242400588c50dba23cc15e88ed01ba069c197842900fa) (ReplayFast.packedGroup 6 0x304c0bb408f83420dcc0c7856903320702026c04d052e14a2026c079009901860748c1c809b064c01287610012106c3158001034e06bc1b383e305d600fe2e98a64804b106c00080bb004a069c0ce81ad035e0a041b34025804a001420d84f1000204d401f83bd14ae0bac0d98366807f03743b080090dbe1224002862b00020f140cf806100920edc047803f0099023e29986f1130a216437f8dbc809b037431581a9034601f4369804d0a8e07ac0f186a90372074c0c6817502e23412012c0dd09121d8400484f101b21b4c4d283c5033e012407a808f0ae215bc25f828508620374002813508be2694315804d0a8e02a401281eb03c61aa40dc81c1031a033a012c193004a06744fb884e811f0364369808f0c2a01f422c811b1891023e06c80e5018a1b4c4d280dd0ec2002424483c5033e01241db80610dbe00140478505026a39f461f408f838e03d43b0800901ba036436989a509120f140cf8061000a106c278808f0002026435786ab03ca0704122861f0426307469182e5007503d606c86d3134a03743b0800909120f140cf8049076e018436f85270aca03940628e7d0921039608e8b3c81b31d8400480dd0dbe0014278815901b22db42618049076e01e409a8115028a00fe2938dd880771b6c37f8f72805b0c04016871501ee1ce2016c03b005a09f41138f20807709f41138014805b00b413e82271e6500b601f8761070a100411a83830702219c1fa822901ea1a24016803b04e2010c03e80e5095204de0a1813706e108a60008b1300ba00b4667403f804200fc38a80f7194903260fd80c883ab087c66d40c981ee1cf201fc0c903aa1d840c182271a0a1e142ce838f0bc21b6c5788859149e2b8401f821f03cd089e32b81f583f607d439e421f89e20b6210bc271134908460058021021d083e5488bad1979081e4c08001130907de4be8095130617841c781f710b21bc435f86c1141a208c3b78dcc83ef0e3c04a84091305073602c800e82a305e40e6410985e207dc0a8810905b5080e010813483b705bc0bc81da812b0254740405b80b6088204ac203012a0d72101c20305ba025466282cf130a1c14103897115422e6c4bc8e07098d081e45c897d04060b741e64203812a058c013ccbb15be009c42e809f030d025604a8eca82fb02b474f4095812a2b2c0be409592f2117c16e8203000622e402289850c7e381404a4203826605f66ef817d12e2000c45c897d0c760e3c5de8d07104625e43b7839d090200342788985198a202a0bec97100061bdc0be8ddf12f905f645c863b177a206c40f8a55108a2f8c7078ce082c704b440e4101820215ec0ff8c1c8203058c08041298c0e114c03e86d304060144094817c84071b4c3038129007508063698a52824330d4457400f8242003a0aac155001d058e0b1800e83ff1454007405980b2003a08fc11f001d046e08d800e822b04540074117822e003a0b0c161001d07ee183800e80b7016c00741f58a3a003a084c109001d07ce39f834e83df1cfc34a41e18e7e1a4a0eec73f0aa1076e3ac840483a71d4420241cf8eaa10120e6c753080907063ab8404836f151420241b1867a10120d5c33b080906a61a4840483470d2c20241a1867210120ccc68b0809062e342840482f71a1c2024179868610120bac71b080905c638c840482df1c7420240838dca020a0b5c28f114500ae139802a82d31ba41a9416785de0cc20b2c7610b7d025e374809682bf13fc166415d83660662066c2e10199043619c810c82af1bfc3a341538db6309a0a8c29305ed053627e813482930ba411e413f8bf61192091c507024504e61748a1a825b1c840964135821e25da096c931087e0afc4c1412b91ca1d844714129889a3b82091c7151949043e087850b13e1044e179800e821f17143138404817f150420240b386aa003c05f80b3049102fe05f89ea820b08a408282ca82170c2400741078d1208fc2e5410382a6003a080c57b01fb142400740f78a1a003a079c46f0e2a1092077c3010daa08d4013829881db02bc060885481b7098c1b540d781823b1a068c0210305024e07f898480df072c553400180021c54049403d83de07cc208400180021014037803d0002101403780d10896011439e40d18e26030c39a40cf942225f2037c06f0193192c3898a4880df1d840378e5b02ea1e1203ac5850c6a1682037c06f00ea0b62037c06f1dbe0afc3018a9480df05ac1808e3a80031c440008ca50192141c03a400180022c44064806f00eb1c94107406f8002141c588400180020324388865701a201bc0678c1d0a7e01d2068c0010e221d840688e5a80df195c00080c90e220af403780d18a7e141c03ac579074613a2037c0151e663c8403a400181921c443b0869700de150429f85651a3e034432b835715ca00547998f21162603a41c38383099212fc2ce852f0002076a068c06f0aca2c42037c71100de15bc3a886ab162100063c280011a0901be064872501b601bc3ab868b01a901be06480d100de035c06780e381aa15ea06bc0d101921c9406b800b1dbe05a406dc57b0462083a06bc0d10192035c25f8169058615ea06bc0c901ae043c0c140d781a201bc064865701d208c406ac1c1001d0346064871101aa060c607850f048212fc2bd8657026a05bc08980d109de03a206ac0c90e4a0354283820e81ab)) (q (ReplayFast.packedGroup 6 0x3664668347057e24c40bc8b9d02f901e6059804f0092000400b80d901fe177431d802105ca04d416084fb00f20af40bb40d9809e00040248985004225b444980b30bba04d40fb84fb12e2057c42c8c2918ea038c4bc404f809e011c00b80d8809f00840a880b3000204d4005801711ce23940068dcf00d901260278049002e0bb401083f6809f037c0ce80df057a013a06fc04901be0bb409640e3823205f206fc049119a1d6c71740b1872a0b22024c175033a1e1c0ba80010166038c010804f008e02c409a81a704ce0394024802511a60a142a68607034603d40f582b30096037a024cab30aaa01241de40e5857a069c27d826703ce1b7404381b481c700040598639009e1bbc2ee8017004a007c01080bf826a13ec74b40a19566079c4b8406b814e01aa04cccc5146e26040ac88c10e6d003e061800e800f02cc2ee80468003001c08f8000800f00040d888fb000d025e08884030441013e001856c8013042c12a40018042000409a8009001600ae00b8ede8013000409a800b0166025c00b818f00120314036802b017e12bc066828504ae04540488bcb00fa05cc142800b031e028402788ca8057000400b80b3026a025c005818f0012031403682e50c8a08ac36f80cd050a045404c804708a6038c2e983c51d2e00ac278815500f9038e0e5817b0b82080204cc2850dbe2e1437e8705119605e40898098819b1bbc01240098016063c32288e5145e373c37b806d096208ac004818d14420a8c46440c585ca19142f0838f018a1afc5808e9c818b17841c781450de1025e0008135001602cc04b80bf002e0334072801f018a011c0d38285012204541e7807d00da11640f384f101c5031600b8001026a002c059809701ca1a5c0d382850122045412c807d0216035402c8221043602b405384030c3e21b468d80c503fe04440e640cd82da04d204bc1350016005c0c788850456039400486df012e011c13381a7050a02241de86f102d2215c036854d14aa181c22985c10d7219bc13640978dbe002c2ee8c290c72215c42c87f714aa298c60488cb02de05e41468109039e19bc293826d05720ca2004c00b031e00240958639026601b451785df071e2ef4066881b012e004a072c13502da002c4a240018042059c000409995020472000c13502c606a44c08285000202fc072811501aa024403e8459020102460d18c7e8003054400b8135035226040598175130a19140b189790dbe024430384530002055436982010a9a11c40c5819902f604a404c415582aa06dc0b241a9930a005c0a8816302ea02cc34b81f712e20a140d980bf095e095c0508f5f129e013c2fb81cb0afa06a413b41b3850a26140a880b312f22fac614885914c62a6c1d682cf02de05e4084837d05a9057e0af8a6315c2293c3228c8f0592280c3f28727072e06543818410800305d407e81ff000230740c586b08123054424480b312e20f042f081f7071e26040488e550b3d04560e381148357293c5708e7083430bd409a4171834601f2072c171031603920cfc017031d0676005820281ff008407f40d981b2080a0c7cedf11cd01ae056806a82ef007c1fb417585ea080a0b6c00b000623920b3ca3702b7030c0acc0450e71054604a8982828b21645708a6312fd04260b78150818b05bc0844097851a05e408e82b1018a06e404b41098526042202dc36300b5050e06182d880e71c5c03981670fd105062eb867518ea216c104413d8726040c0b0825b0551047e01b807b06dd02ce059897d00f62b7c454400f814e15ec09e800e823b05e4159411583520ac2050c11302de05e40ed82d501420ac204dc8571522218440a80b50135043e1458af480030004333410d8da21d6c39c40f7857e239a07ac19d06bd03c601085c481d30c94073c00b021d039605f81d281bb3ccc13580151e420e1c2e640d98ec21a5c095800b1305033e00b8024813306bc1b381a6800300043b08017004a01861388007806e001a026c1b1035601f2012c12d119a232415e88e4800f01ec1ba400188360004026800705d6021c13386ad074e0d9a003c025000e106c04c864901fa018204cc76100121b7404c8001004a001c01d804d083618ac27880d90ba60374030836709ca14141338135019e19bc35481e5038e09b40f7882715c2073c5de81a30a9a032a06ec7610012174c36e8001007618ac30e8619019d036646f82c112f9033e05181d281331d840008025000e00ec004841b09c6159c2b280610c920bac30c835b019e1ae436981430282150c15b83c503b20f9c5478098819f1d8400480010836009400384e300c20d6c175803b0b9e181c04cc6dd09c6149c31584f1013202fc051c6ff18ed026636e841b00c218ac278807905ba0b941a3897112f20a343ed89d902f1023e056840080f3282c378403b81e22612003c04d004a106c278800104e214a416e808f000e17d419b8369021a11640678087078601e4271856503ba00ec07080a2810f17c40e581e480f314a4012804d000e0da42fa845901320004067810d04e2023c16e841b09e21d841e1803b17d201e4269403b8ec2002404381c30075033e138811f12dd00ee41a88790bb600ea043c2710ec2002464681e50b9e17ec01d8879051e08644a18366800f09c410b808706e6063c0b6815b0ad2071c576854d03c60f0c02a800701ce) (ReplayFast.packedGroup 6 0x29c01f806e80670034403800b016618ec75c82d1032606b4053803f123620d2002c00515b50046007800101e224c473b82511d02002c059863b0d2e003400380010db61bc442f883105ae215c5488a550fee2164078889312da0bf403e801112f214b40638f1680230a1400080f112e225b4005800d0db61a5c0598489006a0c4417c83b30f960ee470085f7030e072c0708b4f1ebe090c13b400f801a01cc03c89c101ee0004006805d140226a445e800f063200444b481930065020633c8d9c80f3003400b82bf1dbd01ce000800d01e2261473b82bf04a101c60058001001a02cc31d86db15e206ac42c40538002003436d80b300161a5c00386f110be20c442c8ae10c7619d42c1803f0d42026434f404b8bee12bc1df811915060f94239804b0709010e2fb81cb08ee002c000800d0d2e001c36d831314ae13240298a0503d21bc41da85010ad6215a019c001001619d40068697000e1b6c37780b30c761c2c190831719e206e412383148023002c000800d0d2e001c059863b0e563a4c12582531036207c52a8a91108a3a345aa829f086e0fba007c8530052010a006c051000200640a8800b0166003c37f800d145e160c2e886e3011e29545488a6d1d1a32a467d831101f604bc341814905ba004c77883f1017206541298010801b0084007800b016600cc00681828067002c000800f0dfe1c940288087016618ec4d98147030a21a452a8a91006624dc1428035062232a451740338166002c31d8001001e1bfc0c28873102a21bc3f888691522021c4c4889d00a200640a886e7011a2e4405a803311a63604647807100262e240c985a517fe157469a83971c260c9c03986c70f2d01ce0f681f1084501c600580b30c76000437f818510e620546c086e710d22a443d782e3012100ce07580830155003e0288033042a02cc0058051006628bc1ce818300e2341c0078a0080e300cc043800f138100ce0288a2f000200640a8808700a200cc0058aaf00e2360c040880701d901c64e08807015e030441a40338002014400c8151010e060c03889c100660c0440386f5126e32ec00286f7035a075c03c84d080e3002c028843b145e02cc005863b01160002019c051000200640a88087138226244d98a2f0066004c0398148801f000400c815100161a5c01b80c303f6050c4f687390e260d945e8800e806702cc005800106420c5c01980708133167c0cb8253073101c6059800b0ba2160c13d80010e161b9c31d8cbd062e01c443d887f03761fac41580a4811f02cc00585d1000219d431d881b108221a40474091966a0c8413d852b0209023e74a8a93166d023600086e710e220c4437881f10d22a4452a800b0dfe02cc31d86750b06174474a8cfb037a1a8434f820d0119003e20f800e810f373c028c001003200b60a8801580f60142005c047002a01841018761000202f40168099011e024436d80b30c8a002c4b885e1018a04b40c98285039617043698086811f024405986450162080a016c203011e000430380c901a20a145c981cb069a170409083db0059034604c876101d60092064c0150132023c06980d10191034e00581ff01fa3074175812c81a3005404c800b011e181c06a825f0392331c0f240c9802a0244392800101321d8405e800b011e114c36d85770a4e03241428b9303960c440908c2d16660eb2064c47700021d8405e80eb057e0fda047c099000202cc005889312da1d8405e80910db61bfc32285830ba607e401f86f101460b741028195032e215c42c84f709fe023c20881811e3624c204cc01500c20262062c38f0f861bc2058c0b30ba6000436d84770b8a25c406986f08123011c00a800101e201841034015802a011a03ccbc5106901d640383d6805b041c0f94015805a01ec00a8021074100b610180158002005437f80b30c8a024436d8e75030a173c2e985e110d22a44016807b0db6005c05380ad007a0afc093816b12f620d201ec44310d900b600084770b8a1bbc4b8817d002e029c144811900de009200ac0d1000202c400a802d08860c7a00ac015003f01340584015812202cc2e980010db6160c0cf86f110ae2954536885900fa2b84527885f016200540c982d1057e01e200accf91a1e02b405385d30b0601ec01f83e100ea18ac39b80c90e7a07d410f87e90e26045c647847d1346005436284110d9200f400f8864816300040788985008b011476540998002005c1284091808e000400c878300f61d84028408f8cf61dfa03ec4f90c8e02c203cc94b03f6049a036ca290ec22892000c0490001014656f8cec809b01ec251404980f6012413788fb009a040c1b7404980f60db41ba81610099009e053808e803f06ec0bf4001800201440228099002e233400f8049016601b415f8027126101b62ee863b0dde160c63a885915c216840c98cbb0049014600b8001009f008409a800b1dbd007e0008151002e011456f806a8003012400080b3009e01e4023807d002e03fc32282bd00da008409a83f7001613ec142801f1d2e04542e9834d0afa01440b8406d804204d4062806c80fb01e4023804f009200040598017004226144668645026a13ec06c872f10de1fc440f8a8b057e24c414281150122174c4d3834d039625c402885c100f902464668135057e24c414284fb017e30ac5018a3112f2064c4b880910a99))) (q (q (ReplayFast.packedGroup 6 0x16e7518040803f01ec00f800b1975007e03d8007001600c401186d5003d012e053801b015a0e1a020ca2f002e012c14281cb00b6010466a406f850a01ec011403380b2048c0198a4880d301640ad405180d605f2026c0ad1149012e02580510049012e025804d0016007c018c07b00462b7c145803107010146026802100960144054800b038a007c05b83808023004402340018b86000202fc1390001015e02b80008007000c14e405d83fa000202dc15d000101660ef800080ab109c0004053827e0002028c4bb000101362f5800080971634000404389ce0002020c899000100fe1d78000807b266c00040339cba0002018c877000100b66ef80008057371c0004023979a000200fc5ad000100762d8800080371644000401984720002008c5fb0001003e2ff8000801706bc00040078c020002002c971129e24944c040038b36000600082030006001400840038042001c000893d0002000c0758574800f008400340038b8e0006000800308ee1714002800b001e0bb44c2400f800a351409e800b801e002c00182bf0415003e01580030f0d002e23b80068007000437f8477000602cc003800b0db61eda001c00500060144010800f026a001413180371a8a0dd2007c001001e001401085c505e9003e0028037001e0864023400f802e00dc002800f0002006437f801d016618e42ee86970db600842e2815301462e1442b885909e213dc27f8ae100360b9c16280050216098c0d380db014e17d419b8059012e073200ec0050216018c15f8edc803702cc153800500021ecc3da879907d616143168d5f0ce61e5c00d813a8033001400f800f818604341cf400d80320542005c00d09f6001c00086db0166079c003800d001e005c0238005001600740088936803b00140a78607003a008c4bd8d45024d008e27d80010dfe1b6c05985830ba639d4378862b0c66190c42b885910c22954527881514da34dc04d866d052a19bc33e86b5193e10cc0a5401d919200460d383448017002c15f88d28017011c15f86070002017414d8005029e236c6a281a706f200747208011007a0724239809f0015004600086ff0db6001405985d3112a008c73a400f801a13ec0038001008e1b6c05981e7000a069c00085c515a6003c12884fb0dfe1b6c0598971057e24c41de80890a9a02fc7b980770c560b7413a821d0c4a07ba007c4fb00021b6c00280a1016500360238031000e00042e2804700021b6c00280b315a600441e38af110b2005c007802d001a35140d3862b063e02b4110821d0312016402a8376805b000436d80b315e22164002835703a900460028047001e00444e086071a8a069c1bc801d021e0a62008c0050081003e0028ad3008e26143ad8357034e088402d8d1d02361cea006c1ab0165002e1e781371819001e0028003000217140164005804200440078001000a002c0068697000e1b6c059863b124a1bc442c805f090e256a007c021002e0044006800f13662364019819b0bb100ce007800100161a5c059863b001a001c002803300a5003e000800b0d2e02cc31d800d000e001401986ff0db6003c4698b8500f600dc171804b12aa12ac15f8936801f003401f82dd006e012c0cd8063057e003400280010db6002c34b8007007e0b74171803700961bc442c885f1062010c527885715221bfc44288cb050e003c46d804d02620daa026c31107f60be43a4807f0615003e000800d0db6002c34b80070de201a4007404b8002001437f800b001a023c5488ca906220dac1238140807f000400286ff0016003436d8b85016500ce37f86db1cea060a008c011004200140058001026a17140fb4011802e008400080050dfe1c94005800d0d2e1b6c05985c502a625c442c8b8515c20d1c00880cd0afa061c0e583410096334a008c001000a1bfc00686db0166002c5c2808502810016002801100e21112008c011001600040068697000e1b6c01986f110b20c04002800d0166002c31d8697100e017c0c182b50a1e1cf42d583648067004400680b3001618ec00280010db62bc442c805f100e1a5c003843b10be20c434f866f007e01bc03a80af009a03bc01980f3039602742d5871301b901be00680b3001618ec00280010db62bc442c805f007e0534026803305a216a40c3404d857e0032021c00b0002003434b8007010202ca01fc85f10622164570885714aa002c000800d0d2e001c059863b04c1004600080f1000a01c4740400580860044002804d1382252c0cd84450166160c000800b0cea003434b80070c76054c42b885910be00fc52a8ae110620654746859f0d421a7c6ce81bf072a094c3f3404d8022010c002830105f63ae2021c00d002e00d615f818e8023001400080f112e200444988035050a0004006800b0d2e02cc0a9885710b22b84021857d03963354025c5f70b922d3c2c9824303c1010e52a8285000203c44c2800b0d2e003400386db016618ec33a8e9304da3c6c10781d0806b00040788931050a2614005800d0d2e001c36d8e2f017602dc0e880a9026a217402181c30de2083c42b4011801a1bbc14d80ce801f216457088571522002c000800d0d2e001c36d80b30c76169c2d08a41071216040254005800203c4002804d130900160078005002100ce40380d712790016059800b0c760034403800500663ae414282d10326) (ReplayFast.packedGroup 4 0x8409a800d008a024a006c001008200342eb86e30de2216453188571522224c33a86ff00e2050403281571536266403982530a6a0afc19540158002008407481a08027000402986970022002c1288003025a0a1465d800f80a2044c00d81c301ea0dec0c8400380960062000c06f0092005c0318015001e00040168033145100060208015003e017c009800100b621fc4188e0f0c56000c02c8a4880070104000800f002a007c707862b001628a400180310039007e00f802d137d005600a8041001e252c1808933003e24dc00085d70dc6017c01586f1125e1b543e2885710c2217c385802915221f5c40a88310ee200fc01783110d0500560078034800300040078023002a01b402a80468047251c02a894a802b003c023805501ed003e007801500c6008c0134015805a0052011c041006e01ec01e80b9009a008a01ec04100f61bfc3b8831101b5009e0078061008d0006054800b003e004405b8001017600f2007c0410dfe1b8c00f807b014e2b7c0058299004202b401386d500863b541fa838107fe003c02b878480cb010431f86ff0dba05043b883050146092c129812f09ae0f640d2402f80821b8c33a820d0876383c01786a500ca1904318825307de0fb464f812517f101ce0208223044a03e2038c0410bae1b8c37f863f1ce9)) (q (ReplayFast.packedGroup 2 0x1040008003012a260c466812d050a00340098135002a002c14c800f022a1a5c36e806900a2044c4c281c300ba001200ac00b02160a62007c001008202544c182dd0bae1b740338b60800700044668981025a0044000800b050a0a64029800f0005004e0008e7e801b000412882110002004c023801504a2) (q (ReplayFast.packedGroup 1 0x8400286ef004a00341428115001632ec001804f00760b0436e806b02262bf45f581c3119600e4731800700222494065400580021bbc00480248007) (ReplayFast.packedGroup 0 0x170006000401080e7005a2392000c0410002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478461 : (runProg 6 (evenMask 217) (s2478461,get4 s2478461 0) p2478461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  intro h14 h28 h44 h58 h64 h74 h84 h90 h122 h123 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3724,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1076,Z4145,Z1076,Z1076⟩,(R u101 Z1899 101),(R u84 Z2689 84)⟩,⟨⟨(R u7 Z341 7),Z3885,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1253 57),(R (R (R Z2143 u10 10) u44 44) u58 58),Z2830⟩,⟨⟨(R Z597 u92 92),(R Z3973 u14 14),(R Z597 u92 92),(R Z597 u92 92)⟩,(R u90 Z1539 90),(R Z2353 u14 14),(R u57 Z3110 57)⟩,⟨⟨(R u65 Z840 65),Z4075,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u101 (R u65 Z1692 65) 101),Z2488,Z3386⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3780,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1128,Z4161,Z1128,Z1128⟩,Z1958,(R u101 Z2738 101)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3918,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R u28 Z1347 28),(R Z2217 u123 123),(R Z2881 u64 64)⟩,⟨⟨Z702,Z4010,Z702,Z702⟩,Z1566,Z2378,(R u121 Z3150 121)⟩,⟨⟨(R u90 Z895 90),Z4094,(R u90 Z895 90),(R u90 Z895 90)⟩,Z1751,(R Z2563 u58 58),Z3505⟩⟩,⟨⟨⟨Z159,Z3826,Z159,Z159⟩,(R u71 Z1174 71),Z2031,Z2769⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z3937,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,(R u28 Z1413 28),Z2263,(R u57 Z2921 57)⟩,⟨⟨(R u71 Z749 71),Z4043,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1591,Z2414,Z3225⟩,⟨⟨(R Z940 u20 20),Z4112,(R Z940 u20 20),(R Z940 u20 20)⟩,Z1813,Z2627,Z3619⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3863,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1217,(R u57 Z2070 57),Z2798⟩,⟨⟨Z535,Z3955,Z535,Z535⟩,Z1504,(R u37 Z2290 37),(R u57 Z3003 57)⟩,⟨⟨Z798,Z4059,Z798,Z798⟩,(R u28 Z1618 28),(R (R Z2460 u44 44) u64 64),Z3322⟩,⟨⟨(R u84 Z1009 84),Z4129,(R u84 Z1009 84),(R u84 Z1009 84)⟩,Z1866,Z2661,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1087,Z4149,Z1087,Z1087⟩,(R u37 Z1906 37),(R u84 Z2693 84)⟩,⟨⟨(R u71 Z362 71),(R Z3897 u14 14),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u121 (R u90 Z1270 90) 121),Z2170,Z2839⟩,⟨⟨Z635,(R Z3977 u14 14),Z635,Z635⟩,(R u90 Z1543 90),Z2359,(R u57 Z3117 57)⟩,⟨⟨(R u65 Z849 65),Z4079,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1712,(R u57 Z2499 57),Z3425⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3787,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u7 Z1145 7),Z4165,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u37 (R u7 Z1974 7) 37),(R u101 Z2746 101)⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z3922,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,Z1378,(R Z2222 u123 123),Z2886⟩,⟨⟨(R u7 Z720 7),Z4014,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1572,Z2383,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u84 Z902 84),Z4099,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1758,(R Z2588 u122 122),Z3575⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3830,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1184,Z2048,Z2780⟩,⟨⟨Z503,Z3943,Z503,Z503⟩,Z1469,Z2267,(R u57 Z2928 57)⟩,⟨⟨Z768,Z4047,Z768,Z768⟩,Z1597,Z2424,(R Z3234 u64 64)⟩,⟨⟨(R u84 Z950 84),Z4116,(R u84 Z950 84),(R u84 Z950 84)⟩,Z1819,(R Z2644 u123 123),Z3644⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3873,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1222,(R u57 Z2083 57),Z2802⟩,⟨⟨Z543,Z3959,Z543,Z543⟩,(R u90 Z1527 90),(R u101 Z2313 101),(R u57 Z3013 57)⟩,⟨⟨Z802,Z4063,Z802,Z802⟩,Z1635,Z2465,Z3328⟩,⟨⟨(R (R u84 Z1021 84) u92 92),Z4133,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,Z1870,Z2676,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3760,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1103,Z4153,Z1103,Z1103⟩,(R u101 Z1932 101),(R u37 Z2714 37)⟩,⟨⟨(R u71 Z368 71),Z3908,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 Z1277 121),(R Z2195 u44 44),Z2855⟩,⟨⟨(R Z651 u69 69),Z4001,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1553,Z2368,(R u121 Z3132 121)⟩,⟨⟨Z859,Z4084,Z859,Z859⟩,Z1727,(R u121 Z2523 121),Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3803,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1158 71),(R u101 (R u71 Z2000 71) 101),Z2757⟩,⟨⟨(R u74 Z477 74),Z3927,(R u74 Z477 74),(R u74 Z477 74)⟩,(R (R Z1389 u92 92) u123 123),Z2255,(R Z2906 u128 128)⟩,⟨⟨(R u71 Z733 71),Z4035,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1582,Z2392,Z3192⟩,⟨⟨(R u84 Z906 84),Z4104,(R u84 Z906 84),(R u84 Z906 84)⟩,Z1762,(R Z2593 u122 122),Z3596⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3837,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1197,Z2053,Z2788⟩,⟨⟨Z515,Z3947,Z515,Z515⟩,Z1475,Z2271,(R u121 Z2941 121)⟩,⟨⟨(R Z779 u14 14),Z4051,(R Z779 u14 14),(R Z779 u14 14)⟩,Z1604,Z2434,(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z969,Z4121,Z969,Z969⟩,(R Z1839 u44 44),Z2648,Z3653⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3877,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u84 Z1226 84),(R u121 Z2102 121),Z2807⟩,⟨⟨(R (R Z568 u10 10) u44 44),(R Z3965 u14 14),(R (R Z568 u10 10) u44 44),(R (R Z568 u10 10) u44 44)⟩,(R u90 Z1531 90),Z2329,(R (R (R Z3073 u44 44) u58 58) u64 64)⟩,⟨⟨Z806,Z4067,Z806,Z806⟩,(R Z1656 u128 128),Z2474,Z3339⟩,⟨⟨Z1030,Z4137,Z1030,Z1030⟩,(R u37 (R Z1888 u5 5) 37),(R u84 Z2680 84),Z3710⟩⟩⟩,⟨⟨⟨⟨Z35,Z3764,Z35,Z35⟩,⟨Z1120,Z4157,Z1120,Z1120⟩,(R u101 Z1937 101),(R u101 Z2729 101)⟩,⟨⟨Z387,Z3913,Z387,Z387⟩,(R (R (R u90 Z1336 90) u92 92) u122 122),Z2203,Z2862⟩,⟨⟨(R u74 Z695 74),Z4006,(R u74 Z695 74),(R u74 Z695 74)⟩,Z1557,Z2372,(R u121 Z3142 121)⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z4088,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,Z1734,Z2537,Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3821,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1167 71),Z2026,Z2764⟩,⟨⟨(R u74 Z481 74),Z3933,(R u74 Z481 74),(R u74 Z481 74)⟩,(R Z1393 u123 123),Z2259,(R Z2910 u128 128)⟩,⟨⟨(R u71 Z742 71),Z4039,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1586,Z2406,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z917,Z4108,Z917,Z917⟩,Z1787,Z2616,Z3613⟩⟩,⟨⟨⟨Z287,Z3859,Z287,Z287⟩,(R u84 Z1209 84),Z2057,Z2794⟩,⟨⟨Z525,Z3951,Z525,Z525⟩,Z1497,(R u37 Z2281 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z791,Z4055,Z791,Z791⟩,Z1609,Z2450,(R Z3263 u123 123)⟩,⟨⟨(R u84 Z1002 84),Z4125,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1852,Z2653,Z3661⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3881,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1235,Z2122,Z2815⟩,⟨⟨Z577,(R Z3969 u14 14),Z577,Z577⟩,Z1535,Z2340,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u1 Z817 1),Z4071,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2484 u128 128),Z3359⟩,⟨⟨Z1056,Z4141,Z1056,Z1056⟩,(R u101 Z1892 101),Z2684,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3743,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1077,Z4146,Z1077,Z1077⟩,(R u101 Z1901 101),Z2690⟩,⟨⟨(R u7 Z343 7),Z3886,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 Z1254 57),(R u74 Z2152 74),Z2833⟩,⟨⟨Z618,(R Z3974 u14 14),Z618,Z618⟩,Z1540,(R Z2354 u14 14),(R u57 Z3111 57)⟩,⟨⟨(R u65 Z843 65),Z4076,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u101 (R u65 Z1698 65) 101),(R u57 Z2490 57),Z3388⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3782,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u7 Z1135 7),Z4162,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u37 (R u7 Z1962 7) 37),(R u101 Z2740 101)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z3919,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R u28 Z1349 28),(R Z2219 u123 123),(R Z2883 u64 64)⟩,⟨⟨Z705,Z4011,Z705,Z705⟩,Z1568,Z2380,Z3155⟩,⟨⟨Z897,Z4096,Z897,Z897⟩,Z1752,(R Z2565 u58 58),Z3506⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3827,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u71 Z1175 71),Z2033,Z2770⟩,⟨⟨(R u74 Z488 74),Z3938,(R u74 Z488 74),(R u74 Z488 74)⟩,(R u28 (R (R Z1418 u20 20) u26 26) 28),Z2264,(R u57 Z2923 57)⟩,⟨⟨(R u71 Z751 71),Z4044,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1592,Z2415,Z3231⟩,⟨⟨(R u84 Z945 84),Z4113,(R u84 Z945 84),(R u84 Z945 84)⟩,Z1814,Z2630,Z3620⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3864,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u84 Z1219 84),(R u57 Z2074 57),Z2799⟩,⟨⟨Z538,Z3956,Z538,Z538⟩,Z1509,(R u101 Z2304 101),(R u57 Z3010 57)⟩,⟨⟨Z799,Z4060,Z799,Z799⟩,(R u28 Z1623 28),(R (R Z2461 u44 44) u64 64),Z3324⟩,⟨⟨(R (R u84 Z1017 84) u92 92),Z4130,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,Z1867,Z2664,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3757,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1089,Z4150,Z1089,Z1089⟩,(R u37 Z1907 37),Z2694⟩,⟨⟨(R u71 Z365 71),(R Z3898 u14 14),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u121 (R u90 Z1271 90) 121),(R Z2191 u44 44),Z2841⟩,⟨⟨Z644,(R Z3978 u14 14),Z644,Z644⟩,(R u90 Z1544 90),Z2361,(R u57 Z3118 57)⟩,⟨⟨(R u65 Z853 65),Z4080,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1723,(R u57 Z2503 57),Z3427⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3789,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1146 7),Z4166,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u101 (R u71 Z1988 71) 101),Z2753⟩,⟨⟨(R u74 Z470 74),Z3923,(R u74 Z470 74),(R u74 Z470 74)⟩,Z1381,Z2252,Z2888⟩,⟨⟨(R u7 Z722 7),Z4015,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1574,Z2385,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u84 Z903 84),Z4100,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1759,(R Z2589 u122 122),Z3578⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3831,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1186,Z2049,Z2781⟩,⟨⟨Z509,Z3944,Z509,Z509⟩,Z1470,Z2268,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z776,Z4048,Z776,Z776⟩,Z1598,Z2427,(R Z3235 u64 64)⟩,⟨⟨(R u84 Z952 84),Z4117,(R u84 Z952 84),(R u84 Z952 84)⟩,Z1824,(R Z2645 u123 123),Z3645⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3874,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1223,Z2086,Z2804⟩,⟨⟨Z546,(R Z3961 u14 14),Z546,Z546⟩,Z1528,(R u101 Z2316 101),(R u57 Z3014 57)⟩,⟨⟨Z803,Z4064,Z803,Z803⟩,(R Z1653 u92 92),Z2466,Z3331⟩,⟨⟨(R (R u84 Z1022 84) u92 92),Z4134,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,(R u37 Z1873 37),(R u84 Z2677 84),Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3761,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1109,Z4154,Z1109,Z1109⟩,(R u101 Z1933 101),(R u37 Z2716 37)⟩,⟨⟨(R u71 Z369 71),Z3909,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u121 Z1279 121),Z2197,Z2856⟩,⟨⟨Z681,Z4002,Z681,Z681⟩,Z1554,Z2369,(R u121 Z3136 121)⟩,⟨⟨Z864,Z4085,Z864,Z864⟩,Z1728,(R u121 Z2525 121),Z3446⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3805,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1161 71),Z2011,Z2758⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z3928,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,(R (R Z1390 u92 92) u123 123),Z2256,(R Z2907 u128 128)⟩,⟨⟨(R u71 Z736 71),Z4036,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1583,Z2394,Z3193⟩,⟨⟨(R u90 Z907 90),Z4105,(R u90 Z907 90),(R u90 Z907 90)⟩,Z1763,Z2594,Z3601⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3840,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1198,Z2054,Z2790⟩,⟨⟨Z519,Z3948,Z519,Z519⟩,Z1494,Z2273,(R u121 Z2942 121)⟩,⟨⟨Z787,Z4052,Z787,Z787⟩,Z1605,Z2435,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R u84 Z997 84),Z4122,(R u84 Z997 84),(R u84 Z997 84)⟩,(R Z1842 u44 44),Z2649,Z3654⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3878,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u84 Z1227 84),(R u121 Z2106 121),Z2808⟩,⟨⟨(R u74 Z573 74),(R Z3966 u14 14),(R u74 Z573 74),(R u74 Z573 74)⟩,(R u90 Z1532 90),Z2330,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z807,Z4068,Z807,Z807⟩,(R (R Z1657 u92 92) u128 128),Z2479,Z3351⟩,⟨⟨Z1032,Z4138,Z1032,Z1032⟩,(R u101 Z1889 101),Z2681,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3775,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1123,Z4158,Z1123,Z1123⟩,(R u101 Z1939 101),(R u101 Z2732 101)⟩,⟨⟨(R u1 Z398 1),Z3914,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1341,Z2205,Z2869⟩,⟨⟨(R u74 Z696 74),Z4007,(R u74 Z696 74),(R u74 Z696 74)⟩,Z1560,Z2374,(R u121 Z3143 121)⟩,⟨⟨(R u84 Z891 84),Z4090,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1735,Z2541,Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3823,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1169 71),Z2028,Z2766⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z3934,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,(R u28 Z1400 28),Z2260,(R Z2911 u128 128)⟩,⟨⟨(R u71 Z745 71),Z4040,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1588,Z2408,(R Z3209 u122 122)⟩,⟨⟨Z932,Z4109,Z932,Z932⟩,Z1788,Z2618,Z3614⟩⟩,⟨⟨⟨Z293,Z3860,Z293,Z293⟩,Z1210,Z2058,Z2795⟩,⟨⟨Z526,Z3952,Z526,Z526⟩,Z1498,(R u37 Z2284 37),(R u57 Z3000 57)⟩,⟨⟨Z794,Z4056,Z794,Z794⟩,(R u28 Z1611 28),(R (R Z2456 u44 44) u64 64),Z3318⟩,⟨⟨(R u84 Z1003 84),Z4126,(R u84 Z1003 84),(R u84 Z1003 84)⟩,Z1853,Z2655,Z3663⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3882,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u57 Z1248 57),(R (R Z2138 u44 44) u58 58),Z2817⟩,⟨⟨Z579,(R Z3970 u14 14),Z579,Z579⟩,Z1536,Z2341,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R u1 Z823 1),Z4072,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2485 u128 128),Z3382⟩,⟨⟨(R Z1072 u69 69),Z4142,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u101 Z1895 101),(R u84 Z2686 84),Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3746,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1081,Z4147,Z1081,Z1081⟩,(R u101 (R Z1904 u69 69) 101),(R u84 Z2691 84)⟩,⟨⟨(R u7 Z344 7),Z3895,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u121 (R u90 Z1265 90) 121),(R u74 Z2156 74),Z2834⟩,⟨⟨(R (R Z621 u5 5) u14 14),(R Z3975 u14 14),(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,Z1541,Z2356,(R u57 Z3112 57)⟩,⟨⟨(R u65 Z845 65),Z4077,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u101 (R u65 Z1703 65) 101),(R u57 Z2493 57),Z3390⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3784,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1137 7),Z4163,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u37 (R u7 Z1971 7) 37),(R u101 Z2742 101)⟩,⟨⟨(R u65 Z424 65),Z3920,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1355,(R Z2220 u123 123),(R Z2884 u64 64)⟩,⟨⟨(R u7 Z713 7),Z4012,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1569,Z2381,Z3158⟩,⟨⟨(R u90 Z899 90),Z4097,(R u90 Z899 90),(R u90 Z899 90)⟩,Z1754,(R Z2566 u58 58),Z3550⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3828,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1177,Z2034,Z2771⟩,⟨⟨Z493,(R Z3939 u14 14),Z493,Z493⟩,Z1447,Z2265,(R u57 Z2924 57)⟩,⟨⟨Z754,Z4045,Z754,Z754⟩,Z1594,Z2418,(R Z3232 u64 64)⟩,⟨⟨(R u84 Z947 84),Z4114,(R u84 Z947 84),(R u84 Z947 84)⟩,Z1817,(R Z2641 u123 123),Z3632⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3866,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u84 Z1220 84),(R u57 Z2076 57),Z2800⟩,⟨⟨Z540,Z3957,Z540,Z540⟩,Z1515,(R u101 Z2310 101),(R u57 Z3011 57)⟩,⟨⟨Z800,Z4061,Z800,Z800⟩,(R Z1630 u64 64),Z2462,Z3325⟩,⟨⟨(R (R u84 Z1018 84) u92 92),Z4131,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,Z1868,Z2674,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1091,Z4151,Z1091,Z1091⟩,(R u37 Z1908 37),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z366 71),Z3902,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u121 Z1274 121),(R Z2193 u44 44),Z2843⟩,⟨⟨(R Z646 u69 69),(R Z3979 u14 14),(R Z646 u69 69),(R Z646 u69 69)⟩,(R u90 Z1545 90),Z2365,(R u57 Z3123 57)⟩,⟨⟨(R u65 Z854 65),Z4082,(R u65 Z854 65),(R u65 Z854 65)⟩,Z1724,(R u121 Z2516 121),Z3433⟩⟩,⟨⟨⟨Z88,Z3791,Z88,Z88⟩,⟨(R u7 Z1148 7),Z4167,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u101 (R u71 Z1997 71) 101),Z2754⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z3924,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,Z1384,Z2253,Z2889⟩,⟨⟨(R u7 Z723 7),Z4016,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1580,Z2388,(R Z3183 u58 58)⟩,⟨⟨(R u90 (R u84 Z904 84) 90),Z4102,(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,Z1760,(R Z2591 u122 122),Z3582⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3833,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1191,Z2051,Z2783⟩,⟨⟨Z512,Z3945,Z512,Z512⟩,Z1472,Z2269,(R u121 Z2939 121)⟩,⟨⟨Z777,Z4049,Z777,Z777⟩,Z1600,Z2430,(R Z3236 u64 64)⟩,⟨⟨Z958,Z4119,Z958,Z958⟩,Z1830,(R Z2646 u123 123),Z3651⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3875,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1224,(R u121 Z2093 121),Z2805⟩,⟨⟨(R u28 Z552 28),(R Z3963 u14 14),(R u28 Z552 28),(R u28 Z552 28)⟩,Z1529,(R u101 Z2317 101),(R u57 Z3015 57)⟩,⟨⟨Z804,Z4065,Z804,Z804⟩,(R (R Z1654 u92 92) u128 128),Z2468,Z3333⟩,⟨⟨Z1027,Z4135,Z1027,Z1027⟩,(R u37 Z1879 37),Z2678,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3762,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1111,Z4155,Z1111,Z1111⟩,(R u101 Z1934 101),(R u37 Z2719 37)⟩,⟨⟨(R u71 Z370 71),Z3910,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 Z1280 121),Z2200,Z2858⟩,⟨⟨(R u74 Z685 74),Z4004,(R u74 Z685 74),(R u74 Z685 74)⟩,Z1555,Z2370,(R u121 Z3137 121)⟩,⟨⟨Z871,Z4086,Z871,Z871⟩,Z1729,(R u121 Z2529 121),Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3806,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1163 71),Z2023,Z2760⟩,⟨⟨(R u74 Z479 74),Z3930,(R u74 Z479 74),(R u74 Z479 74)⟩,(R (R Z1391 u92 92) u123 123),Z2257,Z2908⟩,⟨⟨(R u71 Z739 71),Z4037,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1584,Z2401,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u90 Z908 90),Z4106,(R u90 Z908 90),(R u90 Z908 90)⟩,Z1765,Z2597,Z3602⟩⟩,⟨⟨⟨Z189,Z3854,Z189,Z189⟩,Z1202,Z2055,Z2792⟩,⟨⟨Z522,Z3949,Z522,Z522⟩,Z1495,Z2275,(R u121 Z2943 121)⟩,⟨⟨Z788,Z4053,Z788,Z788⟩,Z1606,Z2439,(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R u84 Z999 84),Z4123,(R u84 Z999 84),(R u84 Z999 84)⟩,(R Z1843 u44 44),Z2650,Z3656⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3879,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1228,Z2112,Z2811⟩,⟨⟨(R u74 Z574 74),(R Z3967 u14 14),(R u74 Z574 74),(R u74 Z574 74)⟩,(R u90 Z1533 90),Z2332,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z810,Z4069,Z810,Z810⟩,(R (R Z1658 u92 92) u128 128),(R Z2482 u128 128),Z3352⟩,⟨⟨Z1050,Z4139,Z1050,Z1050⟩,(R u101 Z1890 101),(R u84 Z2682 84),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3776,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1124,Z4159,Z1124,Z1124⟩,(R u101 Z1940 101),(R u101 Z2734 101)⟩,⟨⟨(R u1 Z405 1),Z3915,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u28 Z1344 28),Z2211,Z2875⟩,⟨⟨(R u74 Z697 74),Z4008,(R u74 Z697 74),(R u74 Z697 74)⟩,Z1562,Z2375,(R u121 Z3144 121)⟩,⟨⟨(R u90 (R u84 Z892 84) 90),Z4091,(R u90 (R u84 Z892 84) 90),(R u90 (R u84 Z892 84) 90)⟩,Z1749,Z2557,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3824,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1171 71),Z2029,Z2767⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z3935,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,(R u28 Z1401 28),Z2261,(R u57 Z2919 57)⟩,⟨⟨(R u71 Z746 71),Z4041,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1589,Z2409,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨Z935,Z4110,Z935,Z935⟩,Z1791,Z2619,Z3615⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3861,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u84 Z1213 84),Z2064,Z2796⟩,⟨⟨Z529,Z3953,Z529,Z529⟩,Z1500,(R u37 Z2285 37),(R u57 Z3001 57)⟩,⟨⟨Z796,Z4057,Z796,Z796⟩,(R u28 Z1612 28),(R Z2457 u44 44),Z3319⟩,⟨⟨(R u84 Z1006 84),Z4127,(R u84 Z1006 84),(R u84 Z1006 84)⟩,Z1861,Z2658,Z3665⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z3883,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1250 57),(R (R (R Z2140 u10 10) u44 44) u58 58),Z2824⟩,⟨⟨Z581,(R Z3971 u14 14),Z581,Z581⟩,(R u90 Z1537 90),Z2343,Z3105⟩,⟨⟨(R u1 Z825 1),Z4073,(R u1 Z825 1),(R u1 Z825 1)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2486 u128 128),Z3384⟩,⟨⟨(R Z1073 u69 69),Z4143,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u101 Z1896 101),Z2687,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3752,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1083,Z4148,Z1083,Z1083⟩,Z1905,(R u84 Z2692 84)⟩,⟨⟨(R u71 Z361 71),Z3896,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u121 (R u90 Z1268 90) 121),(R Z2164 u122 122),Z2837⟩,⟨⟨Z631,(R Z3976 u14 14),Z631,Z631⟩,Z1542,Z2358,(R u57 Z3116 57)⟩,⟨⟨(R u65 Z847 65),Z4078,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u101 (R u65 Z1704 65) 101),(R u57 Z2497 57),Z3424⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3786,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u7 Z1139 7),Z4164,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u37 (R u7 Z1973 7) 37),(R u101 Z2745 101)⟩,⟨⟨(R u74 Z467 74),Z3921,(R u74 Z467 74),(R u74 Z467 74)⟩,Z1367,(R Z2221 u123 123),(R Z2885 u64 64)⟩,⟨⟨(R u7 Z714 7),Z4013,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1571,Z2382,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u90 (R u84 Z901 84) 90),Z4098,(R u90 (R u84 Z901 84) 90),(R u90 (R u84 Z901 84) 90)⟩,Z1755,(R Z2567 u58 58),Z3572⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3829,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1182,Z2035,Z2772⟩,⟨⟨Z500,Z3941,Z500,Z500⟩,Z1448,Z2266,(R u57 Z2926 57)⟩,⟨⟨Z758,Z4046,Z758,Z758⟩,Z1595,Z2420,(R Z3233 u64 64)⟩,⟨⟨(R u84 Z948 84),Z4115,(R u84 Z948 84),(R u84 Z948 84)⟩,Z1818,(R Z2642 u123 123),Z3635⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3868,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u84 Z1221 84),(R u57 Z2080 57),Z2801⟩,⟨⟨Z541,Z3958,Z541,Z541⟩,(R (R Z1521 u14 14) u26 26),(R u101 Z2311 101),(R u57 Z3012 57)⟩,⟨⟨Z801,Z4062,Z801,Z801⟩,Z1634,Z2463,Z3327⟩,⟨⟨(R (R u84 Z1020 84) u92 92),Z4132,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,Z1869,Z2675,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1094,Z4152,Z1094,Z1094⟩,(R u37 Z1910 37),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z367 71),Z3906,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 Z1276 121),(R Z2194 u44 44),Z2850⟩,⟨⟨(R Z647 u69 69),Z4000,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1550,Z2367,(R u57 Z3124 57)⟩,⟨⟨(R u65 Z856 65),Z4083,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1726,(R u121 Z2519 121),Z3439⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3801,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1149 7),(R u101 (R u71 Z1999 71) 101),Z2755⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z3926,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,(R Z1388 u92 92),Z2254,Z2897⟩,⟨⟨(R u7 Z725 7),Z4034,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1581,Z2389,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u90 (R u84 Z905 84) 90),Z4103,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,Z1761,(R Z2592 u122 122),Z3589⟩⟩,⟨⟨⟨Z185,Z3835,Z185,Z185⟩,Z1196,Z2052,Z2784⟩,⟨⟨Z514,Z3946,Z514,Z514⟩,Z1473,Z2270,(R u121 Z2940 121)⟩,⟨⟨Z778,Z4050,Z778,Z778⟩,Z1603,Z2432,Z3252⟩,⟨⟨Z961,Z4120,Z961,Z961⟩,Z1831,Z2647,Z3652⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3876,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u84 Z1225 84),(R u121 Z2096 121),Z2806⟩,⟨⟨(R u28 Z563 28),(R Z3964 u14 14),(R u28 Z563 28),(R u28 Z563 28)⟩,Z1530,Z2325,Z3052⟩,⟨⟨Z805,Z4066,Z805,Z805⟩,(R (R Z1655 u92 92) u128 128),Z2472,Z3337⟩,⟨⟨Z1028,Z4136,Z1028,Z1028⟩,(R u37 Z1880 37),Z2679,Z3708⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3763,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1119,Z4156,Z1119,Z1119⟩,(R u101 Z1936 101),Z2722⟩,⟨⟨Z386,Z3912,Z386,Z386⟩,(R u90 (R u74 Z1331 74) 90),Z2201,Z2859⟩,⟨⟨(R u74 Z691 74),Z4005,(R u74 Z691 74),(R u74 Z691 74)⟩,Z1556,Z2371,(R u121 Z3138 121)⟩,⟨⟨Z883,Z4087,Z883,Z883⟩,Z1732,(R u121 Z2532 121),Z3483⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3820,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1165 71),Z2025,Z2762⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z3932,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,(R (R Z1392 u92 92) u123 123),Z2258,(R Z2909 u128 128)⟩,⟨⟨(R u71 Z740 71),Z4038,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1585,Z2404,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u90 Z910 90),Z4107,(R u90 Z910 90),(R u90 Z910 90)⟩,Z1773,Z2615,Z3610⟩⟩,⟨⟨⟨Z286,Z3858,Z286,Z286⟩,(R Z1205 u20 20),Z2056,Z2793⟩,⟨⟨Z523,Z3950,Z523,Z523⟩,Z1496,(R u37 Z2278 37),(R u121 Z2944 121)⟩,⟨⟨Z790,Z4054,Z790,Z790⟩,(R u28 Z1607 28),Z2444,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u84 Z1000 84),Z4124,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R Z1844 u44 44),Z2652,Z3658⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3880,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1232,Z2117,Z2813⟩,⟨⟨(R u74 Z576 74),(R Z3968 u14 14),(R u74 Z576 74),(R u74 Z576 74)⟩,Z1534,Z2335,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨(R u1 Z814 1),Z4070,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1659,Z2483,Z3357⟩,⟨⟨Z1054,Z4140,Z1054,Z1054⟩,(R u101 Z1891 101),(R u84 Z2683 84),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3778,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1125,Z4160,Z1125,Z1125⟩,(R u101 Z1941 101),(R u101 Z2736 101)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3916,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u28 Z1346 28),Z2214,(R Z2880 u64 64)⟩,⟨⟨Z698,Z4009,Z698,Z698⟩,Z1563,Z2377,(R u121 Z3149 121)⟩,⟨⟨(R u84 Z894 84),Z4092,(R u84 Z894 84),(R u84 Z894 84)⟩,Z1750,(R Z2562 u58 58),Z3501⟩⟩,⟨⟨⟨Z141,Z3825,Z141,Z141⟩,(R u71 Z1172 71),Z2030,Z2768⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z3936,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,(R u28 Z1404 28),Z2262,(R u57 Z2920 57)⟩,⟨⟨(R u71 Z748 71),Z4042,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1590,Z2411,Z3211⟩,⟨⟨(R Z938 u20 20),Z4111,(R Z938 u20 20),(R Z938 u20 20)⟩,Z1799,Z2620,Z3617⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3862,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u84 Z1215 84),(R u57 Z2067 57),Z2797⟩,⟨⟨Z531,Z3954,Z531,Z531⟩,Z1502,(R u37 Z2287 37),(R u57 Z3002 57)⟩,⟨⟨Z797,Z4058,Z797,Z797⟩,(R u28 Z1617 28),(R (R Z2458 u44 44) u64 64),Z3321⟩,⟨⟨(R u84 Z1008 84),Z4128,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z1865,Z2659,Z3666⟩⟩,⟨⟨⟨Z334,Z3884,Z334,Z334⟩,(R u57 Z1251 57),(R (R (R Z2141 u10 10) u44 44) u58 58),Z2829⟩,⟨⟨(R u74 Z583 74),(R Z3972 u14 14),(R u74 Z583 74),(R u74 Z583 74)⟩,(R u90 Z1538 90),Z2346,(R u57 Z3106 57)⟩,⟨⟨Z833,Z4074,Z833,Z833⟩,(R u37 (R u1 Z1678 1) 37),(R Z2487 u128 128),Z3385⟩,⟨⟨(R Z1075 u69 69),Z4144,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u101 Z1898 101),(R u84 Z2688 84),Z3722⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
