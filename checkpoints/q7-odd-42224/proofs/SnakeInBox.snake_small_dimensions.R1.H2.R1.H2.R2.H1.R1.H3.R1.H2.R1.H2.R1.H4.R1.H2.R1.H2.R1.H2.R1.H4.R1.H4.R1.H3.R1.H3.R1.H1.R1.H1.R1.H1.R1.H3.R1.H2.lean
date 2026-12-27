import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2471599 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 57349) (lf 57349)) (lf 99517413531813) (lf 140200686117051) (lf 7047274537)) (node (node (lf 1695919) (lf 12214919222) (lf 1695919) (lf 1695919)) (lf 1053944579064430763) (lf 1925325) (lf 132507192090855)) (node (node (lf 12416376981) (lf 1695916) (lf 12416376981) (lf 12416376981)) (lf 3959857203) (lf 9076798002144061472918) (lf 16577781943)) (node (node (lf 4228128799) (lf 1597519) (lf 4228128799) (lf 4228128799)) (lf 94905178124558541550665770) (lf 1843297) (lf 141304224555201))) (node (node (node (lf 2483101701) (lf 3342687) (lf 2483101701) (lf 2483101701)) (lf 30239724216359) (lf 9371806279240076607646) (lf 131957033582760)) (node (node (lf 14027071633) (lf 15435874311) (lf 14027071633) (lf 14027071633)) (lf 1433647) (lf 14832738445) (lf 13577312605488510992464)) (node (node (lf 972878685320413320) (lf 117659824472116) (lf 972878685320413320) (lf 972878685320413320)) (lf 11363464594523139899412) (lf 16846135515) (lf 16980599003)) (node (node (lf 35736342749213) (lf 647240) (lf 35736342749213) (lf 35736342749213)) (lf 35738222026781) (lf 9445746397716005191840) (lf 3482023))) (node (node (node (lf 1237127) (lf 3342703) (lf 1237127) (lf 1237127)) (lf 26940786663461) (lf 141300197728433) (lf 68726792478821)) (node (node (lf 1243008891726479364) (lf 13892812828) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 12819226791) (lf 123709085556881) (lf 974899)) (node (node (lf 981871590655615122) (lf 125356540198966) (lf 981871590655615122) (lf 981871590655615122)) (lf 1499191) (lf 139103322218715) (lf 139105067180253)) (node (node (lf 123705863938193) (lf 15436734566) (lf 123705863938193) (lf 123705863938193)) (lf 139100906021037) (lf 13134568226422340206660) (lf 3178785))) (node (node (node (lf 112711552966797) (lf 3473789) (lf 112711552966797) (lf 112711552966797)) (lf 8560081976655523119240) (lf 13758931077) (lf 132507057627309)) (node (node (lf 12147925125) (lf 11274936360) (lf 12147925125) (lf 12147925125)) (lf 132503030849705) (lf 14832787605) (lf 1728691)) (node (node (lf 86322065875085) (lf 139650460008506) (lf 86322065875085) (lf 86322065875085)) (lf 9076653869361651925142) (lf 1826911) (lf 140204578693311)) (node (node (lf 15235080355) (lf 138553498501216) (lf 15235080355) (lf 15235080355)) (lf 35738356244535) (lf 131407143297191) (lf 3506485)))) (node (node (node (node (lf 1204357) (lf 3260747) (lf 1204357) (lf 1204357)) (lf 125906229469349) (lf 140200686117039) (lf 7047258185)) (node (node (lf 2214731785) (lf 1597575) (lf 2214731785) (lf 2214731785)) (lf 130304007577771) (lf 1925315) (lf 132507192058031)) (node (node (lf 14563860617) (lf 15436447846) (lf 14563860617) (lf 14563860617)) (lf 3691405331) (lf 6510288983) (lf 966760)) (node (node (lf 10805829787) (lf 15033172035) (lf 10805829787) (lf 10805829787)) (lf 105015911276699) (lf 12986944728738600517664) (lf 1157564759124213952))) (node (node (node (lf 11074084997) (lf 3539297) (lf 11074084997) (lf 11074084997)) (lf 96218610196643) (lf 11806208975238779502624) (lf 7315742763)) (node (node (lf 1543675923) (lf 16912539772) (lf 1543675923) (lf 1543675923)) (lf 7449485359) (lf 663631) (lf 132507192107185)) (node (node (lf 10404224882845128286226) (lf 131953475846196) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1387141674136010772) (lf 14967070875) (lf 17114816699)) (node (node (lf 53330676293649) (lf 15301640264) (lf 53330676293649) (lf 53330676293649)) (lf 68723570860061) (lf 1859683) (lf 3211535))) (node (node (node (lf 22541129293829) (lf 3482023) (lf 22541129293829) (lf 22541129293829)) (lf 10920940892388331929636) (lf 9445602264933595480224) (lf 13429734148749317144652)) (node (node (lf 99516339626131) (lf 126454307012636) (lf 99516339626131) (lf 99516339626131)) (lf 1450033) (lf 1008921229322190992) (lf 811091)) (node (node (lf 18143888236565) (lf 139650191573046) (lf 18143888236565) (lf 18143888236565)) (lf 11437512780695877238806) (lf 139103053766813) (lf 1153060609606910140)) (node (node (lf 15101075617) (lf 16913129596) (lf 15101075617) (lf 15101075617)) (lf 139101174472885) (lf 125909316706469) (lf 3227943))) (node (node (node (lf 918828892453707908) (lf 3383707) (lf 918828892453707908) (lf 918828892453707908)) (lf 1400875) (lf 963883583311200390) (lf 139104127393965)) (node (node (lf 10671546515) (lf 125355600674856) (lf 10671546515) (lf 10671546515)) (lf 132503030833321) (lf 120960776290500) (lf 974951)) (node (node (lf 121508719763613) (lf 12885549120) (lf 121508719763613) (lf 121508719763613)) (lf 106115288719541) (lf 123710025195735) (lf 9445881521099733975230)) (node (node (lf 29139809902627) (lf 138553766936676) (lf 29139809902627) (lf 29139809902627)) (lf 35738356211759) (lf 9076843046387410583718) (lf 3424567)))) (node (node (node (node (lf 1335431) (lf 3195219) (lf 1335431) (lf 1335431)) (lf 125905692565637) (lf 140200551866551) (lf 7584161833)) (node (node (lf 82209907429036952849055752) (lf 1105999) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 130303739076749) (lf 14027432133) (lf 140203773485231)) (node (node (lf 14563844233) (lf 100067638165556) (lf 14563844233) (lf 14563844233)) (lf 12148170899) (lf 1777879) (lf 2056315)) (node (node (lf 10671579287) (lf 15435874371) (lf 10671579287) (lf 10671579287)) (lf 7010609527555859234970) (lf 123710025212065) (lf 3195139))) (node (node (node (lf 13221601413) (lf 3359079) (lf 13221601413) (lf 13221601413)) (lf 127005338443943) (lf 1441187619047604256) (lf 15906726059)) (node (node (lf 10403094675) (lf 11544002588) (lf 10403094675) (lf 10403094675)) (lf 7449468967) (lf 1712335) (lf 9445818464107210014928)) (node (node (lf 102815008792731) (lf 105565330604086) (lf 102815008792731) (lf 102815008792731)) (lf 103916265447589) (lf 1810525) (lf 1711436586065690716)) (node (node (lf 123705863954589) (lf 17046683720) (lf 123705863954589) (lf 123705863954589)) (lf 68723570810909) (lf 15772459235) (lf 3326223))) (node (node (node (lf 92918464454789) (lf 3252619) (lf 92918464454789) (lf 92918464454789)) (lf 92919941079177) (lf 811075) (lf 139104127639781)) (node (node (lf 12147990677) (lf 11544100904) (lf 12147990677) (lf 12147990677)) (lf 62126769446953) (lf 1761491) (lf 2023651)) (node (node (lf 51129505521685) (lf 12482895930) (lf 51129505521685) (lf 51129505521685)) (lf 135802505339063) (lf 139103322218701) (lf 2089087)) (node (node (lf 2617548835) (lf 125358687682646) (lf 2617548835) (lf 2617548835)) (lf 139100905971885) (lf 1062975421309026468) (lf 3408169))) (node (node (node (lf 647215) (lf 10469212167) (lf 647215) (lf 647215)) (lf 129204361732267) (lf 647245) (lf 9298240007368015970476)) (node (node (lf 14429708439) (lf 139649252048936) (lf 14429708439) (lf 14429708439)) (lf 106114751733905) (lf 120960776175764) (lf 8523800663)) (node (node (lf 8117288054694580748428) (lf 125357211287616) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12953526455) (lf 123710025162911) (lf 141304359002353)) (node (node (lf 55528894275589) (lf 139653412798566) (lf 55528894275589) (lf 55528894275589)) (lf 69823350956063) (lf 62129454243941) (lf 3391803)))) (node (node (node (node (lf 873787397950718084) (lf 3211615) (lf 873787397950718084) (lf 873787397950718084)) (lf 8412526037914533249156) (lf 140200551833759) (lf 132506789404841)) (node (node (lf 10805715081) (lf 15033171975) (lf 10805715081) (lf 10805715081)) (lf 8707655931444491223180) (lf 14832738501) (lf 9372022478413690945710)) (node (node (lf 972865490509791368) (lf 13087703092) (lf 972865490509791368) (lf 972865490509791368)) (lf 12550824099) (lf 6241869851) (lf 8389615675)) (node (node (lf 14966579351) (lf 16912449603) (lf 14966579351) (lf 14966579351)) (lf 9224218816401005428890) (lf 141302345474209) (lf 3293443))) (node (node (node (lf 7231862348606289805445) (lf 3506535) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6715398561535624495238) (lf 106115691389105) (lf 15772442795)) (node (node (lf 7748434236364146507923) (lf 10469531676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040468655) (lf 1712209) (lf 9445818464106941382832)) (node (node (lf 120407194820755) (lf 12214460470) (lf 120407194820755) (lf 120407194820755)) (lf 846777897163571348) (lf 68725987057693) (lf 1711436585126035516)) (node (node (lf 10805813393) (lf 15034081376) (lf 10805813393) (lf 10805813393)) (lf 103916399665325) (lf 15772442787) (lf 3195163))) (node (node (node (lf 86321394720901) (lf 3375485) (lf 86321394720901) (lf 86321394720901)) (lf 101716168335497) (lf 1859779) (lf 132507057823949)) (node (node (lf 1482901) (lf 105564391079976) (lf 1482901) (lf 1482901)) (lf 97318524526761) (lf 14430134419) (lf 2056403)) (node (node (lf 85837127663781805736230924) (lf 125356808634426) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 105015642742935) (lf 14832738461) (lf 14093884496544365527102)) (node (node (lf 11476967587) (lf 139652339056726) (lf 11476967587) (lf 11476967587)) (lf 9298023808194401632412) (lf 108203214782563847118798918) (lf 3375413))) (node (node (node (lf 1433745) (lf 1409159) (lf 1433745) (lf 1433745)) (lf 129205167055019) (lf 12175328519692063703106) (lf 69826572574823)) (node (node (lf 118209782210711) (lf 12886310976) (lf 118209782210711) (lf 118209782210711)) (lf 8855301943827497320592) (lf 9076798002144061571270) (lf 17114783975)) (node (node (lf 8117414157133615890572) (lf 139650862661696) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 12416622761) (lf 8265145767599913156766) (lf 141304358904001)) (node (lf 125905424130211) (lf 69823216705567) (lf 7584161895) (lf 3375425))))) (node (node (node (node (node (lf 155653) (lf 3547567) (lf 155653) (lf 155653)) (lf 95119098552453) (lf 106115691372719) (lf 7584161893)) (node (node (lf 927837191354318982) (lf 12482723847) (lf 927837191354318982) (lf 927837191354318982)) (lf 1053944579064422562) (lf 1794255) (lf 140203907735787)) (node (node (lf 14563860629) (lf 14362706006) (lf 14563860629) (lf 14563860629)) (lf 3557187619) (lf 9076798001593970114710) (lf 16577650871)) (node (node (lf 2080595991) (lf 1695939) (lf 2080595991) (lf 2080595991)) (lf 94905178124558541550665754) (lf 53332690051105) (lf 141303419248833))) (node (node (node (lf 4630585349) (lf 3408225) (lf 4630585349) (lf 4630585349)) (lf 56628540153895) (lf 1581121) (lf 131957033566376)) (node (node (lf 14027202705) (lf 15436144742) (lf 14027202705) (lf 14027202705)) (lf 3288719403) (lf 15906480269) (lf 13577312605488510992432)) (node (node (lf 1269787) (lf 123157382692916) (lf 1269787) (lf 1269787)) (lf 1387141674136125476) (lf 14832853147) (lf 16980598971)) (node (node (lf 53330676293663) (lf 1695816) (lf 53330676293663) (lf 53330676293663)) (lf 68723839311931) (lf 9445746397716005126304) (lf 3547567))) (node (node (node (lf 1368199) (lf 3375473) (lf 1368199) (lf 1368199)) (lf 57727112241189) (lf 7121298999747529801888) (lf 68727060930661)) (node (node (lf 10537312403) (lf 117658213859356) (lf 10537312403) (lf 10537312403)) (lf 16040452263) (lf 132505178579089) (lf 1007715)) (node (node (lf 981886983952629915) (lf 126456051843126) (lf 981886983952629915) (lf 981886983952629915)) (lf 11437260579116744491030) (lf 123709890977949) (lf 139105067180221)) (node (node (lf 123708011454621) (lf 16107044943) (lf 123708011454621) (lf 123708011454621)) (lf 139100906021021) (lf 13134568226422340206628) (lf 3277089))) (node (node (node (lf 918820095555379332) (lf 3506557) (lf 918820095555379332) (lf 918820095555379332)) (lf 8560118005452542083208) (lf 15369543813) (lf 139104127590605)) (node (node (lf 1237015) (lf 13892911144) (lf 1237015) (lf 1237015)) (lf 132504104607919) (lf 14832836805) (lf 1126035161941164210)) (node (node (lf 121506572230805) (lf 12885450816) (lf 121506572230805) (lf 121506572230805)) (lf 9076626847213796245654) (lf 69825498701911) (lf 140203773386943)) (node (node (lf 15235113123) (lf 139653010145376) (lf 15235113123) (lf 15235113123)) (lf 35738356244527) (lf 9076870068535266394310) (lf 3522869)))) (node (node (node (node (lf 1335429) (lf 3293515) (lf 1335429) (lf 1335429)) (lf 125905424130181) (lf 140200686117023) (lf 7047258153)) (node (node (lf 3288473609) (lf 589831) (lf 3288473609) (lf 3288473609)) (lf 130304007577765) (lf 1925339) (lf 140203907735727)) (node (node (lf 10805747849) (lf 16107536496) (lf 10805747849) (lf 10805747849)) (lf 12282405043) (lf 5973401673) (lf 966744)) (node (node (lf 10805829783) (lf 15033983072) (lf 10805829783) (lf 10805829783)) (lf 105015911211163) (lf 12986944728738600452128) (lf 1157564758318907584))) (node (node (node (lf 13221568645) (lf 3391845) (lf 13221568645) (lf 13221568645)) (lf 100616656707747) (lf 1441187619047702576) (lf 7449960491)) (node (node (lf 1812111379) (lf 17046683655) (lf 1812111379) (lf 1812111379)) (lf 3154468903) (lf 647239) (lf 141303419347177)) (node (node (lf 10404368998033204142098) (lf 138550545711156) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916265447603) (lf 14698569883) (lf 16846250171)) (node (node (lf 10625756950164884652048) (lf 15435874376) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 35738221977629) (lf 6913040483) (lf 3244303))) (node (node (node (lf 40133315338245) (lf 3359091) (lf 40133315338245) (lf 40133315338245)) (lf 10920940888539839889416) (lf 9445602264933327044768) (lf 132507057873125)) (node (node (lf 10537312403) (lf 131951865233436) (lf 10537312403) (lf 10537312403)) (lf 35737416622121) (lf 1080978823360118928) (lf 811059)) (node (node (lf 51129505521691) (lf 105565599039546) (lf 51129505521691) (lf 51129505521691)) (lf 11437512784544503480342) (lf 15101305037) (lf 1153060609606779068)) (node (node (lf 123708011454609) (lf 17046683727) (lf 123708011454609) (lf 123708011454609)) (lf 106115557073053) (lf 1062977070778040516) (lf 3309863))) (node (node (node (lf 253969) (lf 3408255) (lf 253969) (lf 253969)) (lf 1342130966160039970) (lf 1035941177349128326) (lf 9298240007368016167116)) (node (node (lf 12282159251) (lf 126455112319016) (lf 12282159251) (lf 12282159251)) (lf 106114751766673) (lf 120960776290452) (lf 974935)) (node (node (lf 121506572181645) (lf 13893107776) (lf 121506572181645) (lf 121506572181645)) (lf 101717107974313) (lf 140202833862875) (lf 9445881521099197104318)) (node (node (lf 55528894275619) (lf 139653278580836) (lf 55528894275619) (lf 55528894275619)) (lf 35738356211743) (lf 9076870068535266164902) (lf 3473719)))) (node (node (node (node (lf 1335443) (lf 3424599) (lf 1335443) (lf 1335443)) (lf 125906229436549) (lf 140200551866543) (lf 7047028777)) (node (node (lf 9731940489) (lf 1695879) (lf 9731940489) (lf 9731940489)) (lf 130304812884109) (lf 14832771277) (lf 140203773452463)) (node (node (lf 14563942537) (lf 102266661453876) (lf 14563942537) (lf 14563942537)) (lf 12550856883) (lf 15101272279) (lf 8523849851)) (node (node (lf 12819095707) (lf 15436636262) (lf 12819095707) (lf 12819095707)) (lf 9224227824150620029098) (lf 141302345490649) (lf 3227907))) (node (node (node (lf 11074183301) (lf 3408231) (lf 11074183301) (lf 11074183301)) (lf 127005875314855) (lf 1441187618913386528) (lf 16040943843)) (node (node (lf 10403111059) (lf 100066027552796) (lf 10403111059) (lf 10403111059)) (lf 11879702699) (lf 1695943) (lf 9445818464107210014896)) (node (node (lf 102814874558611) (lf 12214362166) (lf 102814874558611) (lf 102814874558611)) (lf 103915996881045) (lf 68725987057755) (lf 1711436586065690684)) (node (node (lf 12953329823) (lf 14362001487) (lf 12953329823) (lf 12953329823)) (lf 106115557187757) (lf 15369789603) (lf 3490065))) (node (node (node (lf 11342520453) (lf 3449251) (lf 11342520453) (lf 11342520453)) (lf 128104447402149) (lf 1614019) (lf 130307900350637)) (node (node (lf 1286293) (lf 98967321215016) (lf 1286293) (lf 1286293)) (lf 62126769446929) (lf 1794259) (lf 2023635)) (node (node (lf 51131384602653) (lf 13893058618) (lf 51131384602653) (lf 51131384602653)) (lf 105015642841255) (lf 123709890863261) (lf 14093884496544902529118)) (node (node (lf 2885984291) (lf 126458199326806) (lf 2885984291) (lf 2885984291)) (lf 139100905906333) (lf 1062977070777794724) (lf 3457321))) (node (node (node (lf 9961593105864873607174) (lf 10470088732) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102815948431523) (lf 745551) (lf 9298240007367613317292)) (node (node (lf 14429905047) (lf 12081004596) (lf 14429905047) (lf 14429905047)) (lf 132504104607913) (lf 1761367) (lf 8523800631)) (node (node (lf 8117414157133615939732) (lf 126456722931776) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 12416639145) (lf 140202833862815) (lf 141304359002337)) (node (node (lf 10773348921001831055364) (lf 138554572243056) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 34638576148527) (lf 7047274597) (lf 3440955)))) (node (node (node (node (lf 1089541) (lf 3277151) (lf 1089541) (lf 1089541)) (lf 8412526040113556504708) (lf 7084410014100092207262) (lf 132506789388457)) (node (node (lf 11879456905) (lf 15033491552) (lf 11879456905) (lf 11879456905)) (lf 8707709976289488486540) (lf 15906480325) (lf 1974385)) (node (node (lf 972878685320429716) (lf 12080185396) (lf 972878685320429716) (lf 972878685320429716)) (lf 12550824083) (lf 6376087579) (lf 8523833403)) (node (node (lf 14966841503) (lf 16913031292) (lf 14966841503) (lf 14966841503)) (lf 9224227823600260169882) (lf 141302345441489) (lf 3350935))) (node (node (node (lf 188423) (lf 3309933) (lf 188423) (lf 188423)) (lf 8486285992611741450374) (lf 141300197744825) (lf 9224444023324234498218)) (node (node (lf 1220629) (lf 13087506460) (lf 1220629) (lf 1220629)) (lf 11745452199) (lf 62128917192777) (lf 9445818463007429755056)) (node (node (lf 120409073901723) (lf 13893025846) (lf 120409073901723) (lf 120409073901723)) (lf 828761849185206420) (lf 68725718491165) (lf 141304224768237)) (node (node (lf 12953329821) (lf 15301640271) (lf 12953329821) (lf 12953329821)) (lf 103916399665309) (lf 8634112179769926238370) (lf 3326235))) (node (node (node (lf 95118293082253) (lf 3391869) (lf 95118293082253) (lf 95118293082253)) (lf 128104447385737) (lf 1613893) (lf 132507057823917)) (node (node (lf 99516339626117) (lf 11274838056) (lf 99516339626117) (lf 99516339626117)) (lf 106114751783085) (lf 14698569875) (lf 2056371)) (node (node (lf 88521223397517) (lf 126456320278586) (lf 88521223397517) (lf 88521223397517)) (lf 135802505322663) (lf 16980353181) (lf 14093884494345342271550)) (node (node (lf 12013838499) (lf 125359358771296) (lf 12013838499) (lf 12013838499)) (lf 9298010295745849426076) (lf 108203214782563847118798886) (lf 3391797))) (node (node (node (lf 1302663) (lf 12080021511) (lf 1302663) (lf 1302663)) (lf 129205167022243) (lf 1695949) (lf 69826572574767)) (node (node (lf 7896026205551422750854) (lf 1597612) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8855301943827497287824) (lf 8191327264458147414166) (lf 17114783959)) (node (node (lf 1302559) (lf 589891) (lf 1302559) (lf 1302559)) (lf 12953526441) (lf 9371954918371161129118) (lf 141304358772929)) (node (lf 99517413499043) (lf 106115691405495) (lf 62129454243913) (lf 3408193))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3195211) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905692598437) (lf 106115691372703) (lf 62129454227529)) (node (node (lf 1187857) (lf 12483354682) (lf 1187857) (lf 1187857)) (lf 97318390292645) (lf 1925327) (lf 132507192090799)) (node (node (lf 10805764233) (lf 15033794656) (lf 10805764233) (lf 10805764233)) (lf 3557187603) (lf 1777753) (lf 7986815065)) (node (node (lf 6375596059) (lf 14362001475) (lf 6375596059) (lf 6375596059)) (lf 105016045559979) (lf 53332690018337) (lf 1157564759124345056))) (node (node (node (lf 2483200005) (lf 3490145) (lf 2483200005) (lf 2483200005)) (lf 88859811084653856798556166) (lf 35738356260913) (lf 1925227)) (node (node (lf 7674638256168252833928) (lf 16107044871) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719399) (lf 8707854109071898083468) (lf 13577312604388730732592)) (node (node (lf 32437539397651) (lf 125356405981236) (lf 32437539397651) (lf 32437539397651)) (lf 1387141674136125460) (lf 14967070931) (lf 17114816747)) (node (node (lf 35736342732817) (lf 14362001480) (lf 35736342732817) (lf 35736342732817)) (lf 33539064504349) (lf 9445746397715736690848) (lf 3383707))) (node (node (node (lf 1630343) (lf 3408241) (lf 1630343) (lf 1630343)) (lf 57727649128487) (lf 9445602264933595545776) (lf 68727060930637)) (node (node (lf 12147925139) (lf 123155772080156) (lf 12147925139) (lf 12147925139)) (lf 16040583343) (lf 132506252353681) (lf 1007699)) (node (node (lf 981886983952621714) (lf 131953610063926) (lf 981886983952621714) (lf 981886983952621714)) (lf 11437512784544503578662) (lf 16980353243) (lf 141304224653501)) (node (node (lf 12953329809) (lf 16107823216) (lf 12953329809) (lf 12953329809)) (lf 106115557138605) (lf 13134550210374361710628) (lf 3178789))) (node (node (node (lf 918828891648401540) (lf 3539325) (lf 918828891648401540) (lf 918828891648401540)) (lf 8560118009301034123400) (lf 1026932878448541828) (lf 139104127590573)) (node (node (lf 10256632915856606773254) (lf 117659019165736) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 106114751766697) (lf 14564237461) (lf 2023543)) (node (node (lf 121508719730843) (lf 13087801408) (lf 121508719730843) (lf 121508719730843)) (lf 9076653869361651826838) (lf 105784551419033653416149022) (lf 9445881521099734106334)) (node (node (lf 8338730055520019054755) (lf 126459138850916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738356244511) (lf 9076870068535266394278) (lf 3359031)))) (node (node (node (node (lf 1597573) (lf 3342667) (lf 1597573) (lf 1597573)) (lf 99517413499013) (lf 105015911309487) (lf 57731139051561)) (node (node (lf 3288604689) (lf 1105992) (lf 3288604689) (lf 3288604689)) (lf 103915460010125) (lf 1053962173398220994) (lf 140203773485287)) (node (node (lf 12416458901) (lf 16912842876) (lf 12416458901) (lf 12416458901)) (lf 12550840499) (lf 6510288969) (lf 7919698008)) (node (node (lf 12819112095) (lf 15301640259) (lf 12819112095) (lf 12819112095)) (lf 138001528610971) (lf 123710025212113) (lf 1157563658807279808))) (node (node (node (lf 10000375941) (lf 3424613) (lf 10000375941) (lf 10000375941)) (lf 127004935774371) (lf 1441187619047702560) (lf 16040960235)) (node (node (lf 1812127763) (lf 17046757502) (lf 1812127763) (lf 1812127763)) (lf 7449468971) (lf 778319) (lf 132507057856721)) (node (node (lf 10404369013426501148690) (lf 139650057355316) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103915996995733) (lf 16846119067) (lf 16846119099)) (node (node (lf 10805829789) (lf 16107044936) (lf 10805829789) (lf 10805829789)) (lf 68723839311925) (lf 7181475939) (lf 3260687))) (node (node (node (lf 40134926016521) (lf 3391859) (lf 40134926016521) (lf 40134926016521)) (lf 10920940892388331913224) (lf 9445602263833815416992) (lf 139104396091627)) (node (node (lf 12147925139) (lf 138548935098396) (lf 12147925139) (lf 12147925139)) (lf 62126769446959) (lf 1728595) (lf 13651140118577370775602)) (node (node (lf 51129237069845) (lf 13087752250) (lf 51129237069845) (lf 51129237069845)) (lf 105015777091763) (lf 16980386013) (lf 1139548160517701820)) (node (node (lf 8265006124671624773776) (lf 17047347326) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 139101174472877) (lf 1062977070778040484) (lf 3326247))) (node (node (node (lf 647185) (lf 3441023) (lf 647185) (lf 647185)) (lf 96218878664867) (lf 48933703852101) (lf 9298240007368016167084)) (node (node (lf 14429642899) (lf 131952670539816) (lf 14429642899) (lf 14429642899)) (lf 132504104607917) (lf 118761350267028) (lf 974903)) (node (node (lf 121508719730837) (lf 117660629778496) (lf 121508719730837) (lf 121508719730837)) (lf 12416639157) (lf 123710025195679) (lf 9445881518900173848766)) (node (node (lf 29139809902597) (lf 131956831289446) (lf 29139809902597) (lf 29139809902597)) (lf 69823350956087) (lf 9076870067985174806694) (lf 3522871)))) (node (node (node (node (lf 1597587) (lf 3490135) (lf 1597587) (lf 1597587)) (lf 6641602578041397330052) (lf 140200551866527) (lf 132506789404901)) (node (node (lf 10805715085) (lf 14362001415) (lf 10805715085) (lf 10805715085)) (lf 6936768500368374268044) (lf 15906513101) (lf 8855513644349823500462)) (node (node (lf 14564139169) (lf 105565196386356) (lf 14564139169) (lf 14564139169)) (lf 12282388643) (lf 1843417) (lf 8389615723)) (node (node (lf 14966579355) (lf 16107044931) (lf 14966579355) (lf 14966579355)) (lf 9224227824150620029082) (lf 123709890961617) (lf 3252619))) (node (node (node (lf 13221666949) (lf 3424615) (lf 13221666949) (lf 13221666949)) (lf 127005875298467) (lf 106115691421873) (lf 16846282987)) (node (node (lf 12013723795) (lf 102265050841116) (lf 12013723795) (lf 12013723795)) (lf 11879702695) (lf 1827023) (lf 8892402629997261095088)) (node (node (lf 120409073885339) (lf 13087719478) (lf 120409073885339) (lf 120409073885339)) (lf 6936804533563976614036) (lf 68725718605853) (lf 1711436586065559612)) (node (node (lf 15100813471) (lf 14362992726) (lf 15100813471) (lf 15100813471)) (lf 106115557187741) (lf 15772475619) (lf 3178773))) (node (node (node (lf 11342585993) (lf 3187075) (lf 11342585993) (lf 11342585993)) (lf 97318121824393) (lf 1630403) (lf 139104127639725)) (node (node (lf 12147925125) (lf 100066832859176) (lf 12147925125) (lf 12147925125)) (lf 11216124826914795094032) (lf 1728659) (lf 2023603)) (node (node (lf 85835946946058649289785356) (lf 117660227125306) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 105015642841239) (lf 139103322218653) (lf 14093884496544902529086)) (node (node (lf 2886000675) (lf 131955757547606) (lf 2886000675) (lf 2886000675)) (lf 7084401006900703232156) (lf 1892455) (lf 3309867))) (node (node (node (lf 1187975) (lf 11274616839) (lf 1187975) (lf 1187975)) (lf 129204227498147) (lf 876623) (lf 1957999)) (node (node (lf 100615985488019) (lf 12215222326) (lf 100615985488019) (lf 100615985488019)) (lf 132503030800529) (lf 52232775720983) (lf 7986798679)) (node (node (lf 8117414157133615939724) (lf 131954281152576) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 106115288703145) (lf 140202699612375) (lf 141304359002305)) (node (node (lf 95119098552483) (lf 139654083887216) (lf 95119098552483) (lf 95119098552483)) (lf 69823216705591) (lf 57731273498697) (lf 3522875)))) (node (node (node (node (lf 872488965) (lf 3293535) (lf 872488965) (lf 872488965)) (lf 1368103) (lf 9371810785588751483038) (lf 131957033582820)) (node (node (lf 14026940553) (lf 15301640199) (lf 14026940553) (lf 14026940553)) (lf 8707709974640019669132) (lf 13758931085) (lf 62129856946281)) (node (node (lf 972878684649324680) (lf 12080242740) (lf 972878684649324680) (lf 972878684649324680)) (lf 1482805) (lf 14967087323) (lf 17114833147)) (node (node (lf 8191210140627843104918) (lf 17046683715) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1548349) (lf 9445746397716005191888) (lf 3416479))) (node (node (node (lf 319495) (lf 3285391) (lf 319495) (lf 319495)) (lf 8486322024707295297670) (lf 141300197744817) (lf 1941613)) (node (node (lf 29139004465171) (lf 10469572636) (lf 29139004465171) (lf 29139004465171)) (lf 12819226795) (lf 101553901350691461298487368) (lf 1007735)) (node (node (lf 120409073868947) (lf 117659958689846) (lf 120409073868947) (lf 120409073868947)) (lf 846776247694688404) (lf 12839366271999406604316) (lf 141304224768221)) (node (node (lf 15100813469) (lf 15302516836) (lf 15100813469) (lf 15100813469)) (lf 139100906021045) (lf 1876069) (lf 3440925))) (node (node (node (lf 95118293049477) (lf 3416479) (lf 95118293049477) (lf 95118293049477)) (lf 6789194545579406164104) (lf 55530236715013) (lf 139104396091597)) (node (node (lf 10537312389) (lf 13087604776) (lf 10537312389) (lf 10537312389)) (lf 132503030849709) (lf 14832836819) (lf 1859795)) (node (node (lf 103914654638235) (lf 131953878499386) (lf 103914654638235) (lf 103914654638235)) (lf 7010591510958326464662) (lf 139103053652125) (lf 141304358985951)) (node (node (lf 11476983971) (lf 126458870415456) (lf 11476983971) (lf 11476983971)) (lf 9298023808193998979228) (lf 131407277777063) (lf 3424565))) (node (node (node (lf 1433735) (lf 12080701492) (lf 1433735) (lf 1433735)) (lf 837765199746654370) (lf 1679555) (lf 110620845065368920025317422)) (node (node (lf 10805764245) (lf 1409096) (lf 10805764245) (lf 10805764245)) (lf 1466419) (lf 9076798002144061571222) (lf 17114783927)) (node (node (lf 2214846491) (lf 1597512) (lf 2214846491) (lf 2214846491)) (lf 864792845495992488) (lf 9371954918370892693662) (lf 141304224686305)) (node (lf 125905692565667) (lf 106115691405487) (lf 62129454243881) (lf 3440961))))) (node (node (node (node (node (lf 1106053) (lf 3244363) (lf 1106053) (lf 1106053)) (lf 99517145063557) (lf 140200686117047) (lf 62129454227497)) (node (node (lf 3288473613) (lf 12886007872) (lf 3288473613) (lf 3288473613)) (lf 103915728511147) (lf 1794243) (lf 140203907735783)) (node (node (lf 14563942551) (lf 15302230116) (lf 14563942551) (lf 14563942551)) (lf 3959873587) (lf 53332287348809) (lf 7919698008)) (node (node (lf 6375596055) (lf 14362894422) (lf 6375596055) (lf 6375596055)) (lf 138001394393259) (lf 53332555800609) (lf 1157564759124345024))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (lf 88859811120685952352403462) (lf 35738356162593) (lf 7449976939)) (node (node (lf 1204243) (lf 16107233392) (lf 1204243) (lf 1204243)) (lf 4228259887) (lf 1695823) (lf 141303419363565)) (node (node (lf 50031738724379) (lf 126455917625396) (lf 50031738724379) (lf 50031738724379)) (lf 1387137825643986964) (lf 16846151899) (lf 17114816731)) (node (node (lf 53330676293661) (lf 15033172040) (lf 53330676293661) (lf 53330676293661)) (lf 68723570860085) (lf 9445746396616225063072) (lf 3162383))) (node (node (node (lf 1122313) (lf 3457393) (lf 1122313) (lf 1122313)) (lf 57727649128485) (lf 9445602264933595545760) (lf 68726792429645)) (node (node (lf 1220755) (lf 125354795368476) (lf 1220755) (lf 1220755)) (lf 8781505959783715651750) (lf 1080987069898670284) (lf 1007667)) (node (node (lf 1286173) (lf 138550679928886) (lf 1286173) (lf 1286173)) (lf 11437512784544503578646) (lf 14832853149) (lf 1153060609606910172)) (node (node (lf 15100813457) (lf 16912449615) (lf 15100813457) (lf 15100813457)) (lf 106115557138589) (lf 13134568226422339960868) (lf 3211559))) (node (node (node (lf 918828892453732493) (lf 3359103) (lf 918828892453732493) (lf 918828892453732493)) (lf 8560118009301034107016) (lf 56630687899719) (lf 130307497500845)) (node (node (lf 10256777031044682629126) (lf 123156577386536) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 97318390276241) (lf 14832672917) (lf 1040503)) (node (node (lf 121506840682637) (lf 12885491776) (lf 121506840682637) (lf 121506840682637)) (lf 9076653868811560468630) (lf 105785658223678075989245982) (lf 9445881521099734106302)) (node (node (lf 1351717) (lf 131956697071716) (lf 1351717) (lf 1351717)) (lf 69823350956091) (lf 8781695141208057757862) (lf 3408183)))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 1204359) (lf 1204359)) (lf 125906229502117) (lf 105015911309471) (lf 7584161865)) (node (node (lf 5436219409) (lf 1695751) (lf 5436219409) (lf 5436219409)) (lf 130304812884133) (lf 7315628109) (lf 131407411994799)) (node (node (lf 12416360585) (lf 17047060606) (lf 12416360585) (lf 12416360585)) (lf 12148170915) (lf 15101272279) (lf 852056)) (node (node (lf 14966595743) (lf 15302418532) (lf 14966595743) (lf 14966595743)) (lf 102816351084699) (lf 141302345490653) (lf 3162371))) (node (node (node (lf 11074117765) (lf 3457381) (lf 11074117765) (lf 11074117765)) (lf 100617059377319) (lf 11806208975238779502624) (lf 16846266603)) (node (node (lf 10134659219) (lf 92369446043676) (lf 10134659219) (lf 10134659219)) (lf 4228243495) (lf 909391) (lf 132506789224625)) (node (node (lf 87421711769747) (lf 102266795671606) (lf 87421711769747) (lf 87421711769747)) (lf 99517816152213) (lf 9224371956933029675162) (lf 2072701)) (node (node (lf 106113677910173) (lf 16912449608) (lf 106113677910173) (lf 106113677910173)) (lf 68723839311901) (lf 15504023779) (lf 3293455))) (node (node (node (lf 9731907717) (lf 3424627) (lf 9731907717) (lf 9731907717)) (lf 97318121824421) (lf 680003) (lf 132507057873069)) (node (node (lf 10537312389) (lf 139648446742556) (lf 10537312389) (lf 10537312389)) (lf 35737416572945) (lf 12470404365078690807826) (lf 2056439)) (node (node (lf 51129237069837) (lf 12482838586) (lf 51129237069837) (lf 51129237069837)) (lf 105015777091735) (lf 15101304989) (lf 1153060608667254972)) (node (node (lf 1335331) (lf 123159664394326) (lf 1335331) (lf 1335331)) (lf 103915996946589) (lf 1044961022799544484) (lf 3375401))) (node (node (node (lf 647199) (lf 3539327) (lf 647199) (lf 647199)) (lf 102816082665643) (lf 48933166948361) (lf 8855504637150434525356)) (node (node (lf 12282224791) (lf 138549740404776) (lf 12282224791) (lf 12282224791)) (lf 132503030833297) (lf 120960373522580) (lf 8523800679)) (node (node (lf 6936696433977169445004) (lf 123158187999296) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115288719529) (lf 140202833862871) (lf 9408965512754617893054)) (node (node (lf 55528894308389) (lf 138553901154406) (lf 55528894308389) (lf 55528894308389)) (lf 69823350956079) (lf 1908841) (lf 3359035)))) (node (node (node (node (lf 1597603) (lf 3277149) (lf 1597603) (lf 1597603)) (lf 8412490009117514285188) (lf 140200551833775) (lf 128108608659625)) (node (node (lf 14026940557) (lf 14362402902) (lf 14026940557) (lf 14026940557)) (lf 8707709976289488486564) (lf 14027432077) (lf 9372026984762365821102)) (node (node (lf 828750302433935496) (lf 12080144436) (lf 828750302433935496) (lf 828750302433935496)) (lf 12282388627) (lf 6376104027) (lf 8389615707)) (node (node (lf 12819095703) (lf 16107724912) (lf 12819095703) (lf 12819095703)) (lf 9224227824150619963546) (lf 141302345474257) (lf 3285391))) (node (node (node (lf 13221798021) (lf 3457383) (lf 13221798021) (lf 13221798021)) (lf 127005875364007) (lf 141300197744829) (lf 16040943787)) (node (node (lf 12013756563) (lf 105563585773596) (lf 12013756563) (lf 12013756563)) (lf 12819243183) (lf 1958095) (lf 9445818464107209818288)) (node (node (lf 102815008776339) (lf 12214403126) (lf 102815008776339) (lf 102815008776339)) (lf 846777897163571364) (lf 68725987057741) (lf 14020088513050138345532)) (node (node (lf 123708011454623) (lf 15033172047) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472891) (lf 15504007331) (lf 3211543))) (node (node (node (lf 756683911430455428) (lf 3219847) (lf 756683911430455428) (lf 756683911430455428)) (lf 128104984289447) (lf 1728707) (lf 139104396091621)) (node (node (lf 1220741) (lf 102265856147496) (lf 1220741) (lf 1220741)) (lf 11216124835161333678096) (lf 14698602707) (lf 2056419)) (node (node (lf 85837127663781805736280076) (lf 123157785346106) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 100617327796375) (lf 16980353229) (lf 14093884496544902398014)) (node (node (lf 11208532131) (lf 138552827412566) (lf 11208532131) (lf 11208532131)) (lf 9298023808194401697948) (lf 61029942616103) (lf 3178801))) (node (node (node (lf 1302673) (lf 11275395112) (lf 1302673) (lf 1302673)) (lf 129205167038635) (lf 876635) (lf 69826572574827)) (node (node (lf 118209782145171) (lf 12483657786) (lf 118209782145171) (lf 118209782145171)) (lf 132504104607889) (lf 103367511432038939215151174) (lf 7986798647)) (node (node (lf 8117414155484147122316) (lf 138551351017536) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 12953526453) (lf 140202699612319) (lf 141304358904033)) (node (node (lf 99517145063587) (lf 139654889193596) (lf 99517145063587) (lf 99517145063587)) (lf 69823216705583) (lf 57731273498665) (lf 3350935)))) (node (node (node (node (lf 1409359877) (lf 3318163) (lf 1409359877) (lf 1409359877)) (lf 30239321546787) (lf 9371810785588483047582) (lf 128108541542568)) (node (node (lf 11879587985) (lf 15301927012) (lf 11879587985) (lf 11879587985)) (lf 8707709976289488437388) (lf 15906611405) (lf 62129722695729)) (node (node (lf 972878685320429704) (lf 13893009460) (lf 972878685320429704) (lf 972878685320429704)) (lf 33538661720085) (lf 14832853203) (lf 16980599019)) (node (node (lf 1318945) (lf 17047249022) (lf 1318945) (lf 1318945)) (lf 35738222026805) (lf 8302034753247350751392) (lf 3449251))) (node (node (node (lf 1122439) (lf 3309935) (lf 1122439) (lf 1122439)) (lf 1384489) (lf 141300197744801) (lf 68727060930667)) (node (node (lf 29139004465157) (lf 10469629980) (lf 29139004465157) (lf 29139004465157)) (lf 16040452267) (lf 132506252353741) (lf 974947)) (node (node (lf 837756402579759250) (lf 123157516910646) (lf 837756402579759250) (lf 837756402579759250)) (lf 846777897163456660) (lf 15101305051) (lf 141304224768189)) (node (node (lf 106113677893777) (lf 15435874383) (lf 106113677893777) (lf 106113677893777)) (lf 103916399599773) (lf 59930430971941) (lf 3522845))) (node (node (node (lf 112710479093893) (lf 3441021) (lf 112710479093893) (lf 112710479093893)) (lf 8560118009301034123428) (lf 15369609413) (lf 139104396091565)) (node (node (lf 12147990677) (lf 11274879016) (lf 12147990677) (lf 12147990677)) (lf 106114751783081) (lf 14832787653) (lf 1859763)) (node (node (lf 121506840682651) (lf 138550948364346) (lf 121506840682651) (lf 121506840682651)) (lf 9076653869361651925158) (lf 9298167940976811278492) (lf 141304358756543)) (node (node (lf 12013854883) (lf 131956428636256) (lf 12013854883) (lf 12013854883)) (lf 1564735) (lf 128108608413863) (lf 3473717))) (node (node (node (lf 1433759) (lf 12214255623) (lf 1433759) (lf 1433759)) (lf 1053937981860438178) (lf 1794253) (lf 110621361574202983892762670)) (node (node (lf 10134659209) (lf 1409103) (lf 10134659209) (lf 10134659209)) (lf 3691421747) (lf 9076770979996205891734) (lf 16577781975)) (node (node (lf 2214846487) (lf 1695811) (lf 2214846487) (lf 2214846487)) (lf 1531963) (lf 9371950412022486253726) (lf 141304224686273)) (node (lf 125906229436579) (lf 106115691405471) (lf 7047274569) (lf 3506497))))))
set_option maxRecDepth 524288 in
private def p2471599 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c8c5a2815b02312d261cf842896732d244a78b0512fa223459589a3073a0eb44d788fd0e46056c08b80c3003209cc0fa8b390731056e59581ad1652020c16c826f02b52d261cf8b04968f104c20a8082968b0efc59580c3003207d41398b3907220e641ef86d7068a08740f24b338ade1bec3b4415b8266056c5994b398262058459c8082968707d412e4b4184e60e62599cb3300312cfe069855b09a213aa59ec7230e5227da59dc6c10e152ce616c829486430c041d2832095c30ff45704b29872a0e640c68b28966f0b640414b01875605545808328866b0cd447e4b3588220d82599c1f505292c9e117840d06b90c860aa83211603286c3de4001800201245934a098dba13aa4fcc9f901be2822000cb0100012cc638f8a058e421232001c6ed157500060008a0501c6012c0238967117a0dec0dd80d3022d000600183730002012c48d400180960004282893708631bb4385400180021f6c3ce87fb140a048c071808b0112012c0428021003e011c4d1888d117a034c08c81ad01062c14218839d075a0e7c1ef88fd135e253c391826f072d000e02580030a0a144458a89a48007281402588bd01c6011c0014a8b873e23da418c4090816020a193c26503ae099a094ca8b106103961fd836080d708bc041400381a60472000ca0500d6008400f800300020ca4193839f05fe03940944b2f875a2432596c2e9040a099a595c31b06320062594c2bd010528160248a05164f012c46f4b25956a2352591c3cd15812c862d785ca963f0f4458ec1fb06792c6e33285cc963307ec5814b178cae173258ac6eb0e152c4e134863a962308041748266961f1bf420c8360961b126c24c8746961708cc1314b0387a20cda502ca0516060eac04580890042007c582c329160a1f6a584c71d0e8d2c1e4f989f50e3a19943a347b98d0e1d9a072c7b901c92c06025888d0246038c025801b12fa2c02582c79d0ff610ca581c04b111a048c071804b003625f448d8b0194de2bf257fc6030e0d2bf61bc80d913f22826504833a88530f84214439b8e520e6a57dc60315f31bac3834af78dd61c2257ac6ed14292bce38c873495db1b3c1ca4ad390922182504ca0906662a82502c04b140a259a568c22b062a0d8a502cad1028e038c02580850042007c011804700360dec172897d1346223419a891b140a17bc55a893715be020c0d98117018e00640fa822b04b92ad63768708940b22344d1897d05ca0dec1338265040a07d44d48019140a031c55a4ab385fe0c9a502cad3046224dc57689aa866b0b941bd8ab304020f1453784a3066a07745024af1880e1bf43b34aef8be61c1a576c2ff0b5617cc575c32715d328b42e24ae78dda2b9617f834489470a5414b84a300c52b8e374870695c30ffc0414adf845e2b5656a840315bb1b541b24adb84560c541ae4ad9856e2b5e0c6808295ab100c1ae4ad385be08bc13247bf8f421f7a3d1c7a30f7d2b4602588fc959f1ba45534acd85be020a415c85d10552b2e1bc89f8959307dc19b4ac7861e0cda562c65f0e912b0e26984ea95831d243a7871f14492a8e36e85b3154613b255fc3af0e712af637d84fc957714243854ab98c061c2255bc5ef0e111ee63db88570f712ad604181b3022d2ace172820106ea0972558cab105ca0ba44ba4ab191f20bcc4854aaf8cca1d22556ca130ff52aae2f78a3895531b742e74aa78bf21c22552c5050e152a8e06380189543135405c482d90a620b254fc94d110a006254ec9710392276a54dc2f30d652a6646f89a90c3626b254bc2f304c92a561bb837911b12a4e4338754952316e43714a8f832a0502546c0d90daa0ce2545c86910852a261fa8756950f01cc23c87a910ae2012542ca33068d2a0e38e8748950328fc219485b8ffe209641388249047162442d885d104529fe26884fe94fb28f44224a7b862229e6066833894cf299c433483590a620d253bc46309dd1fb63d187ec94eb21a44334a7389aa1b8a538c5af0c2e1792537c311061e0062534c6d70e3e1c845344a6d89a213f2535c55b0e991fa642987e894d31cec534848c902721b4429881294d3117c2e54a6790d21fe2532c5530a8612323f1c7a30fc5298e434885894c3031c26a84ea94bf071c0414a5d89a213e252dc6011355212e42586cc94b30bcc0d9844a94af037c19e47b181b20de419f479b80e61e6c3d84a5583ba08f2529c189010529460db81cb0105293e32d820f0b9929360f783229497286c42f4a4986020c92523c29f053607641414a458a7e152c2464a43947e10b2520c735147f1fec51ec85d10b528ee3748708947314143864a3786ea111251ac4db0dc528ce3fc8a3190d21f923cac00500e61e4442b87a88f2700143ca8792945f170c516c7df145721244174a2989ae140a513c2ff064920063d18800944b15142ab848c944715042a8848c944301dc03c841a943f001423c879310a2201a50ec54d0e8d286e3cf87dc94331c643994a17898a0bd435c4a158be61c22509c85d0fb5284603982d50f4e21543eb4a0f8bde1c32506c3bf07160a6a505c7250e4e1232504c1f7040e0062503c61904660992244c489003128160628018940715242ae848c940327fc4e7850b134d27fe284850d134927f649e8509127d27ee4fd89e50bf2279a4fdc6030be627b24fcc3370672031406a81f70031) (ReplayFast.packedGroup 6 0x278c3c089790e121e7435f86ed11e22e244a4837303ce2ea45d14b598e3a1b644e6871f133e2894274850514df1c743878bb9136129a6114871d139a1c7c4cf8a2514d229bc2f78bba96471fec21647a98f5201ca501c609136108a638e899f139a2cc411489791406243a560c5ab0bb1280e3348b228fb707245d942298e3a108c3ed822913d51f6e5cb871d139a1c7c4cf8a25166222b439186d90dae198c22f8ac109de174406980c716b20f52114c71d172e24b44d88bb9045223c44e6871f133e289439189610f3b07bc36c879f0e12141435f84e908b62e22114c71d0e3e1c8c4b0899f139a2cc45cb892d140626c45c08a2517720c044e688ad133e2ef405d80d7018e1c3c19280190a1a1f6c4f1879d17661fec0868a5f085a08a45d74bbd8db213ac5ddc5050e1d2e5e38e89cd0e3e267c5128b310db20364277849b172e2b025d2c3c9170b036419c4b818e3a26c45dc871d133e2734598871f144a067c5d989e30a1a2e0446781a712f21b645d28b8509d12e962888ba4970b126c5c28ac097031c744cf89cd16621c7c51286d901a613bc24d8b8115812ee638e899f139a2cc43048bb908be27aa5dcc71d133e273459886d70bde183c30489f513d619742e54bb78c061c3a5dac9b10f7b14343de4bb38db214542d3849109d12ec6030829c975f1b6c36783df07c22eba3d0c7a10fa52ebe1af8948975b182c3864bab81da02e25d4c7230e3a1b6c367822b06c60d7c07782b708392e9e119835e974b2be44ec4ba3853e243a5d0c20f06792e7e30a85cc973b08044874b9b81ee0d8a5ccc6ed1291201e4038478972f0f444874b9581e613fa5b9c0b316e52e4e079836097231ba44f84b8f8c1e1c325c6c6170b992e2e2f7870e97132ba45294b878c1e1c3a5c2c3cd121d2e0e2ff870c97030f4c4874b7f85e61aea5bec10504b9280e4e6899f073a0e94467890f14062dee334874e96f308ac1af481788be1742404c8170f2f11e43cb880896ef018414f43f384420fcc1a24b75857607741414b7383220512511c6d70b62288c3a34b71878209dc14e4b438b5e185c5a14a5f836a297a5b7c50d0e1d2db6079836296d714343864b698dda1c1a5b3c61704bd2d9638c83e10e6628fc2154b63807600f41a44b618b861b0c399475b8eb61d2424c8b30959715145654b5f86260fec1ca4b5d8a4605023dac1c505e20dec22540c1800a03043c788550f692d6610881fd003129be36c8a6e9597134c2774a6f89d21c7c390845f0919282e45d887314de17bc56588c5117a184c30786090bfe22bc46588c7119216bc5058777119e2d4c282850b11861bfc5228b55003207e411685cd0d4e17925aac4d1018e03b4275858f09f9291610584630b9d282e53788bd0bfe232430488c70b5e183c4658613115e2b2c46285ef118222ec4398b59097e131450585050a16230c26886ff148a17941188b5c948b1a04344848d148a020c2b481b50b41282e43988bb118229bc2f78acb118a22f430788cb0bfe232430488c70b5e2d6425f8b550d0e1be450585e30eca15bc2344b5994de22f42ff88c90c12231c2d7860f1196184c4578acb118a17bc46088bb10e62d645a988cf0d0e1be435885e30cb211a4505856f0ec92d6646088bb10e6141428588c309a21bfc5ac82f505c22d76041857116b703c427e4b598d721aec3408659148a12342b4859c96af1ba43854b55919e2d4e373870a96a31a042da85e2969f15a426b84f8969b03bc0414b4b8f0607242d34b4987da10aa531ca630fdd2d165258a04968707e42e6486790ce21a43ec4b3994622162595c2e101052b2e5958acb11952cae537860f11792b2e56588bc960b035c2764acb94de17bc30986090bfe143445788c711921c2c2d786e50dce1bb446788b30d0e08cc2f24a6f959629bc46247b98e3a1ee2565cacb0e112c0617b82e301052bf626285a495972acc46786e50dd61bb446188b30ade1c3c28280f314d92ace37387089507027c15c808294df1c3c28688bc94a70c041cf8322940b1c4c39949f990a6217a3adc74f0e96193432e8a04832b0654294857a8eb31d6c35e8758900b1c6c1c047e58d821b1c3ab47bd8e1e1c2c30486e713d51e962e28a2d06451e7e309870e881b06ec0de896e866b0b0c15c826480970b945a140498de60fd41a340018092012c00088de82bb1df4562415b8d8e1cd20aac01b010604c42078394803709bc00d408b8dae1d32044c7751505011e2d985cc8043201423c401b881a0e4a000c0e300960214023801b00020de4010808901a2045c0dd8966811325f4446833512cd008600080e300960214023801b111a25f453783790042034408b89f902ba2b2a010c88d12fa29bc211837901b22bf408b811d031214540e6401f84120cea00ec6fd06c1000600080e30116022402580850042007c00e8047003625f4446891b02b6259c1bd8155117a06ec08b80c3003223f417281f5064e09742f7822b06432ad449b415592ce0dec44689a312fa0c844a78b2b15c205541ce83b1135e23f439182e507260e54221826f14a5055644689a30642253c570837b12fa05543de879f0fba2acc49b8adf15b6020c00c81b3018e045a0adcb01117a2ce41b989370dda2a9455987db0f3a1fec5a4894f0fb21e943f282ff0dda22344d1897d160a0e741d689af11fa)) (q (ReplayFast.packedGroup 6 0x121a52ac0c717550c0e18183050f25267e4cd8c2b05361274277499b893e126c27749978dce2e4411a883693271cb445d8394931f0c4c208898b8e520e4a4c3c051014925f61d982db05d625f24c1c6d515d9260618d84d501d204dc05c497d95c2020c098839092cb1ce439985350a761c54403493586320e6248cc6d909d923ee09081170a2203ea46ec6e109dd17ae17f83468bcf179c36885ea917704f4243489f8dc20c64449c45309dd22460188062910f0a6c14a864f0cb6005c006821890f300544294155877e0552439c50d170d0066453801890bb226c42e48579152215a42ac88110a9214e443885290a321f4428484f912e213a426c8a3109921264398848908f227c4234837915a20da413c877104d207e43c881e903b223440e448d912612323fbc8910fed115602284549113010c52a4469896611a2235c4b308d520564498814891b22242464017802e1232006c00d0919005600a848c8033265c00c485d9316006242bc99b0031215649a801890a7259400c485192320062427c987003121364c98018909322ec00c4847931e006241bc99f0031209e46e8018903f23ec00c481d92fa006240ac98300311fde4c08018890f121c00c445588aa006222bc457003111f623e801888a7114c00c445988b200623e6c7f70f991eee3fb87ba88f3207c23c4073903e01ca002c81f0009204640f881c8f9321443e444cf90ae133a010c85700411e4642b87908f4f21543d346cd90a61b323d5c85d0f551fc642e87f08123209c048480b904e20523d9c849108d1ebe42488368d9b213c36647ab909a1b32267c811099d11e6405847881231ecc04840738f5e01ca3d3c7a700e51e663d58072800b1e64002406b86e601aa0aac31302a91d6e229875a96ab14545aa4aa388b22a8a025c37b0095316e2848af88fb7152c3ed4a2388b2288a62cc6e9142929661bd8a5897d31be45f4494d92a625325b8c65516e1006e189801a964f0c4c5934b1f861e2c7a024c30700912cb630d8b2c844f00f41134225807a0892267c44f099d19f6257867c8cff12bc33f4567895a159a2b2c4ad0ac912f625484bc81cf00ec0734869882221a2541c4b715052c661878b1880af00fc02b44cb8962132a264c4b10991131e25884c681f7010407d4a558576295211dc04304751a5625b86948473010c11c423d808608f22bdc4b50af5119622984648d2f12dc34b45bb88b216ea2bfc4b50afd15e625a85788afb12d42be446988aa11a234cc4b70d3111ae22a846a97b30afc5ec4195896a065262bc4070ef2112a2edc5ab0bb5315602a8c2695271dec2b785a08f5b1eb403948698dfa1ca43b742c784620b1a3c8c79100091a76434869d1525314e028825c98a309a4627c63d052d012e02a804a989b182c30889e69897182c55a4c498cea176a401cb89024621941c187f590061fd2623c60b0e1131164ae8ab912b1310e3018ab48fdf21a43f74ad9813e2b62620c5b303c91f1636b85e48f1f03dc1b041f3800a07cc3c788550f8930fe2828c0e909721a44254c3d8c1e2ad261dc2ef05ba020a61cc273072530de3958392986b09d40f24c3389fa1b742f24c318e0603e41b04c2f8db61da2616c5210a3a1da2615c49f09420a6a614c041008622b437e8366984f283c1334c2581e613ea611c50516a52f7e4a98bde984318445594c1f956625e260ec31313f31cac13b83928fbb27e43ee4c1b8926127c35b4c1983de279a60bc053022d305637485f90e0d304e32d85d283c31cac316863118261d9a0efc1e103be1b8a609c6d5072530465b98118981f184c3864c0d8ef21a1c35947c180e61e9c42a87c09817196c10285d28a0312d425885a489f713ec369850098131c4c39a483d8dda2f9a3d6c83d0f59301e308870e872f2f9c4ef4391872e1b6c1c84b998dce2e624fcc9f91711301629085230729300e37586ed1279300602d816e94cb198435b494d929a299445a4bff8d06193c35b4bfd86f611325d6c6ed17592fee418808305b611225fcc0ed09f901ae1b0835f01de01aa5fbc22f06bd2f763898bdc97eb17e430789aa97e7065c041451f8a3e147427c4b918dce2e425f8c4050806020a5f7c6d90ec9296e52d86130bfe23aa52dca5b11bd2fb643b861311192b361788acc97d7105c20c80828edb0154052476b8eda1b3c3b546a589761a925f4c2310d2617925f3c6110e112f962d785e297c716bc5e74be185e6112a5efc88501052f763ee89f90e692f6e071856109f92f6631b827e97af07d4139829497ab09cc0f24bd38e261d5a5e8c05b037205e25e7c6f90d0e178a5e6c6f90b6e1b8a5e5c6cf0cba1d1a56fc36f15bd2f2627f850109ae15ea5e3c2e508892f16250806297871c645e0c5390e692efe1d68978901b203423c4a33946610b25dec30d07720cf25dcc301073e0c925d9c2ff06912ebe2ad84ea97530d8412c836695af0d8c1b082c115ad2e8e304870c972f0d74128833a97130e9c5794b81874628625b2c3df06cd2d6619d8b318dc213b2569c82f0b8529261d18b648fa70e9c52447bf8f7e1f4a537c73314fa1a92512c2eb05b6020a417cad3105d1e7632187328e77036439d473f8a161c1a39dc71d125a1c744cf89cd16622d644d88bb9093a118422d8a6913d61c8c4b082290e7e1cec38f8a25115a031c00c8a6f0a1a) (ReplayFast.packedGroup 6 0x24bc4b0851304660dcc079856f1b2b0d8c3708abc9b27253c6c8c6090e111ee63b886f90f71363e05e83249b1b18545904d038c2a340a6c5c29f052a193c1414d87837e361a6c4c6810b6a17926c0c9530a9236026c3c1af010536162d7865b040a17326c1c1bb17f936062ae8c82985f101c37e8447088a30bc5414be38c2a2f8a6bfc56f0eee1d926bec6870df21d940cd87669af71ba43ebc6010e111c5e375873e8a6f0bfc19142d585d21aca110c3e907d61e9c3eb82210a6614dc6b582d484431e9c3eb87350e721c5c11082d49af320bc5024c7785a608863228c76843f088410f87949adb0c946b6873484830bfc40087e30fda09042154d778376034c08d4d758a6635ce38b873484830d1412083229ae31c4c3f387e9147a21b439a858317a535be21584331a760fa40d48a869adb02ec6b4c53109d530be0c5818f185d18fe31f8d689ad70b3463b8a871ad31c54399467b8cf619dc543482390461cd26b3c0270066098a6b2c02b006e098a6b1c6430c0a29ba6b0c0d9041e34fa6afc5310e69357650283ed1485356e06c8b58985f30bc1b04d59862a1c0411a8366979313ec27f8bc90dc2066c6184d5784022c0a6aac4d109d1354e2da86e2949b035c276802b023920e62a284ea9017069c2c5475385fe2932362c7210a8a1d2a27bc5d9107220d4405886d09ee1b143a94d5185e211326a7c2c50d2935360c7857e9a97195c3a4875b0dae172a6a4c1fd0422122269fc33b16b20c441878d3e9a8f16bc2f44d4581c615845d54d438dc213aa6a0c61b162d34fe23184529a7b24bc38c89468d9b1b3442f4d3b87d6068c2164d39875a0e8c4894a9f87462a7a595c2bb165534de69a885718730c6461c4d35863604cc1ca4b2b83ba09fa17ac2f5165534ce17f83ed068d34c6100830d07720cda072c31301c934be28a86e11a5b153c06984ea9a5713a4694c4eb1a4f00d42324d258a9612fc2d34d238a7e15ac2d04d219232126463c4b4d86e22fc41af8361046e2d32532c30b06da0d8a261c315062e114a177c2ef0986299268fc0d9177934762b78a5c99b31b742764a8195021ce266bc6910ecd29f65028a7d0d452a7e1ce83ad075e244c47b88b519ae08340fd8a9f19b20c4419c4d1b85da0f2c22447538de2158c3a94d198e6629f43504d178c8607bc3998d1594960c8a689c2ed078a1132688c2c3047104ae1c083830c5204ac3dd880c99ff0f1467f4d0f86720cfc188830f041e3436109881e9a0b232406d8d049a1728f439a4d0988622512683cb5313e9341646480c91099340e2d78a4e9a0315845e94cff888e1134175883099fb0f94216817d070516b62d685c087e70c1c1f948b98d061c943b2487190e222e454343ef85960fbc2154cfb8e0216dc11a85e499af0cdc19f8311061e335a41dc3a3074e2452324c3f50ea911e63248479107520264f389db0eee27aa29ec8090a790076203801c878f0f1c1e288b099f30c4442a4cf79376263444e8a8699eb135c37142d78fae0b5a679c5b30ba133c637e830b06d2101c1af4cef9392005c006801510ad33b664288f699d7195c3a34ce98e3e1c846444c9999ca326264dcc9b19cf197c3348ce299cb195c3318ce3938a005c0068015003132664f389bd0cba005c0068c9899c33384664c65f199133864858657120d337e38f8721192921e643c88f899bb1bb44884cdb86160da419b4cd98192335e06d8a9e99ab0e84669c1a70859334618583690671333e305870e999b332c4fa877d13c5332e3b9877113bd332633289e6998f115c22c86e2998b1e043bf89de9987276c107890487c70b2c1f1842a998319943a64cbf895e12b43a94cbd889e1144425408b8116174265ac8e3196932ee33a85e49973083419f4cad873e32b265bc3e70ead32d60068017002a209a533ca67085932ce1ef8442844f1f241134cb18e3e19443a64caf955a0c8a644c96b191132b65dc83e7195532060068c8099572ab42164ca98ff229d43ac43f187de0fc43cc4c95923e3252653c93b002e003400a8854994b0b0411d4ca38bc617a4161869690271d4c40984f699431bbc33c8754990700346414c9f879a327632f874e99372404485865d190f00346434c99802a211a64bc91f0e9e1d2c326865d0e42325600b8015001a2142644c017002a003442948798e961c843a786690caa25ac644801710f132164a98c8499270c3c0fd833699231b7427e4c8599123212647c4fb09fa011426b84d9002e115a646c62b191700143ea826a99131d2c3a7871f0e4219a40064c87802a005c40f4c858e961d3c38f87210cd2320e00b8015153d320600b80151091206e40d856498ff1bcc1a24c7d93b6182c4734a6d8dca29b46014c7b877e016c14a4c798db213aa087c261021e097a63bc2cd0c7e2a1a12cc21d0692038c08c8259023531d634685b50c7531ce2d3875f0b3d31c606380eb1302045c5938055010531b61fd83b306e231bc22182db144a03bc6364c6f85ca0dec2214c6d86260d741b086cf0e020e4c139823a98d709cc61b801698d30bb43c1844893f30c6c4fc801498cf0c6c602855902660054395839498bb31744dc4c65934614344dc4c6389aa13a2630c2ff0bd60c9450987e698bf1cb42974c5d8a1226d25d5c4fb09fa1bfc2354b878b621b8a1cdc31308220e6a576c31b0632))) (q (q (ReplayFast.packedGroup 6 0x27f447a82ed00ca220449d8ae100b605d450681350cc2193c65349fd80ca034c0b988f502f2016c4978c9f128e2fcc4888d3d05da220449d8bfb18d227f468d4bfb82460e9c18083df03260e0c04187f30fde0af450d885906461ccc0f38c4e97e7019447a8bf301be05e402e815f06712fce0328bfb17e6037c0b94bfb91ea01946348d1b01be27f63bc89fd12912fce1ba88d511ea0194440893b0876064c5f98bfb1732037c0bc805d188e057c4a08cf9841e295a5f9c05b01be05e24fec75117321c2c5f984d113f92fce3a88b990e1607b628284ea83b304d4653872b1c3905ae09a817482bf0c3c67c406582be24440b5854703b201940dd81ed1c420c3c188885506ee0cfc5f98e1f005e045c0c8816e9c4305ac0af891106ee0ce20f6c30d067210ec0f688f49c3f0cfc19c8a7b061e051442a802f02dd01960dd80648873113422382f7106101960328d1b11e901962ac815f122205ac440893b1c3e2c0417682f70872064c19f816f005e019270fc3770899057e0af8e1f1c4a0b8c22484091c4138960ec88811276389c0418e250c9e23d2713ce2705da23d2713ce1f02be11242058e209c4b387c2a7893f03b20bdc71086830d6617bc711cb6f126d38862a7893f1b0e252270fc77912921e0c49f8d8796a609c6286893682bf387c440893b1b0e06bc580815f02ce06fc29881d91c4224bc1808b89074e21943f183231c4609c447a4e2383ce0a5447a4e2195c209e41c84e1f8ab6251a70ecd35072609ec42a416b82d623d249ac72b1269319e32585cc83b31564633416b9c3a0374176816b05360a7c0ec80cb10a9387624f864f18cf151c6534c3784de0a525fcc631186d01660df805902f12fce01f833f14f600a4244830f0671026e01f844d088e0adc04d8bf2932715bc26c8bf883db0eec18680df067a24ec0fd820d10aa003c26a81331a6a319c4c984ef02ee1cac24e8ca683d307b40f487929c370dc41b04e198ade144c2d047c18f8206aa70bc1fb041a215a5eac3190b6e07d45ea4dd389d6374c6e84d338de634ca70ac68b0d6532ee10e8cba9c2719843278cee9c2304d40bb4e0f84ee193c340863a98bf04d462f4e0d99b2172a705c2291ad715143a34d3786f6015408b4c71801e31c209ec00f027919ce25984b70bcd19b633684810ce510961698d6a84431094110467b895e19ea10fc03d043d31c61b98c70917f0efc69b4871917e21c2635c31918d52b5e6e78ad695bb185c56e4bc387522f0a704c6eb1575264e5768992913f0c6c44f413d8e5a04f2629c2e718a536f63bc8dbc9b9b1bf46e64d7f8df635fa5cac70317292e7e2d78b9e94ab136452a4997932e2e62696c5151a592e6e3818b9a9b1b195c6c64ce78caa339a672c65119c931d63928c74993f1dfc64f4c879202321a641c9531905260606389809b4f1cac6d34891893a2242235c04508d5381e36786d1057a0b1431d4df3939a00346f94e058792352a3dfc7bf0645380e06a8e01840e0cea6ffca4d1b2603ea6fec09900ad37ee13b83989bf319543a44a3394662b926fbc63d0e7137d603b805501f6047a2e2c53f0a96005a22ec45d03e217126f9c9cd002e005441b4d2d8da634b26f8c491099536fe1e986550e9d04f609e831b0026002424589931b7e0e626f7c6d10b9937b611987011a8d37ae332829e9bd30fec189835e98a7080c6294de7886e1d1a6f2c4630ba2022c2d885450aae00326a3c6171a8d378e328874888d301142344c3197e230c40414de18dc213e25e3c3cd178d13de2fd867909ed377e2db822d0bc937761df813302ed376e1b1819706bd37663b38765033615e26ebc4d51baa1b8419d4dd583ee081c22b46a3948a118c35185b11ba715642a3800c905f13b4275845b0a62170441787389ba313b4275849908c9373e020804306c50be612f8dad05f13736117841706bd372e0f3833a9b93097c014826480a30b9c0288dc78406099a5bcc31516f11a8e52280dd0dba13ba094c1290d45371611983629b87082c1334dbb83ee081c41b4ac9861e2b2253ec64314f92c5e1048b169af3190c6bc8dba9b8313ac27480cd08a536fe15e827e9b7b102434587669b77190c2d585f10b8536e61e7833e9b6f12dc25a87649b6b15ac39387689b670c5411a83629b63015c08f40278236009c08f4daf862a115210cc009002608626d6c25f0136098a411c539104536ae1d883ab12ed32063898bc097370c5c5cd4add8b5e082c0fc84550bd1230620883d88e6f284c51e83230d8e1cda409c8c119011b261d6850785a210aa1aecadd06b913de23386f10a0e158c27b86c30d92204a6d4c4d10a1e15346954da78e461cb46774da592c20ea44674da3857a0b040f24cf58e4e1bec67a4bef896612d425b86fb17de140a53cc31106ee29e2514c487109e115402086fb1451136e26d80b10a5d295e1e78a568e2b1c54320873286cb0dec17882df17e2020c07783649b4303cc381851114fd367e37c8d9e9ae714d46b94b4d8e022d326cfc69308121d9a585c37316152cee3fd8a1316760c926cec37301de047a6cdc373140d364e090818b02392ba627584e90176116c5748328910b253c304870f129e18245b78957110a1414285895509a2364c37686e7125e2584079856f17551f263e487989b331bec27c4d978dca1bac37686e712aa) (ReplayFast.packedGroup 6 0x1c2a60fc4b3096a12dc37286e90dd627044da85e301e6307a720c6e91c5238fe33989c09c7b0c2c1b6833898cb38c404089c5096212dc35887710efa27346328b5297271c0c5c94e3b8aaa0f0c3a74e3987c23352669c3ab19a538de1de83389c67271471987089c6b083c5de4e319c6227144dc8ab71c671b9c5f78777139938c62f78b6f134538be47182e91201387e25984b70dae1b3c2f64c69860e31a26dbc51114b92f6e25984b50a0a2f6a040c9c501021aac55b8bef896612d425b86e50dce1ba437686eb139a270449d89b50ed636dc5f786d706b217b259bcab51275120e6bd89c08103120c70f89bd0c1608fc4e284b3010212d425b8b37139a31644e08bcf0ce61be436b86dd0b6e1dbc11c83590a062bdc4da4b378906387c59b89bc9c3f271432d890097b7309462e450183921402242c3ad1409120e4e288e3120238bc32d8bdb137911ee2418485096a11ec25b87190e26320c43489cc97b7387c5ed4e2f91c62714480865b1c5226f43848609134538a637486ed1c5138b61b58d30869302a41a44e2b81b234fa714c9c1046624ea63fc2ff07da31fa6dbc6fd1b6d3896434893a9c3f18643394c6b969228fc5024c1f8dba140a5f9c50b0e152f6e62c89c08cdf07e40fa866e97af31344764a57924a182c4694a41956627c21a5caad144d0d0e1a586c1068528363ef8a1b1456217c5b041018e0208d46ac810106bd1f3e37889208bfb2f6c3ab438d8a0a0482148c603156505d61df80110016283413982911c4a387c1c686790bfa05d44f4860b18d6182c4c78bd682eb0efc008800b141a09cc1488e25071a19e42fe831914ae05d44438c4d0f9e2acc62689f5131e267e55a89448f9f0efc008800b141a09cc1488e25071a19e42fe831914ae05d44438c4d0f9e2acc496898f156a24423e7c3bf0022002c5068273052238941c686790bfa0c6452b8175110e3134559838d0cf20a442fe801106320efc139800b141a389452b899f0b6e1f3c0f281e702ea221c14d863d189a0f7c5208bf3131e307c713cab51281307e7148ab512612fce4f58e2912f129064c583fb0e6f2e643844175863209cc1c685b70f9e07944cf8679052217f452b83bf0022002c5068e25059225f41458ad902ea064c61d8bf3189a16dc0f281e707be034c0bc85310ab21cdc63a80168e6f307c5208737156627aa520c92913ea0eb43898a4108551cde3218ab30e6e24b25f9c011052209cc1c686790bfa387c1df800b141a38944f4860b17e6263c635cab313ed2fce70f827300220a441c686790bfa0efc0058a0d1c4a2f525ebcab5128d24d62ac81788f9f267c1ef838d0cf20a442fe831914ae0efc008800b141a09cc712821d03ae08d414a829d05922b6431e8175032630ec5eb87cf13ce1f4641e89408f9f182c0f782490f9e1f44518882b0b861b2c35f834512692f5e4928c4b1221267e14883bf0022002c5068273187231ac1c886d90e52267c0eb829d0936058c282800b0026265c3854bd593d2312c4a34b378c162aca53ecaa502c5267e1df80110016283413982911c4a0e342db8c6b0ab230e436c8679133e0efc1c88131187629f45f9460d97ce18343844a83875a24c253ec6cf1506188c2f242918022002c50683bf00c20a446354679845a2f522fec3bf0022002c50682731c4a17f433c813107222b640ba45fd8632295c1df8011001628341398e2511d2221c2fe467991d20efc61d85fd91da180c55988f1131e2c921c6ce1f0632295c1398011001628341df838d187231ac1c886d70e52018440b81310bfa2cdc46988e911d623c453e88ef0be619e253ec3bf0022002c506838d18d609cc61c86d9133f034c4cf4679859225f461d88d911da0eb433c8a7c966f00445eb82e7166d17f61df838d18721b5c008800b141a31ac40b8729172217f4710cc4713c917f630083bf071a30e43948e26871b0a4471083bf0022002c50682731c4a0c6452b838d110e17f249acbe712890e3671083bf0022002c50682730522389418c8a5715b205d41c689350bf9388614883bf00222f5c1738ad9056e38840ba4c1991da306449444a58ab212922fece2b082217f459285fd1af62ad44a14e2b8bfa389a714c6c913fa1ff2713cb910e1138960fe8d3d0539368e49482d111a51cde1d6842b0e6e1fea49ac31904e60efc1c9839903260a44008800b141a30ec7128886902f07f433388168c0b1a6c626860511d105d61398011001628341df8175126a156400b4d3d8ca634f2148c2730022002c50683bf0632018402d801715c22d1c2dc89350e56064c0aa841f1b460b14148863a9c4b09cc008800b141a0efc18c81f517ae31ec03080170b7224d46d18e218326020a70fc011001628341df87230ab61d3470ec6690caa005a443c29b0cc2221a52bc1fb14ad34f633380168bfb34f470e89e50bfa279a70ec5f70c0e27b269ec8e911da17c4475416389d2058c276460d93ce18344d64d1b8e92127c3a54c6987ea31fa627ca13147a056c1924bfb861a0ce25a0c5450aae329a181c0bf060528361df81350e5a2bb45a049fd8c2220b42e186bf17cd262e200898a80cb06ec032489f8db636f20ecc46311b9058635c84950d65019603288f513fa28344408bf300c201740b08173113e07620b0c05d0196058442a827307212fce0698178941b)) (q (ReplayFast.packedGroup 6 0x5c2294e678ef21a1c5784e65802a005c006884c999f1bac6674e638cc62c22730c68d15e1397e2d986e28ba7117c33385d2966f156459b4e5d8d0e35fa59ac313166938fe3758e3e9cb728341914e5988d2274c5f189d49caf0f7c3dc4e518e52394272ac0171039394e3cf89ae967b0eb41cf8a8312be2cf4728c3130dc5393e304870e9c9b1e7c4d54e4987a63302720c6130c2226b271fc79f134938b63b88cea999f333c4e84e2b8f3e26c2714c17b0af538963738e1f93c638764d88e0f8c262dba702c041008a13fa6f2c68b01051e7635e879c985f30bc5784dd38082010c1ae4bc191be2f044d44d719ae227c26e5c5af040a173a6b8c6f513b108e60eb82389adb1a1c2f24d5d879a23d26a5c54d137134f635e86c1142628f46b644df8dba137c2e84d27863621725e0c2d103de223a39dc73b0e7a31e204dc6bd17810206040809a99ff02046e94acd81022b32657c0811c0932a60408e1c9947020469e48878102221a21cc0810871171604085c482eb02040ba4c8f810237921b2c08106c930c60408c308d4702043514bc981022f22638c08119fd31b60408d4a969b02045a642f581020bd2006c08100190056040801493f302044fc4c3b810231c2512c0811449307e0408c8e92fb02044be40178102005a5f8c08118d92fbe0408bf095b3020456c4beb81022faa5a3c081168d20c6040883080d702040354be5810230ea56bc08115ad2c060408b008eb702043ad4a238102288a52fc08114bd29460408a5096530204594415581020552570c08115c1020e040808294e7130c5394a2f945e0c8a5eec9ef075a25ca541ca83128d2f6e394831917992efe0ca84fc82c713440b14b2f965e23e259bc0dd15d7118427848cd9b5623341d688b6939b2efc4fb49c98ab61e5413b88b093832b745b349bd89d200d427549b989d213ac5868d26936b190c68c49a38b5e32c4651497f813a028c132496b8a4e1b8a48fc6bf0d8213a448f84ea92a72f74191493b8b6a1cac707491f8176116c57547bf8d821efc126490189d600d426148e399c2243432d89f2911f1b04657843290d31af436083ad1a2d20563328902902723342ac854719dd1e562ad85450aae204a33dc3e70cf516a618983628103393404089c90b522fbc37386ed1c82273449d85ef0ee62f6a33dc39f085919ce1e0874c8a030f8421544b7806e119225ac1bb18dd11ee10384828103140404089cd08f625ac2d484b5096e1b9471486e90dda270449d8e1f1c9114063858081139a11ec4b58505183e1dec280408181021b9c4d144b38c1e1c22253c5111c5511ee259847b1276129c4de8c43010112ce25389bd01020e8c4a986031c4a1c22253c4a70dca3932253c5a9094e12cc4a98673127611ec1d6891f1c5a2402259c3a3096519ce2538ab48b5326d447144b388f62cda253c081096612dc2f785f917ca270223dc4a7061626d4471836b08f626f410484b181b20cea23dc08108f621a44e0447b88f6129c18589b511c60dac25984b704661c042f683630b6e02bc070881488f7020423d86430e66217c41684a719522704380830b136a238c1b584b3096e08cc33985ed0bde16a46e585c2894f02044da88e3096612dc48f84b112a61c646ae89c1137226f4321873310ca1f8c33d89cd0df2129c49d82330ce617b42f785a90dba2edc3e98505017620ba253c91f010212c44a98719137226f4321873310ca1f8c40088590fde0c044bf888f094e0f845248a270a6e33f41c182d3059a00940f580ab0f2919ee48f80810962254c38c89b9137a190c3998d5d13820f9c33d8e3f127526e66ae89c1123e26d447184b3096e185c2d786731c82178c10e82330df224ec4e683ed137228ca6aecacf010132a604088698be228ea258c869139a12c41f6893b139a19ec4e08081194317e455944b1923e21a44e68713010226d447184b114ce32844e0867b12761bcc6ae8a330c8608746b889bc8cf726d433d88e28963247c43489b9127627343898081136a238c6548643096226f4604885914ea32844e082331ae3185c3394ca98e2602044da88e3090a216453a8ca1138219ee11986730b0717bc55944b1833e2734040897f111e129c32284b1034606a42c1853318ee19ec654842a8963108c25849b9833e108c6b884b1896226e271fc6f30e26020442c8865146229d440087e315ca1d545a48537144e0ac41698e4e8963273439780810d3612c425a8787184616926b8c9cd0de635c471f486990d23932727c02512fe223c253842d0bd62b94054817f03a21e52726c08113471c2430789a290d312dc25a88690dda24ea71fcae5043a020438485ef0bf238fa725c05d02ed3926203876e9c8f191429d87389c4b12d425b86e70dda38944e64e3186ee2e12717c3710376110a632c0d91c790c0e1818328936b319449d8e2f0a0a26d425984b5184938be603808097b72f6c3874c5d860e0d1260fcc5d0df6307a632c6ed17ce02024e2c4d508ad120e06a833e83bb077411c40819c62120c25b84b10102271435a8c651c5d26d64da850b134539161858e3386da0cea632ce330c26268a241c4831201307e25984b51c89120e4e28e31010212c425b86b50d62319460f893b096612d41768789090610c4722c50514ba3172241c2e911c61be42414e4381d60d8a60fcc1f17b6) (ReplayFast.packedGroup 6 0x1e9427e8ae908b615d42ab84ed1ce6035c2da8e96917f39bc45f8a0b034e247c5b780a30d8226a44d681ef0f720c8c1ef8caa923f08fc4678bc0917f39bc0a388be920304341b383ab12022cfc4624901875639bc45fcb6f167e22f2086c3670dd62744305810c82ab20ec4668b2f1152104445f81550f7f033c02781b902310d9e3df8366919f18445b747bf8dda1b940518569127e1d8670789368ebb195c769456989a22c142d780f31b4213f46d786e30e4a1d743b08c2d1ab23b721b3c0a30dd61ba472c82cb8c220436500870e81471bac37386e5173222b44ec80f301460434478837304663bac5cd836315b20c5441b805304ba080c487410d8dce0b2c086422786e23b6c11b8ad4821b028c71286e70dd627645cc80f30dca134427e859109d626f4086822681471b9c37589d9173203cc45686e501460dc41b388f104663b9c7758b9b06c62fbc18a80551a6e3ad441b43678dce0b2c3738b9901460dc437589d901e6009c08d82278dce1bac4ec8b9901e61b946d080c71b5e265c1b140a38dce1bac4ec8b990dca0d9c4fa822711e2028c165c5051c55089e07988ad06e608cc30c8d671201028e37380a313d625e44e5899d0dda1ba435e86c10c1607bc2b489cd13ee1e94191845b0fbe286c50687a110be191c32087350e1e14c427880c701ae034c4d88837119e11bc0e785350f7e092c40382cb044d15a637380a313d607bc30585690dd639da2b4c6e713c61b9c5da40a38dce0d9c4fa86eb13b22e6407988ad0dca185445588f11dd2278c26880a309fa08d42b48d891d55028e30a80f3115a13446d084fd0ae215a448f8d251be61a046c4864b0d6608dc05186b0923f13442c78b55137a1152455c3730466359c77643678dce0d9c282894a86cf1b9c4bc86eb13b22e6407986e506ce22ac47883730466009c480cb9b06c60c5441b48ab8dce27ac45586030dd6276443481ef123e27da455c6e70dd627645cc80f30dca278c77786e705a221a40f788ab13ed0d9e1b383df0dce1bac4ec8b9901e61b942d78ef10b02240447883730466009c776ceed1a8d240637389790dd6276448089cd13ee141c3fd84d11a793bc637386eb13b22e6407986e51c4a3bbe47883730466009c5e48eed9b5e0d8a1b3c6e70dd627645cc80f31dd623c43088bbb06cd3bae1b9823306b90d9e37386eb13b225e4168861106ce27ac43481ef13ee22ac48f89e291571b9c37589d91d762cfc46743678c222e6437386eb13b225e44e5899d11561b942d78ee913c624044fb89b1009a079c48785af01e613446d084fd0ad23bac2ef83671b5e2c162318b049dd7174c2e686531be5240637389e30dd627644568b990dca2402774c6e71c392c3e7338b010db603bc5874ee784660d92616c4ed09d630b47344ee584660d941324ad395a61cca771ce6909d93b860e281b3020e020c11b835c9dbf118c10885d09dbb031c22a4edb838a06cc0414ed98056374276bc0f301c90b5630c82d49dab1c9c2ba87648147028c0414ed38c2a363435886b3161a3b4605184c89d9f08c40414b1b840a2c6a766c511167d3b2e08d812101e201540414ec987d20b342154ec78372020a762c00d002a005c423483f8a8e39a233fc3c10e91001633f8005107d223e48286551ce51f0e36d86d906c21d8427e47ad85ea281a364c23306e63b0404186df0c8b1a4c75742af8d62092605186b2835719942e841818e4e39a2026c3ad05a21af436083230f7e223c3ef8a1b009a1e843fe885f04921b24399863f055e060432287ad150e1f0c6b981aa9ae31ca41df8d709d8708d42f44ec19b9e2fac0354ebf970e39a23d2c6bf0d821e9275ec04f02413aee1d581a7111d359e029837304660d741b18dc91ace2b6408b4eb98c2e291275bc053004e047456c8eb5806609725b2c6750bc22d943ac49018a9a24046aa871f0e4239a26b8cbd102a91bc66b886ef0de2274a759c71d0ee61d923e2c6870f893ac62688a4510aa02d405786e319ea34843928ca68f8b18643e24eaf88d217b273ec53f1cf93ab65db89d50c321a1c2f34d7f817613c23e2c7c51afd3aae2e28e789d4719a44814e9f8d1a16d42f6494b8e1e183c4d8483b863a3a7c41d83ad12953a7e7518976916b3a7c1d5839f11693aa63ba871d185d3a9e007800710993a964eb83a712a92cf618e86d70db21c743948b3d12ee20ec4a54ea3873e257a750c5490aba329a74fc94b074a22da74ec6e90dd6274a5a0c39d0e961d2447a86551681372636f82330bd237246d74e9b8e4a2e1a63ac725170e192c63a831b04f93a6630b85af148a3a343714e979b5e1b8a74ac5571ce53a3e74789e70c1226b2748ce911d1e1c3a749c41106260d9a748c9e71c9e26b2747c60f0c0626a2746c2331b5e351a745c79510253a2611780829d0f1c9c742ce690b9d3a0e1e183949d0313643714daf862e36ba73fce7d0e4a1a343b24e7d8a96143c2e2800d002a115452e4e618e4a398273dc015003139e62878e691aa930a62a585a709d213043708c29010539de4ec891f8a9a1344287891e9cc715447314e75801a005400b884e92031534268850f0dc624046aa4e73802a003400b885c9ce3114c2e74e6f8c26182c4d44e6d8bde39042e785cb0d0e196432d8cfb042b003410a4e6b8dd6300c73389d49cd3118c22f848d002a)))) (q (q (q (ReplayFast.packedGroup 6 0x1ba4376800512863a74025c46b1b410016376831d0dca028c026824b0112300c46a88810ade144c4c98149128a00141bd877b03922a4c2d28493099601e417887b51d961134200816d0a9a035c1ed8855045a012a0a4c5130ade1a1c30c87771cba1f1450b876b0db20b045ad8082800b02243768149128224c40518c03126e183c1258513126621fc37486e70d7e1af436084d102aa251c54186430f3a2edc432885f0fc620b4192832308ba170405d81eb08b611b42788a6f1a32152c2a7853f059a22cc65380bd0c4a00120aac71d0ee6352a0a4c6ed0112028c02688d5049616bc30b8be918061b9428989930ade1bb42688a6d1d6203c40fc8bdb0b9e106c22f87a508dd022612580a30dca15a411980890ade03cc1b985131b2902262b4824b01461bac37283730292275404484070ef63bac3da8dd301de1b220a4c37304661a1c30c87771d5e285c36f8ec08113028c12586eb12da05544c288950ad208cc35f86bd0d821b9404483df0822365c23489a51a8e183c4e887c313ae1e7442c886510be1fbc40087e3105a0e0c1c0842d1772294c22e80ab03a6052406047c38146092c3b9871d0dd61b942b4823308d2351c74f85150a9a28744dc84d31d4639d22b4c24b009a028c37588e50a0f03cc2b785130a0d092e376824b127e028c02688d5126e1f0c4a08b6f0c1e15a44a247db826602e22b4c6e50d0e29c411686170b5e300c37685111d6215a42ba8a6c8f871bb4125893f0f8624da2b4c68714e208b42d7861717d214442688b0510aa36140638c751dc5092e12582330fb61b9407983730ad1092e3ed804d11ce013405186e5049623a43e188de8fb71bac02688e50466028c3728a0108d2351c75689d08f8718245b7456997360d8c3708315059703cc2888da1149a1152086c6df1d723a32044c6eb009a2394119837301461b947758dd316f203ac077884f0d92314c481404d8112013405182cb0ef61b94601856f0a2607245498d231cfd022602680a305961dec372840706e202240798b330a261f0a044c04d0146101c37386eb059602243bd86e51b6a0dc46e981c908962c3c0868e610d7a1b044eb8e7513aa345c4e881c90ef6101c6da8e610a2a1f6c7348d9f0ed215cc614410d86e2374c1ce810d088e03cc11342cb8dda0b2c49f86ed0ec10b2e02680a30dca101c1b88dd30ad2028c026840706e2374c37586e5139e0b2c36d87250e4e386c1af8e7501d608d423e846101ae205448c8505199d205637580a30e4e1c9436b823f063a26947368b6e8597013405182cb1cd515a60798e1b044e0d9e07985111b42009c6d7424b8a2215a2086c9d71d4a0ec4461890303762fc2044c04d01461bb435f86c1021a092c1b388151282182c0f783230fbe28ac2e1863d1aba022240ac0a30e3a01343ba86ed11ea204e1e68aae86cf028c02687750e3a1b9420380f306e2399c5788e1b06ba1b842f08b951c822eea125c0a3009a1dd438e86ed073a2d0420383711ba63aa2086c0a3009a1dd438e86eb1806101c1b88dd3185e0f34481404d809a144408641558dd60eb41d5839f06ce275a086c04d0a0a38fa026c0a30dda1bac086804d12da2054498404d821a028c37686e70d7a1b043728813009a15bc0aa824b1152251c4a081ef10d20c8c4a28a1b0d0e1ddc72e885f1daa1c9439a8ca70a6212fc2ce48a98146013440ac56f01e6141e2688abc84971b9437386ed0146204c086804d02aa092c4a386ed11ea16bc37280a3132615bc2688a6d160a34f407888550ff6205c3d28e5d08de25141ef85068f4b1c94393801688df2f6c371876f1a5e1a3409f80170b8a14ba125c6e5014615a40264155950603cc0aa404d8dd6275c1d680a30dd61af436086e5009a274430581ef10d20c8c3d289d50fbe286c22d86870f42217c39a870f0a6211a44d284f108de035c063824b109e08742db85ec809b1bac4c289b3112a300c2c080a30dd21b942d78469134a3964309804d03ce240c40a87250e4e22a240ac5af102a22a42b584d3160a1b8c18a8317145122a67348e750cce174240ac5af1d3e194c02182350ba2118c539884e9027043405186ed0dca1c743b988130ade1d943468693102a01040798a5f1c3215042a88ca6902b15bc3b98abd09f6135c0228a5f1c3215440068c1e9027043440980a30ee61c7437586bf0d82287431e881513a2182c0f78a2e902b0434051871d0ee6287437588149027028c3b9871d0dda1b941d5839f06ce15bc3b2868d0d26204c44088b31d42297c2d048138e3a1dcc599839f07560e742088a8b129a32121b3c7730dd61b9460188c3120625542aa8dbf082238ec6da86691ce904361b3810d12de25c43058b6f12cd055659e83ad02a90436086836701461bb445f88131152250449f860b1c4522a611f86bd0d8222a463e89e113b607bc19187a51436116c42f87350a623552454c0f30d7a1b9426888a909fa282c2b081a7120214344118e5292031b044d489af03de345404d48a99cde034c5b78e6f0d7a1b044d489af03de0c8c3d28a1b08b6217c6af84f090270e741d683ab1506233441d8b2f1152034c2088c1d102635c245fc10d06ce028c37686c1120222fc4a0893f03de2cfc1918a0b1d76286c0d382d10ffa10b472b8944917f028c38e823f0d7e1b9407988bf18fa276c0f784d11b42) (ReplayFast.packedGroup 6 0x29d44008af117a535c6100890282f70fb40a381a70756334c51987f90ff608745188a131a6614dc5138ab501c602a40f3802503a202ec2f781190f2209843db809f01ce05ec0e64d67826a15246524b178b5e2c5a560c5f3158106560ca8baa9abf081c19f433786f2082419b4d5d840a37ba61bc4d901da2eaa454c2d9186d18961e88b1f067e29ec45442438486239c080893f0c4a2ad22feca3114ea17f42f54d459a8a1d5a6acc50d0e15090e12183f09a9705d41df86e10db2134c26a845707262cdc13b800c9a1b26643898cbc98670e4c686839897d30c3c2294b3d8b6e0c6459e424384861f922c4c1a7075e10b22b1c5630a121622121c90117d21e241218aa5020230ca6a3ca3114ea0d1c6a28bd29867361c1f68d471866317e0d3853918bd351e69e8a0b1a2e036426884eb0a8e13b424c8d7b1cd2383c38489ab0bde390432586810d623b443594d3d9a72246a5f4cbe9120134e62868b529a47175468cca5b0e112fa60808243154a2fa468bce6f0e112fa66bd84d1160a383c38485ef0c22246c06c84eb09da15147348ce5135639042da86ff173e052461481ff06221152599c5451cd10d2e70489d68487090c1a58abb11c90d2e599824382022a94121834b17d124065ed8b52869713446c383ed1a2e24040d38dab01760d2a68bc9011a2b034c505490187da13ac29889011867383c4d7424397d204043b083ed1866069c1d58a33085a1fec509853704861c22619caa5167e282a572c7e710d617ac572875501c6087433a8c329a230f4c64e4cb7963232dc5814d0d8326050265cc0d5197128d618d8a348bb70c6c0998dfb0029088e11185da86970d2c2164ccf83fe343265bc20d109932ae0ff82131099240612083ad120132960678e4a990b1b546f04c758a8a3a5262fc3af148630221a1c03b007a0d0a4a5c94b19621b643908e6909dd313e39186c8985f00c42324241875a09023edc31b0fb530b61868e368fb703b43ed4c298bd2178c0eb8d10983f195400a800d10392f26332867e9783084c0ff88268fb713643ed482d9ba200dc276410182022a945e089e3115a20b408089e313e226c445fc50d170520b645f882c9783040447881011c3d2ebe1858373138a2ebc5df49c580a600fc06c833b03ee08244e28dd0977f036408e833b1c0601040fb8dd508a613b25d7c0c501d604725cdc60313b52c3e06380d710b904060808b0e961708cc380861715ba2c2a080caa502020dcc3808a2f0fca22fe119870106e603cc45f8b9b1dd62b4475b8454961f2c3c3818a6696cb00fc08e4b2381a62eba587c10106e62a9423588bf14cf28043854a2f8082010c03d807d1ba616a420e490190ca3022363c6c70d8628ba45fc0f317911f965008b528203040447387090c4b184c4d34305860a2412080c10107e30634385430581a60f4c2ad8b5b18f218920c6c50d12cd040658780d907e206344758b0f0176234c18288ef0ad2034c06b80c7115e209c0d38539062a040462783df16450c160c688d307e223ac3808b0f0176034c06b80c7115e209c0d383ab062a04042db8cad07be235c2168b3d1676134428488e4831b2c3c06c8b0f01760fc455287e5120206347078e090e1217bc06980d71416069c5df8ae9060a22fc49349018626383c70487090bde034c505891b060b069c06988cd060a269445fc0c701ae1c0c0798a7f09a2115427e856119f604045b283df14cd0c164f7830517811f965998b0f01760fc4552870301e6034c06b80c714fe1344574845509fa158460f8c29141622fc48087f90ff629d450987570fca1c6c192891298530f7c1f3810112b5307e59e85b70b663882600c8af079e2342587cb0f17d31c2c5edc50d11bd2cce7078b32961f383c5878b339c122692587c3f1154a13cc58787090e0203cc0aa8b3314fe13447208e6f0cb62c145cf81fd08a92f064328c80860b1f8c40088a1132226fc1824b338c2623f2587cb0f13a52536098894c87e32ccc1f7cd7b11cd0c161d583ef03d307a41828d8e87df0fbc3e7842d07e210ca5dfc955195a248245fc3a1117d2ed638180f30133047408d809915ad2d6e2ad83d318f21d325aac50916a52d066bd88d2967b1c8c3714b339af617545528e0911ca2c3e079870308d629fa167c2cf0f312bc62c2842c95d31b846d78b9495ab369c594446f88de19ea557c1f504ba0b64556c2e70105230e49083ab11852a4e27b8018951708bc12e4a7383ee081c42e4a6f867608044824a6d819e030c42e4a4d81aa0cea449c457112528a602a81b9022d28360d68ec6939b374c744835c93731c6c65b499d994a29924c9c65b17ca0a7a33fc7230cfd25360d6816e92971d343a586570f151896312874a923f003c0998c010105246632e8c949203069c66a842d117f22d448948a9841a2172434c3d1120920b670489d89047069c1d7882280af015c19d481592ce11a43048d4712e10fc616783f08f9f06840d2879883d307a418147c38cb6276a3cec3c119810c0e18183228d931d2c3a686258cbe1e2a281c57b0a0517063808db28ad3234c1d688ee831b34e441d892a80af01dc0c681170052015a237caad14a511b606180cf10ad11762698c5e84970cec1038dd082ab0c5c26c80f7177e02e20a4c71f1aa5028e2db8ec2811303340708cc6809b00143e7892c800b)) (q (ReplayFast.packedGroup 6 0x1e76391879c9bff06d46ce4df38efa33aa6f0c46301ae13c26e5c5af0c2a2e7c2e580a31b9300dc2294dc589a639a427880d708ae205c00b4dbf8db21cac3968dbb9cd213a26dcc0d7003136ce06b8ebc995332a43a64dab8ab2151c0974da780a63742109c0d504260cea6cbcab30f9b17fc2f989a885630c1c51887ef14ea31a44028755056218ac533867d0f9a21026cac0f313ad363e1b588b08c730dac3808dc483c718e40f185ba9b0b003400b8cc694cf0c1c38d8a6718d12efe30b8bbe96070db418583d1148e2c0a572c6f315c9264e1bc89929ad31c046c249fd8c8627f2455c50b1ad11bde38088aa84471bdc1114d058dfa3412657c77f195d32263818c8895cb1bfc57240bf875602fa2fec0050bf9015e0cb805693271b444c94241800a09026c2c36f1dc928ce0028a32832b12040ca410586f204126b4c6f51705247e1df891e9acf001c75b4d418e023a62165c4d1059534f61b88ee09157185c4554c61800a318269bc0050e1934a6002870a8a870efc2a148c786f2231a3dec3bf1acd17de00387bc844717dc1114aaf80222aba682c3731d8133b63808ee68f8b1b546e444398df61f121e1c779087103d618b80f4859f0f4c167416b878605aa097c3bf025d334e1bc8e0299771c8c741410d8daa043204dc3af013532261b88ed698eb18546c24c6d8dfa3942627c6171b9530de0e28d36902f16cc40b45eb800a17aa617c00517cd128638184a09857153463a4c1f8ee6398a60dc6fb1da91cee39d822897f71bf47494b358dfa2cd25f4c6f91d3d028e38080a291c716f44714bc18cbe384a24ec49d185d077615d81dc82bf0c2c0af4bbf8b5e2c6a5dec05504b92e9e02080f901052dee0d2843296db0b64041418f86f2063a59fcbe713e52cbe3818b6c944719945118b1a962f199c3298c949627197c33f4af1802a003472a4a9f91fa32a460f4a6f8aa22dea2a9c30d1192154c4844a678702176e0ea8224819323440648bbc8a8704cc2a1817285f709bc17d455382ea3a9c6828bbd041a213409985431bba05cc030805b16521cb409745438a86154c097c5db0e56005207ac0f5025e02e2461c2091185291e53d883891871df446149c980aa04824e2c77d0c36195c51185ca93271b5c2db8e03198d255608d80eb1071231e4638907031f08040c7494b83fe084c00c48c38cae288c6a048b584122f02458c701174d20e641c820103ee081c40f483991a208340fd88268fcb28c453a8c6919761d523edc1ff008d1ef610889928f6f196c35d44a189b203dc27e40db9856128460d82bf148d032645788d102ea032406d88268f231d2c3918cec8c4b0c2c1b58d568bbf19743a741558e0605522a4c669191105ae2a4816a8abb16c42e642cf8aba090e334874c831f03446dc410186f22b2453d8dbb090620da028c05113c61c2c28689b0817f20043f1843303d20b3a028c101048602fc0c78625124601441bc80d90e1614142ef8a6e8e7b21ac51e8c0916a614c40f64625817e063c4f0896f020224fc12183ad154a18944ee873d0fb21fe442c853716922ad424285ef0d3e16fc4ef89db1b0a241239ec2ff07da226c5188a750bd62f4c39e89cf09ea1c2a39ec4d11a8d189655a83058bfe269a0c7c0bf0486063c18289228bbf0de444d80d91bae0c44187885d00a637fa182c37901b21894482418f817e040449f896f05fe0c741f68243134e063c4ab839f154a0c1455a85ef0bfe182430789dd13b6277c2d78a450cae35046c28d8d1686079c1ea845f10ba14dc63680c70fb2092c4a587ef002a1cf4402868116250c1605f8304831f02fc4d38101127e226c1218ab50bde17fc304860f13ba276c4ef85af0cae29145a1885d031e299a27bca73067d126618880c506750fc653d885c8497134c41c41958caa0f0413b8b71052e0b9c03140bf817e0fc20c7c4d10a220c6c076819514a902fe12180bf031e014453341cd873a2fec54f405186f2036428884d109da13ac27b8499049605a42af851d0f221e5436a830d061e321427e83d908aa03c40e6846b18a6177c028424b89a213b419f833914f62b2410386d51c0a114a0c7ca67031e356448d418f820202fc5528d95031e13441f6824b18be107e385850d135d092e1f68a0b01a61c2c28689af15e235a4604418f89a20eb44668b2f1076034c0ba87db10ae2c143de89ae820b03644e28bbf09aa092a05fc0bf0486107c3f2837901b2134459f84ed09d6151427b818f0f221e5436a830f190a13f47028453020a081c6c7825d08d6177c133479586f227145df4791801e30da0c7c18f0af5092e19d8209049513de1bc80d90242046c01f8053138a03b45f440bf817e34f220fc243017e144470485051242269438785ef0c12183c2ff89d113aa2c5c4e9417b928a24f427b893681cf34a46aa40bf94ce2a9459f84d10e16107c6cb83ed0a1a282c0d38cd314661fec01e8a130a6e289c0e880bb017a02fc275854512f60fb466987f9146234cc07184d109e6090c0bd8791007e1edc5d58e2901cd107e552831d048604041d5839f083e2cfc38585091185107e1ce88b1116a1c8c36485450aae27243ca86550cfe1e2c1748297053607d41018bc5109201e403b841f13f1230e1ce88c3120625542ad8c4e9b2f04046cac2710e15363e0908d93013e0732578c85910ca) (ReplayFast.packedGroup 6 0x14840f68e6b93da2fd452045218e4e1c9473241ed860238cc475861b000a1b5c45181ed0b9617340f381f90646372450d885f17121c2c298850514c107b600287110db218f431787331cca219429087e30fa61c2c05d81ec9c6708fc52d85c89c531cb43958e649c4700142594cb19962118c565800c9bcb14344d545079bca0ebc4f2860b10ca20043848ab5000a3a744a189270a0e38042164507834e141c4ee4e0187be39726f2c9e50c1637944ee809b81361c226f2c5071c4137364f2860b0b92249a283c6ed17223a7428389428f4b196c1ed418d8f4a24540c6870b0dce1bb44bc8165126136d637c8d52971b16bc5c64db18c321f144584d4f89b203b427f4d45880e3972646c44d088a07145704c8b804e36c2402c1c5089918ae09a81771186017457641d3855a009440283830eaa18ac0e980ab19152dee156802507ea012463488050eaa02a40e88c8c884b18fc6b98e47150e10945bd4cd78e4a335a5b2c98507212b4e00286eb124123e63758ab88d97075c75745498a9223e2246c48d002e003400a845308ae13a2363ce5b0d8e1b2c5694b1d87ea3512324c71b0c91152632a8548951f0c3c58e482f8e5638a23e0c4d1105d0c0e2df86410c8e0c0c40346378fb22164735832287f33a3c38442d38dfa3a220c2c3f9070606143ab42cd85a60b343e043d796ca353c6da43879ae610ac21681a108490e1610282e90cb60cc430d8c130d6613146f7889105320a7c31b82bf07ae0e1c1c28a8f0d3135b65708bf897d309dc4be829a96cb15ac759401f86160dac00f483f907e25c21fbcc4711b10ab61fb8381055a1d52557c91515230014623483f8e1218244b347b78df235b23d2c00512ce191630987088b93001438445bb8e461d2a271c72b18650d7e1158aae8663186c3db42178ff628f404d870a830301045b24169846219120b2c0df06160db40b2818109de13c428284d106720f3c0b441818dfa0c2c1b68dcf01be0cec0b2821703fe17246e484d50301085e06f830b06da0cec01b8339079e0eec37e8dcf02ca1274232847f09220cc42dd821706be105c506418189de3a6c0c086e282d31c2c375890282cb0db437e830b0ab2151c0b286d91b0a137426a84d11d5605a42a780df0676373c6eb86fd1b9e138c66380290241138e0eb846914022fa452d8e7c82cb15642a386fd0616037c0b28e9b002a36140068017107e115428284e31bda2f8c7118c070031138e4268bbb0bde3a1c30088b482cb037c18586fd0a8e15646e68de51c021e940b2833b1d52138c75647a59bca1e947198a911b09380606f8a5b06160dac7004e33909a17cc42347a58e4a1e940068ec50be621326f2c5ef1aa600546c2800d002e3b1436b84550c062f3c6f24dcd81be0c2c5dd8ead1c6523de47b873482cb3aac0b285590a8e153c18580df01ea2a846e680f70af13ab606f882c91ef1c6447b4eab81be38f2754c0df09aa13bc06f8e3d0616037c0b28ea781d62a8273ece9d0e1939c603d80f508a52c5658a88e49c47151c7114d538e4a354a6e6c6fd06162a8400a834f0e4a1b8c319876e8b771bf4185823f06d6373473f8a0c8a4f15e4293848b0b750cc637e830b02e205e45b983cf06620d841b18dcf17d6075c10b824f04a20292672c2f318ae072c5288ce50db637321afc1d703b60d7a0b1c51102c538660e38edb00a13816185836906bd09360f7824c8a1f142c57144398a1e15bc2688abd0df6381468e88b91cfa38642ce818b08d6131476784388cb3196435d4ce7878219fc3a5854519cd38462a38e10907f13b441f84ea8abb194c2ae46a3840a1a8c22c8e709d4b1b6c3b7478f862e1e3a6d6c5670b152db66d68b6d04bd2f0e1f08bc3147e162271dce691c753a8e5c48a4b0fa53a860fc825e9d0f1b5c7434e2d8e3a38b268ec50f1a393a7e0028ab89d3305dc04a81729bab080474c8dd485eb0bd41748e99801e001c008881e9937339c64d864d12152b163b88ac489af135c2ba84fc9d2f3a3c3864a9f91fa19a454f4e958cbe2412672c6fd17d62a3a497c2ff060224ba64ccce5193219344f34e938aee1da2746c1e718262422744c41106bd3a0e52187329cff0c2c6e7836b10ed2c365868663164139ee3b88d109cf3255c1f0893e8b7716ec3714e538c6e0afc34a4d85891a00546c24dfb8e3a1ca44af4895936622526f2c7250e4e00343d28e7a951f1ddc3b487670ae637924c2c529151d22564c28895150d032641c80c8997f32fc38989c69bbb1cac7294ad58e5637ea461c17702e6018402d8ad48eb73774030812e87ab1df432b88c3138a186c51183d50eb539de72087089cdb1c842a08df29cd716fc5024e678c121cfa731c6e71b2139866c889369cbb0c2c1b68b929cb3142c5c14e578dba16dc6e04e558176289a729c631073136ee36c871f0e4236ea728c71f185532761e88c9c99f30c2c67c4e4b898a167a71fc30f10b938ee32c85ca9c6f0384066885c9c571cb43714e298e5a39a2267c565099e20625a7c4d1169e2e1c73c47e58de61f92709ce1309d5389606e81789c47156465a4d4594ea28c438d8d450091387e24e84f09b8326f46e04e1389d226f4065845298bf0fb462f4d2b8da634aa680c0e1019a0062572c713000a1f645098a751a022b92633c5b118cd380e24e846509360a62339c7230ce5))) (q (q (ReplayFast.packedGroup 6 0x14a42928395137a2bb24fcce6513f209dc5b242ab908227b400f8927000a1c240ae8423020a277400f88a314b60aac1c289e48cfb071c57e415d8cfa24241e08723020a27742a6815d198216ec4fd8773148119f64ad8a1d0cfa27c408289dd0ee6242400f89270b9227b408289dd0bde27ec3088a2311d5287633e89f1121204144ee87730e3a197c50e4a878bde1acc1748a5a94df0b7470a467d9212007c493810513ba14542a6884113da1df432f87470cfa31e469280bb033e32b2526c2c50d310f5e08283d713b91c16484810513ba1e0438283cd14de19f2403c1e9100d28fe00f8e6b124d1c1608289dd079a203c53787050e95287e2868b8e933b1c6c5bd48f7879a1c8c5f8801b1db5230676d8bf083a71c6c0e9489f93da210600f8927000a39f2410c3fb06260e4a407c3cd1bf11f1e02a87c7062e34123ffc3d314d506ae10281aa820f3b6c0838ade8f8f1bf41b988a300a601544268beb16f11e56226844705d62b8238ac39d0e961d3c38a867c8d930c041d383228ca314346074553888e154c2264637826232ea2a9c2f715c1141e1bd8c8c885f0fd4158428d800a18dc384421b9b5605ca017c28d005e086a1dec36f05e61de462b86fd0f6a3b6c44f8d048777014c6e1433784563a82194c4d10a2213aa125c0bb01ae0ca45518a1b0b96217c6fb41e3803e34a44934105803e249c6f28d28803f092c08289ef0e460ef400f89430dda078c18683bb066e15142ab855b1cca242432a82770cfe30cc0668e3500a227943b88eac866f04144f7824b077a0eec39181e3003e250c48486c9158a1e7419b89ec8777242408289ef0496347c2a6851514c23ac219bcc4313c90416125810511920eec19b855313b9041606c81e312e604144758507085e092a082c01f12861bb4385850504960c340824337866e24242c0824b0772007c4a186ed03c625cc451805106f2347c06c872911d63ac410785071302232469a8413141a247a19bc24b12120ee419b46258ee22c222e2c1231541092e4ad862513ba078c4b9801f1286053c4f785c513ca153428a80d914c2378427584f11b76092c42686e11be639a43ca86210ca21f6a2e2c0d903c625cc00f8943029e27bc2a6801f12861bb428a8a6109d61b843ca85c48c4b3794312479b8e362a2238ac66912110f5e2a885410cfa378c73241e386ee078c1eb47058a82399233ec7210e3e3992312c01f0862250a19bca7b1d62324c19b833e8b8b311c47545218e321c4c4ad840113e111de37d876687af0f5c53d884d01c211dc19f44bd85ca24221cdc44d088e1014566433781c2213200fc39b066e0384066884d003e0da41ebcc9312110e6e0f1801e866f007c66881e3878a2422068c51101b22ed200fc01f12e60c2c0b288c9066e03444f7850711d60dac0f140d1803e03444ee854d0ee61c7433e874a866f007c37e80d113ba0cdc2a687730e3a307c71687470ca20f5c7324337803e05941cd8209066d0e6e475801f0dfa03444ee830b0736189474d84bd01c2033442685b30b8a1b8c274845f0a4118962688e9d1a3112f674d82a88737141472642a989d613b429f8e68803f2e4415480cd0736007c68c442f9c6a24221cdc2a9019a2e441858e2111d60dac217833a85530364185836d08ee0cea068c58101a21d4475440d193e20344312830b06da1bf425e8cb71211034637e836d055223240688eb3097a11dc185833a855327bc37e8973073623ac154842f84022422154c36d093225cc4f7836d034e0ebc29c86fd073623ac1858d0500ee01541548a4d10990aa637e8b7905520d7c1ef8411059210bc51f88f6866f0c2c682805500ee0db437e833719a612644268b7906be23021cdc36d061608fc28384bd195612c20f1c4b106d60594104820103ee081c4268a7b09aa0f6459a8c6d0166078c1cd46258c4a242233ec3d1121112f61b6830b002603ac4ce836088ef3ac448442a986e60c541158bbd1a09011e32d8046834b1d44382842300a2160421381a1034a1c4c3828505137e228425e885914ea2f4c3aa82a90f362084420867d08ee159428589aa897b0ebc38985ef1ae61cd43998531091e18f4484804713ca1c5425e40479bc2298442681fd008d12f64df899108f20aae30489aa844b153c282846b1356142c30489d313ca034c6968d2f18f22d3a0a7c9bf13222284048c71907460f8418386ed0e121c2c2ed88650e6a1ccc24780010fce28c43f887f907060e0421685190c52161c0a5853c80031c641d186ed0e12176c43287330e6a123c1f08307068e0d143e487f90ffe1fbc1c18381030602b428c82ab03aa18a40958a1f00422a1c5e1814b029e1f1c4078001044a2f9c3098245097a02423e4c3e1060e1bb41a283470e320e8c3998501085a0a9434f8245011a05fc50845db87c20c1c37688010fda1fd4280842d068a0e0467e82a5011a09143e485da9d67063c4844eb1841a07ec4264a638706298c399454393de0e741d883a717ba2424464895b0386032e2a781751c4a213406585429c4b01747124ead957227b2755c6430d8d3aa65c880509d131c8c4f78973075e07b44f28e6b800a36444d5472b800a2ada0f6c00503da256c394872d0e5638a455b86d71c7639aa0f6c1ed08be001436c86d70e161c2428285ef09d2127c2e54e8793da39f65fa870883db) (ReplayFast.packedGroup 6 0x1f9400d488d9b36006a444ce57003522065a8801a90fb2b9400d48779b96006a429cddf003521364c9801a8c7318e400d48419b1e006a40ac8b10035201e6f6801a8faf2efc00d47c7967a006a3e2c81500351ee6585801a8f5b30a400d45c18b82006a0a4c14900351d76676801a8e5729c400d410d821a006a38ac75d00351c163e2801a85ab0b5400d470198ea006a37fc7ad00351be62ea8b908de3175437846f79dd6006a113c22700351a66590801a8d2b350400d46939a7a006a347cc4f0035028e051801a8d1b35a400d46898dee006a343ceaf00351a064e0801a8cfb268c00d46799276006a31fc6790035188656e801a8c3f367c00d461d9a06006a30ccd890035185e5cf801a8c2b1ee400d45ed9b1a006a2f4cd7d0035179e5f1801a8bcb2d3400d45e3981a006a2f0ccfb00350b1e163801a8bbb175452d45b7979a006a2dacbcf003516be5a1801a8b532d9c00d4237846e006a118c2310035164e2f0801a845b08b400d4235846a006a2aac6890035150e2ee801a8a431a4c00d44c18d1a006a25ec681003511ae347801a87bb16dc00d42338466006a1ebc6f900350e1637f801a86a3186400d42b18c2e006a154c5d50c3d092e380801a847b1754444423b8baa08ea112c5d50d2907b62ea823c83c717b400d41a58bce006a0c0c5e5003505762f4801a820b178c00d40cb8baa27ea03ec687003501ee2da801a80eb16bc00d404b8baa1a62022c5d50c39010e2ea846a8083281c00d403f8c2a006a00fc5d50c41004632586b0801f0bcc30d86ba800f003c2188006801f001c37687090a0a0114020888d0a1617fc44b88a30dfe29fa003c88100fa01d41bf80070dfa01ec007841d003d003e0078881000e1c0400d8703112e057460a88a70096220400387010036010c01f85ef0c022a5c43b400f86e22202003c007019622041b8887d008a368444b815d1a51001e44080070ea2041451740078022001c0078837034a226c0228d1d111a225c285879f0022001c0078837008a347444b888d0a16220473f8180834b22040228da11c12225a0aec03f00821414284811f0392226a065c881000e057c1b48dce80eb220403e807b00ea2f7c065815c830334a443e415d8082010c5fd88ad0b5204161b986e717da1c22065c88100f601d403e8bdf0022001c00786e50e06225c06583df07f60d44429810515762172082c8970022001c0078d2d109200fc0208515023e06040cf80bb01b221f41d5842d1676142c44640cb803e2202025c6e50e19007e6e9870100361b941b987d710ed006e00d89730e0a007c49380051a3221044f6810513ba006c4b981c90f06012c4d580cb1696131400f892713de057400288a3047e0dec179844b07be14845f78ae11062250c4ad892f13e2078c158850b0fb20a344e98a2706461c244f284d10176079c2f78c670551012e00d8973020a277442089ed0f06007c49389ef02ba032c0e485310a7e069426088eb06f60bcc025844b0236250c1ef852101c61cd459c85ea834b14c442089ed003e249c4f7815d0196001445180bb09ce069447587090bde182c4f28e8d0495069608289dd0a7e14c400d8973108227b43c1801f124e27bc0ae80cb03920dec179844b0a421cd443287e30096289c4a1404b803625cc08289dd03921e0c179837b0896228c672840500962fbc2bf867c82bb04144ee801f124e150c08289dd003625cc3c08715020a277400d89730f020574475839d003e249c451855507ae23244f283a51212256c47b8c4b1285057600d897306f60e7408289dd039212f4226414f86f60edc646844705e22b82065c01f124e1414694401b803e249c00d8e3311d5006e00d895b003e249c0ae89ef020a2774002814f1286032c3e3838513e20f9c0d287090e16089446440cb803e249c0028aa50036256c0ae89ef147e27940a789431212081408289dd1146032c0f6438582ba28fc4f2801f124e2424211810513ba0014451884113da1c243858225070907b61b98dff04c6099c15a8aac8197007c3958926808f00146c8401b9212006c08289dd037a0efc065401b8846057400f801b07ba227c00f8927000a011c11f8d18808f23ac00f8927084605745ee89ef020a277428a8a3f13ca081430d865b03da304c02384df1bde173429f86df1d7d130600f8e33124d0aae6b9863f1c8e284c403401b9212232400f8927020a277400288a30036120415585150a9622842608a4d0e122fd44f68661150d13065a381c7098231ca155c423020a277400f8927114614542a58e8918720aac181884d018e260418d8393072a09bc0598dcd14be020c08c805511d50c0e06b8aea855704144ee85151bc22984426401b91920574211810513ba228c71482ab0b26228428a830313e21e1c0d283ed12860c4c00d8c1d072a297c732813b0a7e392c0414303820a277400f8927000a0c0a450c3df003e249c08289dd000a0694181c7771d0d06960ae89ef003e249c2118bdd000a26fc4c888a113e21e1c389869b0e1206943fc87fb14ea284c51e87551ae6302450286270a760c0c23c41a5803e249c0ae89ef08462f745a98005034a1c222c9c2ab02ba27bc00f89271192108c5ee80050ac2164c1ef875f13e21e1c5e9869b0e122d4c4378801034b10b40d2842a8b270aac08289dd0b1e164c71488a313f2)) (q (ReplayFast.packedGroup 6 0xafe4f082bf07ca106c48244778e4629aa20dc69b0846001420d872319ce1dc4028441b85d2197c34d84230dba1d44665871d0c4a382c615855717fe1a0c02184c900f201dc23b8dd90af21bf420d876a88ef11dc6d08a208dbb108c338c00500a119b62f985c887cb278421182bf120a197c00280510d36332c38e83d70cd90afe15f89e083430f940d0842c8cdb01f41a887670eca1acc157819b12860adc4ad841a8cd708fc3008c7d00fa1c52318c5ef0be6178a317c37b000a0f7c630834501c60874204883113de015408f82650a0a17bc69b42bf93be116c15f45c785ee111420189ee8b770edc2834529913e01544c24527930a112a1dec40707790bde1b88447089a0bdc4c2443d86f610f44f284e381de0d7222dc005154d0b4e18c8d26857f172430189db0fae241215dc373102907a60778082817f0eac3f180bf03d21f3a144c0d90651062e1d88c80813f111c15a818b013e020a13fc795145e06cc4c9413d85e21db2059ce4111d902c600283f880b3004c1398175186500c64ae8975051200c405989f504fe04f436e805901ca0aec00c80b116aa29544ea40b1803222ec05882be857731641ee413d93ce332464c85b3027a006213fc28913ea25744ba803119c21b9c02c872301ca09fc5aa89d484ff134437185bd070a032c384419186ee2e9209dc4d1070a1b8a059c9f501ca377452686310c5e20844a286f3091604ec05880b3186e050673b88ec827700642948c3281cb0c6418d8018806327d431e897504fe03943178821128a00c41cc8391061a0ff447583ff125205044f9813b0322277c69c89ac832324a437082fd0012242428a8d2f009e2c1447d837b1196279c7478c190762396a0a0c0e50916326a018c97504fe03942458c9b006101664ef8cc50a9a16ea018c62f1042251431e89f3129624a417f805908b6118c01b803113ce19b414a897d05ca232c4768c19076231341918a2d0b8d016631e862f104225144f9894b125204ec4fa87130de600240a080590a621cc442c8a3103221b8453e4191929624a45fc8a4d07be1bcc38585eb0a0a038c3df405991ba016452641418916138c3708c2309d904ee4fa80dd11960ec45a28e5481cb09fc4fa89751182297c1c88527005a00cc072847f02760b4c33840e584fe25d44fa88c114be0e444a589290a4e03740048033000a19ac0a081910576208436b86cf01ca0dbc38485ef0b9e2f5a293c3910cd6149c37088dd1336148c671452787261b642934a5f87f60aea4a5c00b00120c34680833d1296083433642bb85762512460c0090e460c0c2dd8821118210ec47583ff087e10f452f804f11f5297e0168033052a242a460c72306061b9c1c986e1154a26f2169c993052909fe4fa89750c620b4c391830311820fec5af827f19c6134c4de850501ae32c4748427f8c62002c004847f0cd209fc03f82b31c5e0502460c8c108fe326a460c6310606338c26989bd0a0a251437980d719623a5a181c5570a8a338a169c97505a618c4335831307f62304181466b88c6126c335430381ae13c42828d0685a7251431882bb93ea1bcc38585050576338c33584d316090aee24f8302851325d44ae84010576251416982890ef6277c376839b9ab226b2003c0070735053e003814e820f001c0834795800e1e522a9c0070aa5141e0038506877b001c1de4a5b800e3862528c00717d129360038d6c8c57001c3154a0d800e2832520c007163928fe0038dc8945f001c64646a3800e1a8a512c00716d9230e00388c29447001c7094889800e222250ec0071b8921de0038876940f001c6e0484d800e21324fdc0071a9527e60038d4693e3001c6eb4893800e224a3aec0070eb927be0038eda93db001c76546ff800e1bfa113c007044d1a4e00386928d1b001c3464689800e1a22044c0070111129e00384a693cb001c56643c3800e0f0a1b2c00706c927760038c3093a7001c6b044c3800e130a4e0c0071a9126fe0038c708bcb001c2f249ab800e34fa4d1c007198d22ee00388ba9327001c5124453800e114a22cc00708b1121e00384868913001c2444457800e115a4bec00712f911f6003847c9323001c5d5498f800e2fc24c2c00717dd25ce0038ad892b7001c5f54943800e2d1a418c007106101ae003806a9277001c5f24927800e2c02484c00714a123de0038b2891d7001c57048c9800e2a8a041c007010514a60ba890a8a4f266c671866b180a29da144c97508021ca40f0828913160e4436a86e106320c6c3b48019130a14a406e82bf9336338a144c97508021ca4144876b0ed2149c1eb428992ea100414481e10a52338c24f849b057e318c27880d313090afe282897508020aec6844289800e10043948983072a1d9c18c82bf17b20a2476d84489183127c6028ce285a725d4169895c857725d415d82d38766242a15dc975000e0c4c1b882d317f2263c59582bb118122ce57480f306e2009a458c0050dda24a41858944894b11842524065926222cc03289449093001c24488491d16034c44948ad800e108c23e8487091212363a886e700a2160428a8c2b0919140e3818b9501e6144c28148a78762289a2eac68b08121daa293c5d51ca505a62ea8526803705a400d46cb8d96006a451cb8d003522866da801a913f36c400d489b9aa6006a3dbc7b70035225e586801a8fcb) (ReplayFast.packedGroup 6 0x10bc4ed805104022b1c491405180a225bc1bd8097012a0b1c028896f120a1de417283c3038a015414982670d5a029204bc2c7120a025432786611ce61c9c21789db00a225bc3bc8831076a17cc52c89a7010617542ba8a48812b0b1c04a86fb139e0f5c3728e59134d0256163805112de1de448282e50246025c49183c506ea0a7c04a89be812f048c21d842f13b60d442d586e900a225bc48282e5058e18c43bc837b077a1ed402a893f07be097410e823d15ce0a643f580970f5e312435b4123858e01444b78779120a0b944188a5901061a2c66b86b702d2048a241c2e5078a28da0b4c4970991048e163805112de20c421d8351008610bc3bc8123120a0b9414c8b7506f62964225825d0106014c089826d0baa36f442e86db0db2353c0b4443b858e01444b78779024624141728a6f0d661aec341843b10622964041442f858e01444b787790246241417282050cb6186c609833114de1acc6f784910d0639cc217843b812e027414c8b7504c110be3938714858f241420682c7124610bc4ed89a70e0217fc2e4438b8de60c1c1d4871915660e2c146442f93c62934559440d93be0b1c4918305800a2b72163c90500a225bc1e2837509060f141008a7282472414028896f05ca0ecc091863f03ea09cc18c898b052e278c37789050e122b3c2f987c313bd048e028896f120a0ecc091892306ea120a091c12300a225bc48283b305ca0354397850713de10fc1378305058e14842aa8784860b00141828708824701444b7890507660b94283805112de24141d98c6f00a225bc06a872f07be10ec20083fb11d6278c3c2893f161e0bfc06a8123118a0ec4002805112de241402a8c37165a038c4ed834714620a3210dc13304350e2e2f9842e82472414028896f0796051c17280d5081a063c25a8d8312460f7c1c589570e320e9c1808123017629b43e981f50fb2286c3f7885f070231444474123860203541d3871907be24141e589891132200c02d8831130a278c49f8ae50a6205cc091819314c60e0c041863d0fe60af450d829703ce1b22572c301074e1c640028b891d46254c42c8a310fde29d45bd480386020e9c38c817902de14c44014ae19d3223dc0b9405180a2248c0028ae115ba277a028c05115ca2412570c051120a2b844918ae58402347a570c2c30b9224141828700958f0014526870885870b0c2e44a498a1e273a31cc0eb166905f638c8a4914c63a0c0be82cc80a318e406a8ac712ae26dc4c4889900a21c241b9893f060a024231cc0050dd21bac3768923139e24fc18580f30c7101463848051058729344ed40518e1217bc2118051120a2b744ef82e90cb62cb412f805505852b76384860f134d2b664ab893f1cf23172161c61b05d2174c45185cd09921b7c2d986b51a0a0b0c0f64acd96ea0a62563c0d512ae108c48289b71132079c0fa82010406081442e892313b6001402886c90fb2286c51887fd10be1c2455685f3127e0f5c1198373158b0c5c7214aad8f921c22551c2770ca60a7254bc30b06d60cea544c24b1bd12a1e1858369067529f618781f706ea0cea53bc23503c929ce1ba8ac694e327c42754a5f838a2722526c609134d0f0e1e18445145f071441845e387fa01d42f185cd145b0ad411c4a2180aa099a50cc1c50bc92786185836d15be30dc4f78985172e045a4a5c6db1c35242667a8e68917716cc22c43fd807e01d43db43b587ae01f43b3438b81aa100446288eb037e0ffc1fe83b50e5e05d402d88bb121205bc48f838b0a46217463d8203041a221c3c24909918a05d453648c180ea1b8a45dc8c511d6016c0ba81bf076a29b40bc489b81de322a447c3a71431177e51f84ec8b8f33d44508e7289ef171c15fc1b3124d035644789e1057e248c06a896f07921c7c3908e731856177c27b88e70c221c7455989e28bbf277c66285de911f13dc47380d512de27844478cc50c220afc49183c91136334455a893e911f0afc49189e101aa25bc1e4874b0e92346c2a2888e913f188c3d6489b857e1efe06c892281ab13dc47389a70c260afc49189e1120a0f4421180d5127e1bb4028871d158a277c621870f13b6330c50080d90cca1efc26f889f0622226a1d0c3a10a01035615f892313c20f441b68e3d1926035244fc2bf124603644f0851109a22c1471f889b8e3a1bec1948b87185521a632b861684270db41858212904314445da47cf80fa1d9227bc2bf1246278443482bf12460de45648a7b01aa13da3dfc3d10cca1d3c660871d0f150fc61a881a481ab0afc49180d507e1120e53d885d14e6120a15fc2bf12091c564188e9301051b7638f807b097a18ea340c24b04661a5426a86808ce70d443bf82f30c9a12f4359462580aa047a26ec37b0dc21b4c26e84e10c4a048402a898500d5189636986e113de0714201806a88370dec1158b7906ca100c4c2832713de024c04e876c857f278415f841a8c2b0f7412583150dc5106e4b786150836239c31289de8cd7010c6d04625800a2a9c38487d7173518561e6877f0cbe327c7288748869b0c041d28322857f278415f88e7069a106e0028396869b3a5448288e71af61a6c21186730836278c666871d07ae01f430a85e90c4a19ac7058dd9127630ac2ab84d10d6e226c264809d1a6e28840508505069a0d5408f46738ce619e4615441b8ea21b721f2c5051a6d))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22541c286f501cf134407346f584fe12ac2cc853f07de22e437a4599897e152c2cc427f9386076c13f8af713651c5612c89a08deb2acc4e5427f84fe270a363c4ed09d20384066854b0a7e1fdc1f7830f114109fe13f89cb07fb076c559427f8a26076c2688abd01e60ff20edc60f134102862cd80a10b31022604481db0d8e09fc48e84d1092e144c2c5c0d909d5076e044827f123a162c4b486e903b61bd22c5c7150d8e022413f891d08ea11cc238807100de01b425684a91d9a0364335837910e20ca449c8c2d034e14c44a8858b10b638e238ac7150a1a268238ac8e10e1e180404446f58112305438389c3011209fc48e847508e611c4038806f00da1bd2363c6c713651bd62f785f3195e33da363c08911562682338c6f50e19198645589b28b6f153c44a40899342096448e86610ce2272c1eb871d1342096448e847508e611c4038806f00da1b1c37586ed112a24e418584d10b6e022471e46c78ce2272c38e89a10e2a346c3a4874b092e15141f7864d0d8d1c5633889cb13421dc421c86c7943e270a338c9a11cc619c2339c60f156519c623a806d00e211c4239806f19ee268437386710966270a338c9a104b2247430e88fe8cc30f4447f4649892e1d2a0edc505079211d4239847100e201bc0368509112a03640c8837714f2134419f84ed03b628fa318c083124e155435c45f58de626721c3c3af070d17a61fa8a668bcf1bbc5c145e38e32298a156c71b0559061638d81848bb311fc71d409586f60252020c37b008113de1b884f68a1f17d428745d586f6297a09ec1c50279171e37986488b8b1bcc3cd400786de001a22ec54708b916d603c8a5a8b4f186c605440d8efe10322c0c5810f0916962c087888abf16042af45a38b021e2a2d0c5810f1913262c084c8898f1604263457b8b0215ea2bcc5810af115f62c0857c80a31694028459f8b3e01422cec5a300a1166e2d080508b33167402845978b4e01420e3c1c700a1072e0e58050836306c402841b5836a01420dbc1b700a115062a080508b2b1664028453f8a7e01420e4c1c900a1144e28980508b23165c028458f8b2a0142262c4c500a116362cd80508ae7164402845718b1a01422b7c57100a115b62b980508ad715b402845518ad601422a7c56f00a115362c78050897f12fc028454b8a960142294c55100a114563bb80508a0f153c02841bd837a01420e0c1c100a112d63c180508957145402844978a9a014221dc77d00a110e63b98050885f1dec02841c383860142208c78100a110363b8877d0ce10ff655a893887df005c00a800d0fed0f8e1db877f05e6141a1eac73f136509667118258860b08144514259858601440a988e104fe270c1a88259139601f43bb8a17060a11a42da81a50dae08c42f48082860b1ddc21c425984fe054c47089c30586014469485050a1626cc26883d50f060bcc1bd81c90082112c2268d2512720f7c1ce82590ce60c146d4425985fe054c470827f06a200144e38cbf10fa27e44378a2706460a343f680bb03ce26ec12c85a887ab13440a988e104fe00144b483d5138e32fc38983ad10d628f460487330e1214c431e860913762c142d78a610fed0f564b484d104fe0e140a988e105860144591854d14c226f445687c707aa011c4dd4305938a39b473442d38c12143469b42c38a1a34a20a9c0050c8905460a98151064909fe00287090bfe26820aac5ff0e11035625584af0bb102fe0ba89fb1445014602880bf18fa0354384870f156a0014500893f12460c2c1b6882082470ecc13f40d58f7e0b0c05fc123017e277c482865b007e185c34c81fd147e031c0aa8905017e277c091865b0c2e07f401f8699147e035430e8923000a08440f3805105a60c5c4ab86c90fb228c418289e307fa178c10e8ad912dd0c1605f89df120a048c36a865b0c2e00fc03a81fd0d3228fc18b80d50c3a248c0f3821105a6255c36487d90e3224fc1fa87e482ab241405f89df0246196c30b81fd007e1a6451f84d508be01d41f1882f12ae0c1449f8155120a02fc4ef865b024600fc34c882f12ae0c1449f86cf0c2e07f451f8469110239a42968ea687c7241405f89df0246196c30b81fd007e1a6451f84d5134e01d402888e702761b8c4e7824b127e184c1cbc50b16d105562e38905017e277c091865b0c2e07f401f8699147e18744918005134e01444738c3f02a90c1606a8905024602fc4ef861d1246196c30b81e70d921f643f78a3106020e9c38c81fd007e1a6451f84d508be01d418284690b8e278c02483f501c617141c14305817e277c09189a700a2239c2f389e30557184c559428586d20c2c1e28338817f01444738905017e25bc1828923078a0aac02888e7060a248c05f896f120a0f1471b81fb19b60a12155ccd1050b20f449f41a18c86181c0f786c6817f014447383ef127e02fc142890502ca33e44f1829113b502fe06a839712ae014447389b71312226446280bf12460144473861107de24fc185836d01b2208457b89ce817f0e8c15587fb07c6068405f886508490aae51e82aa872f0fbc49f869b00a2239c6178c21072e248c4f186eb082239744e743ef80a220f447343c3874614021dac37719710b1e1d9897d05290a16617892282d30a144be412380a20fba04bc2e705b2020a04ac9ef045e2df456f40418a520102028c40d120a) (ReplayFast.packedGroup 6 0xecc32985b115460a5c2e882eb1121188603a8180897700145d944a7881a168a24cc6031d550be612582330d2a0bdc1588681021a376c26a82b905ea025c31082f888532f243ce85a3092d0e36381898517ee2772131c5ef04c50b8625a8d1282032e74080839d01b20de417089eb09320cec54b82fd061a0c3c4a48961106e014c4d884a704ce098c5cc82c9043a18241c689790792279417989f71b2627d438c8d63097612aa1c6c3e1068a28c43fc84290e1a067c1c644a78bde036454b873685c30de410487af094e03644d587a90de22aaa109c20906f2002c02983bb0426098c17081ec8f5f0ac43d4c06f04120de406c833b0dbe0c3c5228836818b031407589e081eb03ac0618a2901ea020a037c37900dd1e9e24b87468f371a2407587b88cc70a8c29546298a1634da0e0c1c1010517a647583928bcf154433145879442020a2b2c59b0926014228dc50b0bcd13de183871b0bd20e0c3e5851b1022159223cc3e10dda0c1c38c87f90ff61fbc51e838109ee1cd45538ab50c52123c2f9847889ef0ea46b9414b8dda0c1c38c83a307c21c24000870b0a7a1f9c51888650fe21fe439a8381070610b424785190c52161c0a584f68f3317bc51d83508f2f1b9c5e9479592761ada398c1b70396020a35ec64313fa217c39886bd15711e360d58cea8123092c048478b8dd6399a3c4c4c500a11e1603c84c88f0728e402847818df6153c3b4477d876214e44a9477b87661e5422281cb11d50bde12582f68c4f123c31347778e5a04d457047738a8214a424646278c4e11e23a1c0f10af51b3e36787158c2626c2367ce1d0e2a1c2437280050dd61b3c49689d9038e0c2c1b680f315ad1d0603b889a8d9f0014375892d13b2144c367472b81b20ddc08d4715973219144d846f983fe115237ac0d906ee20b40908ed916b11b3e5cc830b06da2cbc0798bb5004e03144cb4631896a072c0db86308d8f319c742467d9cde2aca337c30b04961b8a008c4bd0021198e1eb87ce8127024c12e466181b22a3a2edc6e51732300c2a78515117116de2a5853f194d11ce3c98472812303ac532406d80da02420bec06d02f9162e0368aac8a7b01b42ed400180da0002296c06d0f910b3603682cc884b01b4212438780da0e1a295c06d1421087e036821e8a4b01b46b7422180da0882095c06d025511e6036847889ef01b429e44af80da1e5a010c06d004112b6036880c895301b43d4407380da01ca23ac06d0f4d11ce036879888e301b463b43fd80da25921f7c1d704750f5625f859685ef08cc39542158c1e237a0d5c7210e3e1b5c73483ef0bde06ac2e8874105ed06ae0d585571b7614145c583ee83571c7c39081ab042a32541078c8683571c7c3908e690dae06ac1ea88fc87df1c7c3908e690dae0fbc2e543d58e3e1c84734871d0d9e1b5c1fe85cb0b9e291433187430cae1d04337801508aa0f5433e43fd8e3e1c8473486d70562186c1fe85d10cc61d0400b800d07a90ff615882090bde0ff42ab85c919bd0ff638e86f9155636ea1eac71f0e4239a453486d91b7613bc2558511018e2a4c42742158e3e1c84734831d042a0f542f78b6f092e12ac6dd43d58e3e1c8473486d90bde0f541f284ec87ab1c7c39085ef07aa0ff400b855705ed0f5638f87210bde00542ab83d487fb1b5c38f87211cd20ff42e8803310390ff638f87210cc62bc21f7c7210e3e198c3328c8687ab0f946dd42158e421c7c36b85cb0b9e198c332801704290bde5dd8dba84ff13dc17b4259888e11342028992839b14944b540d58a5614b4371408985e22882038c0cb0e0d01be104849880db035423a847308e201c4037806d039a1af400286e70dd61bb448e89cb112a24e40b28871134202244e384ad0a1a208c6a2896883b714345d141cd81aa35644d040d581aa073421784b513960ff44e141cd8112271c06a847508e611c4038806f00da12bc2548969039a272c28a89c30e2a247412c81db04fe1af437486eb0dda225449c84d1061605943638871055e0ebc4da89ba855f13444508075121109fe06a81cd139614544e181db0e11096606a81cd139614544e185131366268437584b2839b25a412c8ab3039a1bd447041cd81121b9c65f89c701b20de40e689f10e79096638a891c81ab09644dd80d50c12268213ec1c90235035606a827d134109664d080d504b22384309827d84fa2acc4e5854f07a909f623a847308e201c4037806d0dce1bac2db89ca84b312ac13e825906f2247213ec259123a082406c89aa81ab09fc25585991342096448e80d50b160fba06ac4ab01aa09fc4d08259123a0abc330827d13961b9c38385ef0dea319c10488e08cc3268412c891d08ea11cc238807100de01b4285889509a2264458284a701da07fc3fb427d8b62192c12c891d11721a0c39286e50df61dac31d89b304fa142c30d8c0f11c10abe4d0827f095616643b989cb0b160fbc45c83d70df6198213ec6b30fb60abc52782b7128609f22c5c4d30a7e162a3b9cab30dea0de447046f58c26268206ac9bb0dea16ac255808908ea11cc238807100de01b437485f301aa20d44368cbf139626844558043112a13446cc46f584fe12ac2cc847508e611c4038806f00da1bd437286e70dd6272c44a88b900fa306c1f746f5934226ec255827f0c12166423a847308e201c4037806d1cce)) (q (ReplayFast.packedGroup 6 0x141400e8109184d0076020802f00360dcc00e843715b62e4c005807101ae0316063810280e312ac21b837306ba006c1b086d3003a2b6c56f8b930882002c37481070a0a278408b8c3700a6040c062877f00e10316041898106e603d41ed80c509de11947018481050503161b980f5010603145e28481159900be21b801b06e60d84369801d15b62b7c0208b930882002c3a2802f0f721aac133805300aa0444041899b08ca13bc0628103909e207428d8836818b0dcc07a80b90272157a020c4370882006c1b9804104be0cdc13383bb045e01540848111010601ac4f086d10da637bc2e7874508a639c401789810f4901a628e8578808317bc020800a805f00742c084aa8037002c1b9801b005e0974133809506ae17bc08f80418a0a2b8a017c01b06161b5436f800b06e627941b281b301de095c6ce81170082173c0174041806a130a017c2e511e60b942118ab1120e17c41f2401b8daa006c12a836480370c2c18b831500a621440028055130a20740058373003622fc3dc401b812a0c5c18a805300320c5c18a8053103a002c2fd830b10a2001400d884f11662dac289401b8bf60c2c18b83150c522142005c37304661d74005825d0b52014c02a85e5130a0c2c18b83150dee21444238489103a121c23e80f3000a399c73a400b8eba0dcc005805504b61c142f2400b8eba0104119824b06e6006c03c800b0616210406281f7040e2cbc20381028017006c0e280790d1a17bc3cd81e70eba01041b7823304960dcc01782bb165e0d8c1ef8407009a0be400581f507ba1b2c33a8697090218b431a831f06aa141409080d300d21db425c810d120e0ff46ca84298a1626ba1fec6430d42210c4228a75105628f42e18b610d861d546d24355809a283c346431f8576092c0a484dd1bce1d3217cc23306e600bc59782bb080e0134125836301d6006c0e280790d1a17bc3ae8041020600cc51c81208207122422c86970d0d00be00d81c500ee0dcc3708317062a00bc07986f7022e101c0198daf090e140a017c315062e1b7c00d81c500f21d74020823304960dcc343802f080e0d5434b811700661222017c24b0dbe08cc3438317062a28fc00d81c500f21e6c3ae804106e61bdc3da8443005e1db408181210066122423e8697098e10ba081c1030b1a131c24988dc80371a342f7824b06e617944c286df0dc20c2c18b83150dee28fc07780f30106006c17c804d0e0e14140908033103a142c427410d8eba01044d689d50a16043217cc0fd020e13b217bc37304ba025402a8526821b26b4086870706e61ba437588b104662cbc4ea410d86e63a3c2ff88070f360bdc344810d102a11a402a82c5174d0b0e2788df100ee0274090811914c20ca41b880fa80db02c4485806d13e6050424b80050356238c3d38ccd09561f1c6f088ad0b6607f455b85cc80db01b40a0c2c3135902ce319870880db00140a080b1135a12ac0598de114c200642d982f9128a34a4036850b0b9225744ea85ff1b7e039409d42f9935a00141b9831504562cbc18140b3816226b421180050a9614fc67180b3128a0dcc0aa82f90c6a0bda036c995114a2ad42ff806c86072fcc4ea4195838e06d4041415189aa115a059c0b312160bfc1818151064a2ee40ca43038166242c17f832314a606561d583ad12ba232c31089f282a305444ae85c91c8223b4319862b12162654452830500da238a0a8c1e7017618ac485842302a205d41df819505f6039429642fb877e118c02e80391c222a8c0068667094a2ec45bb809d05f50656485862b0dda2adc1df81750aba174c3518ce3063636ac3bb4151804a0c7c05d862b0b7a02cc48582ff0846265445288cb017a0c0c47681f3032a07444fa842907da31fc4f98a330fce1c4c0a88d0a86071bb473b41959196079c315890b07fa27cc471879d0782323c0ca830287fb22944ca862b0b7a08fc0f981d103ce26b448586ed0e220ff442c8a3109761c2438580e30bde17fc282850b0aba0f5c34789d509ae39a2388c9ad121618f40aa830487fb1ce41fe85310a721e4c25581cf09d629846f084568c571bb41fc46218e460f0439787ff0ab6326c069862a81871ca41df80c31a6a250c20984150372247a296c0191b561ddc3ad40b38dda1c2c05982458a1a26b2059c6ed0e16141438487cb13aa1f6453a8a31121602cc1f68d3318fe038c747852d0eaa1d64389856113e6238c122452d843a17bc33a85d7070a1882122c5ef13aa39044768205163637bc64840b38dda1c2448580b31d1e09144f98ccd160d09164528a1b10be1ff4376870b0e121f64518852d12ba1f2c72088ed13aa242c31985050c7e13443e484ea81671bb43848a1b10be242c2988245199a27cc1d687390c7a02cc74783050c6717fc4d642458a621f2c4ea89f50a9e1bec376870b0a0a1c2450d885f0ffa1f64518890b114a18cc4f983ad0a5a1cd44ae87110f020f7c4a185eb15ce10ac2168085048a0a940bf852a8c6727d42f7873b0a5215043b28ce3098218cc6bd80cb163623b23e5c6ed0e16142c4d647c9818e36e23e3c4ab092e29823e1c37b0f8506360c688b68f870bcc22147bf85be27ba23ac0750b990b5e23a82d68f7312d433bc1c9089512be3898bd30eaa0d1c33b8187095e206a3d7c4b515350dbe1b7823315111ea632d82d48d2b0c44740468184ee) (ReplayFast.packedGroup 6 0x34140268e66805b064c2558373005a015401a808301de06d408d4035805a014c0c984ab001623cc01a885109aa369a01ac07f012e08bc18a81f504da07947018cd8805b064c2558373023a364c0758207005a0dcc0c984ab1b2604840e38083020e23ca005c19306e6002c029820b0956035c5828de1024200e426984df0a96141c0e3800d0ca6019a005c5bd001603ac0778109125200d40f44109821613cc234891b0212201a005c10b0d12002c48d81098a163052005c1f70b7a064c1b98929006a002c42883170956031c26a8aa1023613ac08481bd036a14fc0a141f783260dcc25581388327042c279819308d2246c455880683d30dcc17a800b077621420c9c10b0a12040c0778373124a064c041805504a21bfc0f441938216064c49685090dd6040c07780eb141e042c27981f700a611a448d88510a36028a0fbc22f06e6099404b88f28327040c07780eb021613cc1b986fd0456064c041895b1a0a08bc5bc86e110a2014c06b8d65066a13bc03481f68327040c128823303250946492810b0a121bac5774193832623ca115c10b0a121bac5074207822221420fbc6fd12b63a94682419381de03ac1b9805518a60d7c428411186be23ca081c10b0206043437b403988c6082c01c41038206042c119810d9156246a081c373021a044420b892d0326214408185c083d32bec494419386e62b1407a824a82230434003837303d2214418b8ac50dca1bf40638aa10326020c088841c83d30dcc56885c10dfa040c49641118b6a30ea086c37302220dcc6b38053021613cc02680d7022e25cc555826482170434288810a8223256c62988f282170dcc086870301e62b440858111172a353c22b4111821a0dcc0fb8b2f008608ca085c11103d225cc1b9810d03ee2ed4085803304ce17bc5978a3b046507de088810d01e60dcc1a98d6715d107a6088810d01e60dcc08f802700aa2ba4597822f03d208ca09bc111021a03cc1b98513026e2ba4597822f046604e40f4c0830336010c612413980aa071c08f4137821a144c088870301e60dcc0138d67038e0d4c56b4111821a03cc33586f6821b0dcc0868921061603646b8833a821b04444e88469021a201a088c0471349043600d85c882130c5c5938109010602e420786d306c1042609b8b270105041e16c8a8a8207006c55940f5803628ea022c3ab075a22f447e89af0ab61034688401d80a6371a00dc3730bde17e42ff85f3135a26a400d8b2d11f9006e00d820511f9006e029800b103a03ac18b805506e6031c550801b1752273436881390d8d006e02a83730036064c12f822f0105006e075831706e60bd412a8ddb03261b4c06380b880170dcc18a822b03f2310419b82b305ea0ba4077835d081e319c1404007803a006c07f8007001607e412d841b0da60424416400b800e007400d80f301d600a4022800a811715fc28e8985098a165a016c20311e50076016808b000e002c335801d0406240c45588fc8117001c1b981d7064e2794038c40509c5007600e800b0cd6011640e88ab109d00b60058007003a01c4016808b106e0ef40228205103d022e005800703ea07e402283bd121d00b6038801d0016010c6d0802d000e022c42781f5120502560e487b9096a1e244c2408b8a36002a038c02d0016001c1058045077a080c487800b000e080c0218da10083146c481402f839212ac090402d800e0074017881d041600b2017c00703f200b200ec0eb018e0072016c00b000e17bc374802d0da600bc51c882c805f00cc063802e805b001c1298373158a00b4017c81d03ea23f2016c007040623f200ec37315be27bc08b401b800e0dcc1288055130a0d72003c01b06e600b4017801d022e001c1158071018e0102038c66b001500d6494861b12490076003802f003a0dcc02a82550a4d006e00d8006805b001c117801d00e1001e00e802f000e0dcc17b89e5086a138a00dc01d005e006c0058373045e08ac016803500a6045c038c0ef06b21ed4041403589e600d4038802f0036007400583730a36040c4d680eb05e630dc2934071805e006c00e800b06e627d417982f7089608ac4c28359005a30da01ac02f003a002c1b9807105ee112c4c2835900aa00d408f4071803a00bc003800b06e6279421a80ef06ba09546ce80358a0a17e4338402f8f7e025200dc01d0036341420387b4803b002c374801d005e08bc01a837300e2022c07780ff13ca099c2f7873f005e08bc045801d006a03ac11580d71039022e00e802f045e00d44f7822b06e6009c04580c5818e2072045c0711156002a038c01d005e08bc01a89ef0456006c1b98071023e009c02a838d018e213a038c01d005e08bc01a822b01d603cc020c0d7109d00d64f783730baa07a408d402f80360dcc21e8b2f04ba014c02a898500d60d7436880eb01de020c017884f03ca09b4481402f8016006c1b98b2f087a097c2f7825d00a60154682898500d61b441ae80eb01de020c378873f103a079413688fc803b12ac083801b00160dcc00e89e505e210f40778d050456095408b802d81ae00ba00ec04100160074083801b06e6110c4c2840700aa160412e826704560d641ad8045022e06ac01680c7134500b601a802d130e131c24a84930115010600e800b0dd2041c282837305e61f0c62a8984805f010c6d080c4803b0dcc220800b0dd2))) (q (q (ReplayFast.packedGroup 6 0xddc1e28cb90cc229e442b40af823e02bc09040bf8a0e02fa26ec93b00590b860e4837705c200b226bc19507a913261e2802c8963152c67743cb879600b2066c311019a12be5d0802c879b2c4c016427784ee00b20d2c21d03490bb651887ef14ea17d206dc669079a1dfc17680db193d12a60a883170dc512965e3802c891f39240164489930a111223cc2570e9d110632a802c887b125c20d4437901e00b2087c36f0876043a1d1c30707c20e8c38c8001085a14040468435070233f433144358dda1fcc3f787e910b2162a20dcc9f00590bbe177802c86d70c2c1b58d5700590836106802c84f709ec619440f8c9a197424643fd8cd200b21e9c3d300590fbe58c802c87cb327401643dd998200b21ecc7d700590f061e0802c87a30f4401643bd8cb600b21d9ce7b00590e363748ac086df197c01643658f2a00b21afc00b12210d7630d8d5c86b70e9c1fa871305fe1bb45a983830bc6142c3f987f10fd221ac3aa84af0c4d0d6628981c909a21bd2107c20f00590d5e001841086ab01d41c2815d0c3226bc0d588690bda00dc19b840d12361a5437c43538c2626921a4c07505ed0cde3c68b330bd90cd630986110bde01d417b89ac86670bfc3be4327896a18c435d859d0ad6249a0fec1fd00590c7e00b800d002a1152184c7dd0d910be648d82f7949e00b2102c20500590bd635c8161099225fc03c809d03db0c9c0f642b386f60bd2081c42f02060acc3b442f5839210bc22542f1924a182448d42e38e52250c3b742df982600b216cc2ed00590b0e326891885770ecc01642b38ada2792141c53910150a0603b81b30332322a13ec93b110d09b633f802c844714e4111425b88260e4a111c1a7150104a630384130ece19d42908129044509561bd825513de102416f844484af0f340164255888e113420589e484a71dd41bd802d05ca2f1c517844c838313440e0425185ca00b2127c7a70e3e1c8424682288353144c52e41a3834606a4254424991de239476688ae8383144c52041b183620702117c9c1005908ae332802c84170924264411d823637f408e4207800624820fcc23104b9053e3df814e83ef1bb457f41e989a20e142fe412b89a2144c27540ad81b213c2016c02d11f9000637683e1060e1fe451883470ff628f43f78719074600041c187330e6a060c05684790a32123c09541b7801205120c9c5050861043e38e87a6805b00b447a810f086105961618596821f043c01681650e6d043e0c9850b1206134428285ef0c26183c30485ff11a2242c4838385160a0ca4530881f03f2214c11685af0d52043a0c9c1930a16240c286854b0a7e321c0b2890f156617bc309860f0c1217fc468890b120e0e1403a84bd0c321b1c325824f0d65064e28681b70a9614fc64381650326243a0dbc02d11ea2ad428589030a0a17bc309860f0c1217fc468890b120e0e1403a8a4514c2207c42986a70b5d064e285890309a21434282854d0b2226440788ab30bde184c307860911a2242c48382f50c961ad42ff84bc82cb142c481850d0a0a00b447a86ed0a9e1bec52e804302ca12cc48541658df6153c28a88b900fa166460d8c8682a70c241a4411183562302020c4b5088e0104222409f813e1112020c1b7124d00b6020815311e607dc0a988f3008204440c98e0502ca234412586010dca1c1c0f3815311e6010408881931c0a1c0c481824b19e2243c1b4835d005a0c2c28487b903222e14075890b121a0e746678d79120d064e088815311e601041b4819303d2141410581d7066608ac4818509040d08ae26887030f1e177a105c04102a607dc47941e982ca234447e861302a623cc020811106d20c2c5c981e8840f00bc084802901d6207a0c9c15311e601041b48cd119b6075c0c9402d8082054c479802d03ef0364543402d8222054c479830b00820da40fb890b124e0b8c0b280ef005907de47e816511a21844088804102a623cc1b4830b1726082a0b2c007008104460208407121e1b9c0884153800a044647e80410e12184c0fb404191fa01040a981108293141c194411180822344002810b17e623f2020c04111fa23cc185836d01b238f4410833b1206142c088890f02ca0f6431c879f10710446479830b06da036441089030123142c5a9404191fa010438e81ab121e1b9c6c88906808323cc020811109a2240c47e82070121044626a830b06d6375425840918a16303c468404191e623f40a4890f0122092c3818040812323cc0a4890f11fa0c2c37181110122146c085414986161bf4371814901230c2c088884d046602420a4c8fd0bfe0524105c7171205052647e866b06161bf40a4420786161b9437486eb120613440a4c1491182141472789068223044446841f7800e23420a4c615049607dc24b85570a8a321c03d81490cde0c5c479881f000a035c276846311fa076c48341f78c2a13ac4de80c7103d07a657c8902832729ec070881e82230c2c1b680d91042240c47e850b0f3d0426255827c820710bc0814107896a040e398844a812708140498099879a37aa033c3d11c2d015e2f786010f6e3132026c6cf11e100e61b6830b013100d6077807f06da0c2c01a802d096100d606c836d0616015a016c35d06c20fbc125400b86e600b406b80c710a2002c08180ef0221002e01680d7018e214418a800b124a042c27980551236) (ReplayFast.packedGroup 6 0x23c44a4804d125a04dc0028bf3136104066668648809b040402641c38386282a1a6c88503de0d32310c42306f62a5446943a987522bca21fc3df080223ac21f85eb0b02038c31046258d92223c2df8ab28c4312ac1bd862485bf144c2504041896a0b7c02045e9857633cc1398319105e17a401881fa8c2f0c3c72f4517940a1c4c3aa87970a2e189a26cc3bd0c2d041e37387130cea15543aa83df020d112625f836487cb1364460429986f6094417281c513de09bc0fc805305310b6e2c0844884530b6c1898a1883230dbc1e887490e3e1c8411486db07ca155c0c8848c8c3f1e1435a40e181c216bc36f84ae830f061c2b3461d897e1962303c5130a7e039a1f4c3eb07d214aa2fec6750349154e27489bd08ca11fc25f85991a9a165a16fc8eb0396154a04ac3bd05be172c70680331191022e0e48741124e1ee4045809486ff042c49e40c3826a030c017817506fe121a132c4530b9d07b60f682648b73004c47642758b7209d431d45fb8c36319a2fbc4c911b117d6107822b0ba116462938a7b0b22211a2f1c20d0282054219ec5270bc60cf2197c311041a0cbc44945f182a237422f1c20d02a10ade15e82b7052910de38f84368bbf0c0c2e645d5828228fa06dc49b093e13a2016c0db00590d761ae802c84fb09f4016401d803a00b2049c0930059019e033802c8ba72c5c0164099813200b22e1c7a90059030e061802c8487090c01645bb8ef600b22dac681005916be76f802c85f70bec01645a78cc200b2091c12300590a16142802c8b2332e401643b5876a00b202cc05900590b1e163802c812f025c016425984b200b20b4c1690059086e10d802c8907120c0164305860a00b22c6c68f0059162e31f802c8af319e4016455d8c3a00b216ac2d5005914ee712802c8a6b2944016452d995200b2290c52100590cc6198802c8a4f2a3c016451b915200b2251ca2500590f6e2ae802c879f169c01643bf918600b21dccad500590ede50e802c874b2c0c01642cf859e00b21cdc7bd00590e2e2fb802c86ff3294016412f825e00b21adcb5b00590d5e2e9802c868f1c04016417582ea00b2196cbc100590c0e651802c85d7205c01642e99b1600b2173c9d300590b96637802c85bb264c01642db931e00b2159cbd100590a7e5b8802c853b2c7c016429b962200b214cc4a300590a1e143802c852f0b74016429385b600b213ac27500590a3e149802c85170a2c016427b8ca600b202ec05d005909ce139802c84c70a740164253853200b2122c29b00590186030802c8423199c01641fb852e00b20fac29f00590596327802c829f0a3c016414d83ea00b20a0c1fb0059040e108802c81cb0b9c016406d85d200b2018c2eb005900be1df802c80330f3c01640138032004c0598928802700bc00c806d12ea0dec00989f300621ca42008103048a0392081c3d7085e187c08140e580da25d40038d08802701b4009403193ea2d4c0368975000e251417f85c90282232c1d880e5140a21943f1832303ce3a3c2e485ef005e006403a8a450062173a072c5c90bde00bc00c863d1d1e01d45228699006326b4072882f0a1604ec4ea401392ea00640038945029e0d5c4ea83b704a61c8c1bf803100261d32084c5ff156902ce1bc8d31005902061dc802c805f1ba40594019803224a4002839b005d00660408018805f00bc4a28007003100be00c802f125202061ba84c904f500be4ae83070032050446583a504c602ec1bd810901c605944f98719005e10bc4fa83f500921f9c3f88a3d07060534604402f8032098c05d8141119607241bd802f02ca27cc4d681090956175418e895d047e2654452808107b60b94225883113ea0e2c5728535029a14ec1ad4165839212ac24b841102c9098e4ae814111960e941838019064a1f6413189f5135a1bb40e0830284c70c943ec8a31063a098c31782b284c710bc12a81c909560b944f283db0ada125c2cd41b3836600b200cc9750032098c315894484c701b4494820181b22a5c089c201005900664ba806d12520824196895d0282232c28d89450dda0c1c1f08e390ff228c41a3834501c608741bc827b00de03644d6833b1356143400c811304c61c3a28dc06d1252082423dc0d9152d09ee23d827a865b25d4036892906f2146a00cc30f065a305c00c45218b7230d228dc97500da24a44ae823f132a229425580d9175e27c44a284eb092e0e8c4f945198a262af202dc05b00590f8e06e805f126905060a0837906f6063e494806d12e9050606981408293038c07885eb13ca32ca0a0c14912ea001c4a286ed154a05020a4c06d031d05060a089e7029224a41c8c209135505264d680051ab20014385850b029227520a0c5bd1d1e17240a089290a0e29c213dcac914f600620a0c141031f24a40c7802c836706ac40940138ab615142ab84970e460f8c1db81b300260c6413d8016836714440d985d500fe23ac1c841b38a22036406b80c70f92115442881b31b6e1d0c53f41b388b60e1203fc37b00fe06cc4f643918a2215ec041807f09a226440768b5d13060e446db8279001a1152281c5110a0509be137802c8a0713446aa8a61137a114a0a7c14f0b750a5614a802c8407080c016450188a613b2271c9310216236205fc0bf0059137e06c84d109da07241bb872b135603b40ff8a3e878b38d4016411f805a)) (q (ReplayFast.packedGroup 6 0x1240208e6f0c023784530847503fa2072024c1c903760ada020c8df06f6141455980891436217c3ec8a750fde28c439780410316000c50589a5079605246bb404191be09441bd82ff000a01244a782bb0b76010421f82e480930fd40248c69030a0ab42e385c509ea175c27b408985fe0c8c0f38a27017617bc4bd888b0112253c5728531141202f41768858817b2814312863d0b9a26a2044c2ff0646079c513802512f6222c04481cf02ea282c05e81290b7a17a40f983bd1c8104a61a089a91b2e162c1c3408985760d0417f832303ce04ac51380bb103a02240dd821a81130d0417f832303ce04ac40e831b02a20aec51380bb0bde04a40b489a91b2e0e1c14c837b011223aa0b4c35709d62bc429f8523000629544d2412b8bde04ac5828463155104ae2f789a91d1e0e1c179837b003904a62da8d970af23a3a087c91b073a0ec41d38a0b129e06ec0ba80d30436207459b805d129a384400682770a6a059c13e827b1d1d030e21e80c3087611fc1b7824e8187043c06182970329043e087804d087a103c21d8497049e12fc2cb850504d1030e21d810f009a10f42078497049e12fc06186b70aaa12ac26b40fd8dba0a1c35940cf870a11a2061c43b0186125c3c640c38876010c21e810f009a030c2468773179619743d386d9019e144c0958a7f01fa0f52067c10f087612ac2a940c388761204326824e80d3065428989ec80bf3b143048af0809f07245fe402986360c64014831310aa114c37080d3032613b2014c02f019e01744a680690106013c014805f02f205bc291838f061a059c13e831b0626141c1f188fb098e0df40b480a480d300bc02e80cf00be05e40b7852300d20f8c006406980be033c017805d02de0e3c061844100d1030e36d86df025218ea034c313061a00bc067805d129a017c0bc816f06320c6c0278a3f00d200a4291838f02ce09f41c4828b0186141a0b1c0050de62442061c2db035901a603c86d5055e06f40b18068809f00bc02e80cf00be05e40b78523071e0c344a6816704fa0c4c36a82fd0dbe051c1318295058e18f424f82c9001a0a7c13d862d009e0ad4061817b0a0e063431181a1030235ec47741bd80f20abc2a684de818701e418686d5122a295c559804d055e137c061854c809f0174067802f00be05bc1c782c7129a059c18d830d0626020c02781ad86fa23ea0d0c3ad0a621ce443288610fc61ecc1918387042e30620bdc05d005e017c067816f071e098c0bc8523093e003413d829f0c5a0c344a6816706260b1c14a82c90c7a09f41c485310db61b544b889e7128227a4474851918d61ce4026886103c21dbc3d9854d135231343524167812e080c14a405f941a0b7c0bd805f0db60e6c167800c80bf06b402f8167005e01741c5416780be06ec067810305f5017e0dd805f034104a615c824481870c3418986db0daa234c48889291b4624ac49285a10c8604a202fc1bd035a06e4506830d0daa1a2c171805f02ce147413c405f837a030c50681ad02f60c34006805f04f300bc137827c837b05ec0de81ad019e1b8467f85110afa117400684610ab223720bdc17b0af209e21d4c00519b909e6506827905bf00bc02e846a84f306ec1d48a0d04f21b6c36f82df0c7609ec0d044df9286335a0d0c313061a137c0d0418d831a236228cc971075a27a226fc6ed09be183447444df9896310c2dc41a1922225144a38a831282068446a43a9941a09e436d86df05be110431d417b941a09e436d86df05be18ec2208a0d04f206e40bd804d128606f436a82df19ae1b6c36f863b03760ea2235c2030a350ea60b285a082f7122c0d681bd0ea215ec50682790db61b7c16f863b06261b540218db702ca05ec0018ca113a90b7e506868508d635ec56785b8855f1a4417140df81be282a134cb530099085e30286a481a303442fb419f91be143446f850b11ca137c1ac40d181a218ca08ec4ed160a185c22940db81d60472068c3d1042e03441ce80db04d210b40cf80d909560abc21888d4855f0db44aa8e4484d3036c47787191802085c068839d10ea236c3fc87fb00021fbc51e88d507521c2c5a9830b0a621b0437486eb009a0e04472826909a2144c2a782df140e222441c8a7681b7034458a83e111aa0c2c1f3804d042e0344289854f05be20e438584d10dd2228446f8e4f11d201d41578cf50ba2036c65a421781a230041e888ef0e16085c5e186eb19aa235470088e481a303441e888ee81a33004068863f0dce1bac376804d11ca23542a784d101e61462068cbc30a122354472830b06da034231fc63f11ca0364095854b0a7e32d438485ef11be1774307860900f616e417b88e88c7f142c46f45858a0a13ac29885070e6a16145214639924e1ee2319c08111ad18c645a833a8bcf14fc65a45498bce0132294c8790a52150467485490e9118be0de8a0a815f01540578df48c53094431740bf907602fc466442580a611521c3c8df0ea624da15bc18b141506c67648e47084a0fac1c340bf8a0e05d401780bf1446054406e805d0a7613c40d88037056d0f761e58a0a826f06ac1ee404d8c52013438a88f0809b013449680050c6208fc2dc804d125a0014384813713d626c42ff83468c6312cc4d8462f84ae113209bc1370682280c39b4629956a04de36788f11292042c70481368c4f141c50541378d9e) (ReplayFast.packedGroup 6 0x5b60b68a0a837f06fc50541b98372282a0ddc1bb14150d562ad8a0a86a715645054135826a282a098c131141504ce0998a0a86931d442d143458ea2160219ec7510b490cd63a8841c86631d4421043278ea21e1a189c7510af5012e3a8804a85fb1d442bf404d8ede013217dc76500990be63b4804c85ef1d9c02642ed8ed60132171c56d00990b7e217804c85b7130402642cf8aee0132164c69100990b1e209804c8573105402642b78816013215ac40900990ace20b804c855f106402642ad8aea0132152c40100990a7e203804c85331d7c02642978d160132145c683009901f603e804c850f1d8c02642818ef2013213ec771009909ee3ba804c84f30f5c02642778e4e0132134c7250099098e37d804c84b71bf402642558e520132127c71d0099070637981c081730c5c05c4223875e088a06dc00901b5024e1288092848b13541db424383fa177a109c61b04250906389875480b31cb451a402d890200b202bc31900b1006e00d85dc8023015c008421b80da0cc2105c0290a6d03de2d880f682eb0ef41ae407186e201c20b5c4c90769006600c8a0a815b12ac056416788820f441fe8c9481f3042c40384f308d1036e06380da81cb154402640d38e0603e42b784fc814b14fc67740618aae090a014c0610756282c1cf839d0052059c05283ab141600a40dc805b00c20e7c0b3816b0e46108c0728061073e0eac505802902ce1c8c1d68e8b01a6086a0b3c39d02ce360406982b2805301841d58a0b073e0e74211802902ce36040ba879101a6129c255815d06b60ff4641417580c20e7c1d58a0b00520e740b38d81075a00146fd83b3091e31120b3c71f088229aa097c439009900a603083ab14160e7401480a5888211da014c3ab141600a40308723073a108c05281350262020c10580e5809a0b3c24640a58756282c01480610e4605d41d6839d073223dc137808313023a2c29d884880c30eac50583ad073a108c41d817508da00a40978061014a039474583be81cb05d4099813110ae020c02e826f02cd02960ba846d00b6015415981b901ca05bc0528135092633ba030c31d0ad20eb40308c2f13e50186097842310760eac50583ad073a0c74745802902ea11b43bb82b3077e33bc098806104f2020a097c42310760eac5058029075a05d41ce8005063a12042458277077204bc098885700ba059c2b4827d167d08de7378ab4813f0da41858e05013e0d8201ec4810bb100ee01d803d097621fa10dc3d30052082c1598083128618da0d1cb63068a0a940d14217847a094a017c02f1415082e137825a8137219404d41d180da0d4400e417f81c602ec63040a98e261b9c1f6802510ca21bc28b8734804b0fb440087e30fda2d242168a270a6e17ac573808d015200940bf82a503a211ca0ffc3ed0e261b9c5a48c6b0d3a1fe20f9c515009907860028719060232f20eec6cd0e65075e002871310960a320e7c54f0099073600281bd8d360fe20d6c7190ff22164216842b0e6a223c166853308e106860038941034226a469c862b009f0bcc25a804e8343013412a842f0ef2064e4f388731351062e1e4833e82f7082c35841798dc20cf20b4c4eb1a860cf20aec4d3095614fc275414982f2282a07bc27b0b5d02e607b84d101aa073405c84e5094104ae25a86990aaa12f43988e690a7e0c9c26280830ad612ac2cd4049945a187c11c403783ba18ea008c0370bde184c3008e6f12ce012472089af02521dfc2f68657066e117c25e820b0021012601b861312ce04ac024891a825739042f78601069239ba024c04d00922d4a01bc6130c1600dc4d440bd80723914075808b8baa178c276404580c2282a01bc6110c2626b40268045084600dc18e86010c2626bc09485ed011621a201bc037017a0114300824b09e6184c21185ef08d226bc094891b1102129c19b4045809a1c4c3008075017a092c01b84f30dce184c2f78e4108d201140518105110219d42ec8af109a604ac4a783e70eaa1cf406b80c482570c4c71540bd8c2624dc01b8003017a04a63098e41018626ba05ec04d1cde04a409586110c16180430985ef0846063c1f680750dce25ec022891b0482219405e412b87da184c4378241123604a63008334817b145c60440378c16184c4d486110c2626b43008037017a0d4c30985ef09a201d41c2804d047e04a409589af06aa17b432b886908be1eb451682390b26187a095c07507da1c4c62f804514162d4c069873d0b0a1e5a094c075009a030c28989af008a01d41f682f709b2246c0f3887d0a6d00de30980371349043e2a38a0a806f1804125860b0c2617bc087872f135206ac72083550bda21a40eb8037147e130c1f2410f8c16184c4d486010c2617bc72089af00ea011402682f7077a13640fe891b0d3216bc0f384c3027620bc4a7830112a614c42814045808a0be205ec613126d022e01b81ab00ea259c48d81ff02a222b43378311126e04ec00189a48113092c003802b13de071411b85e50dbe1b840f1815d160a1554311402b81ae0dc46d981210bca00ac598402786e21704113811b004e0312024c751063a08fc2828ab3008239047378601126e0dc402489a50a1212d4045404986e201d412584d1191203cc58289910b8235dc57481cd05020b2c0a18a548083246c55985ef0a0a043c0448a1b10be302450285310c7a)))) (q (q (q (ReplayFast.packedGroup 6 0xd449283c90c5e189c68a84ab1a8631e402b89590e320c04014898d113a0d040008143078610b421a83a319fa0b3202bc057005e05cc0a4813300b90f264b881c307ba079631384ab1a2a07921ddcc2f11d1064e01a83cd124a0eec206819287770eec4b880350e5e05b41278925000a0f244f38ce107821d1c2ab8ec505160f4c0368ab70d650f4e01a8925000a345c47443c9806a24941e483cd806a249406180b087770eec208877f03250f2e003862b12810eee12b83bb08820ff43628ec4877710dc1dd43c9800a287c4d443ad84a20eb21ddc3bb1d8a155c23c43c18e4235aa1ddc2570d890eae493880486230f2c2cb4035806a25c4264803512e20ddc5c2803512e20c44187816b108d0e5e143859c872b39bc47443938b3a017c35b404586a601140a4405d80ba211a12cc07d0d72058426281f4835f09640d781bf05ba12221c7c1cb1aa100d601a88c7006a044c1c7847b1c4d0e3e1c98959006a08fc1c7898d113a08044a081b18e320ebc1d18001036217e429e8864872702cc01a43698dd21f3438441439282263444e87191c4e35ec29e814b10ca2e0201ac035010323a47378e26806b0c2c06c836d006a38f44108e45003202044e8820d02821bac42380eb1542050c55d815c857307cc12a807d04f215e42a482f71d8a0ae41b4413184aa0ae4098426f84aa0b1c137438f81b227a40b6819113ce0f442c8837911d238f43e8419184fa06421c6cd59135104c6017813107290d6602d80828637134c64a431992360bb40e789210a162b4c3864295853e096c17b422f9c1e246a101c5b103fa16bc254822e83eb09e403e803307660d620f1c6eb0dda042c4a3417781be0cfa06ec53f0961022602e80dd0dc2080c03681f5052a266c0b2838f001a043c0bb403786360c64428402b84f20b6c134803703c5009e2f28315062e215c185892b011200ac01384aa86b301f414082f6844f27cc0e987088113179418a831710ae2614113869301e611a40444027800e23bc0028e090e121c2c6ca86130a0a009a19cc29f05be112a198c05d01ba052204fc25b053e132404f426f84de0e4a0e9c60f135d065e70f814882db1b9c0cb89e902da1c220cbc1970dce074c136c2f10e1107960f2827283a70cc40e98d391351074e2118291031e074c211840d04d9074e21183310522063c20680290dce108c1b7833906b6069c442867b195a11bc0ed83e706021fe44bd888b03a50ce63a4874f0d8a1c7c2ab848c84db0f0413643318dce030c1fc41d38fde29d40e94325867213bc08a81e4832f065c33e86e707a20cc4061870b0a1a237c1bc832486631b9c1fc426d8e46018413686c508821232192cac914f603646af88ac858b037c00c862702d1065e0cb8ab283cb12740a4419793d205b630489ae81db072425a805f05e6001c1bd844b01da003c30d84c50b1e1ebc1dd803311d60b1419881970236139c46485ca81db05b450980ec82db030c4f481c9096a0dec179844b07be001c4a387e7106605b40f2835909a224ac2f580e3132215c42b783c883cb030c4f489af0c12001c1cb894682db030c02f89af05e612d42c785130d6e0eac4eb867508ce0e32076c4ab0186001c4a3804f073a072425a837b05e6112c076816d07fe065c4af811b05c20c1c05d8325125503b60e484b506f60bcc22580ed0336065c268899081db030c4f48007128e1bb40e484b506f60bcc225805f079215c42628083006623ac16282c1057a257c3598009060e1c6c1a885ab00861eac27d8c85099a03b427c88570da205340f243c98c72249c0e484b500be014435b81cf058a16ec198416d839212d4493844b01860f2c1e4816d128d0f2e02f80510d6e147417e82868793249c02f84b50392112c2628083058a1acc2f780c3135e0e5e1cb89d6819f0d441f880cf0c310efe020893680bf127c29f82c315660ef40b2805e87731b6413b8269076f0c7c0e782630a2613e2161c3bd05850d9e0e7826305f50b0e29f849f02ca3b1418f800d002e005457881a90f16213a0d4c1cf04c606a2147c50b13ad07b629f84ab01b2003400b801508ae140208bcd7b00f9012e162804b03da015401940fb809e00cc262828f0279014e06c89f1105a356a019c2b7056a020a004c00900a609740198121022e144c07d427f83e60ecc2a48279058505b625a827f03920a7c4c28405098a014428e82fd11662ed40b684e10956072425a829f130a10141fd84c51b66050c02882fd06ce2e545978a55008608d422a43b584b60a7c17c43b384f21b5c13b826905870c7c082402d8efe00b412b8191192e155c2a28cdf05861d22016c0050efe0cdc06183cd083610dc016854515e2076c7624337818606ac19b8657007e225c25e817a875b0dec0dd844c87570d445bf43a792ea030c4bb439f80fa0fc21cdc4d10a26073c4c843998956345431384ea871709d42a185208653345419443898a7e2b0a1c3c10f158509ce68a862709e104d652588a680af00bc1398057026a0e62189c52d02a1066627f819906250df609983b8812f079c25180970462161a1b4c2ef01050d962b8835d82ca0d920a3c1470abd018e0a380628287051c0a1413f828e04fa0b7c16f141505c60b88a0a82ef05dc505417382e6282a1adc3d3141506be0d78a0a80b7016c505405d80ba282a06ec0dd1415) (ReplayFast.packedGroup 6 0xb7c17181cf05ba112c1b88d37127a142c49b40e385b204ca06ec05d03920b7c06e891106e20ce401882dd159e179417186db076903760f783b1093102f6305829f0752244455c8d37128a141415b892700e5008e0158001004623bc0e4808d01c612ac16f8bad017a35ec08b40bd817a03742cd40bd839e02f208bc27904d20b6c17b40e380ba24ac1ef82a5069a1f645d68a310bd6038c1cd80bd8852275a011c02b0046017626482df03920ddc02e402380560b7c000802311a63a7c0e484ab0b720b640398085017a0bb42cd828b0bcd02f601582df010a039465a826900f60a2c69582f6810b152c1ea407383920b7c15b81670065008e000808d0056182c41e802315220b7c49481170631008e30586ed05be108c1ef82a5056e00cc16e8085039605c41d882ff069a22143ec87df0e32078451887ef0f4228ac1c1838106862b9c2f583f3024a060c0ea8073043e0b5c3ea824d04d6008c05e4167898a059c0e7831082e324a408b84c505de0d741c980e51929053e06c84ab04d205cc63c411986720b7417180ef12960ed2046c02b07ba00ac0e181e4806b0dc40d7402b829e00d4046802b00022ae40098171023239820b8c1f300da11a450a809d00fa0d440bb839f092a05941d982330a92329a0a7c4ab00560de406c89f11b4e13ac0908173032a16542b9826905920bb417d89730582381c546814f04b900d6000802b02e212ac01580011886004c0c981cf0352050c2cc8043006a0c7a0c9c01300da11a457a8279013a01f41a88177092a04141d986df0a9209e403e8351110205846c2417d81be004a0bbc07d06a21ae20b8c1f31886004a0b3c1c70f1104c61d48ab8825f00bc098826f01050406089837901e300640bb40df98062ae205ec6410b5902b637586ed09c5027603e82d480d7037c54a833e80570004015806711aa046447286eb007300e43844067956a00e630488de80570004035817d01b2019c0158039049e04bc06184970f4e2514056849b096e3912015c00100d605f403380d902ba0c74015824f025e1e9c0b3810080570004035817d00ce27cc08b81f3068203640ae84ab00020cb407889d7005613740da82e30b3201440b8846919de1abc2878279110100ae0f986b70d6612fc23482a9005633ba033c0d902ba0c746218039049e04bc3d381670c9100e606c84ab128e096c01c8e3d1c8a03ac033406b80d60274000817d01b212ac05e8193189625146238c030bb616dc1444193875e064a05ec0d904b602f20c9c6430c162ae435f87c1180505f6000860b012105ce2a581ec81e3050c28981cf04c60d9c36c827709fa0cb41db80f1089105c64d7824f07a21d243a58541153d01ae0008aaf00d625dc09783d10a51050e134828b06cd01ee14582e306c901ae0008aaf01b201ac0f9897500f614c414488f912d901ee0008d170d7a1bb40f38e45126101ae0008aaf00d625b43758d16805701ec015406b81b2057414481a90a960c7c134806a819708dc498406b80d60d9a04ec00109560b14046809d1572063a04ec4ab04e63454313862f03e60f542cd81e5093a119417180e5005e06dc0b840918e120236569811907510206621893680af04c41378359029100d613b8548800300d4492808d010226a400080570122042a040c0570cfa23a2000c94100ae027400084b50c5500064a08035124a064c4f48057010222744c6809d0002068415d895915ca14c42558423153a0dec128844b0b2e166c1e584c5097e15840cd80830b8a0b0443780090fc611946bf88a6813b064c4f48035124a00041d88005131a22744b88709004a02740ff88650d3e121202bc3d300ae00d4492810b000a2fcc4d440579282050c4b883d300ae02c44d480431156032a0a1c035124a00140a181f307f1050e4c6889d032627a41e9823f00ae1a6c1d1895904aa26a40a1817d04c605cc13c417d85f20bdc0e7807d02e722ac4e84143931a22740c989e907a608fc34d83a312b200d449282c70b9217fc15c413386e21ee208cc0f30735032e0d489d081630bcc1a880a985be096204ec0290151000601a8001124a0236002838c80d735ec16d405d889a004622382b705b9000601a8925032627a4002898d113a00041e48423005200445a983270e121a6c0548941072a042c28589a8802300d449283c91a2a189c2558d43002225643178001101207cc046805d04b60eec1b989c900d501764a083e100b902360f988090c5e0f7c14c859f00ba0abc1598083013a04641a7812080bb00d449283010052064c4f4898d113a2504713817d0196052a008c62f0c4e004202bc03501622492008c4ab1a2a31e46a18056800300d4492819313d200144c6889d079200a4317862709563454139859b0b2e350c63c85610922015c4ac83010e320044000894100ba0f9c4dc870910de29d440087e30fea10b4215832319fa0e0404682a3048e04ca02ec035124a0394762825b05ee0a2c16d845b13cd00061e4862f0c4e34542558d4318f2015c4ac83e1000100460c989e9006a24941e4862f0c4e34542558d4318f2015c4ac87190602166c2b08a090b2e00a42118005131a22741ef819b0002250402e89b9066a1c244378a7505420b0440087f5002210b42158cfd011a04ce0d6852a80bb066c31780e50566020c02d809d182205c2000c19313d2)) (q (ReplayFast.packedGroup 6 0x840068001004605ac30584c9156a00ba011c00d0002008401185b9004e13240b581f7005d009e006850500421324013819e805f057c718402388462a542648281005d005e2118a950992291c01b400d8042008c000800d002e2a440268929176e143448d404d8c160a0416c8ab518b62444490829f1726112c36d89ef052e0a5200bc00d0002182c010837100d1004606380d710a100360088017001a00040118021009a234c00383a900ff076c48d404d800a3a7c2dc804d00cf076c46f404d800a14e41408123110a2854140825101020c22008c0210046000400b8011050216e474f81bb07ba234c1728d1500660114263805b0279005e00b80210b92188200bc021000218241bd88de80230f74008400d8042019c006811e802301340dd8010801b01fc11f824f004209ec2648d1b086e027c0c886c5002e003400a831f06ee036422c8a8d031635ec44f407f8042108c54a83ef099201fc0b58a79104d02061bd807d06a2058404b807703e9019e040892b0002019c0114081804209ec21b82570d8a093c0308c95000a1d240de8c9a80ff0dec13d8629094a0714019403587ba00d2038c3dd075901ae288882d1b4e01fc09089e503f227ba033c2d3135d0136222844d037e00ca01bc423078e01aa017c02f088a0afc223402f856e0eac019402b861e114a010c02b0002008404d801306de09f462c809c804f044c3d840218056008c000802103c6076c4d7402180ce00ac0118001013600dc30485f30bde004c036802700e200841af8201126d00861d781a7002601f4036823f0dda2f0c040802f0c7a190432386b509721c2c282897b0042219443188010f4620942c48d3b08660f7c153804c804314e4376870b0a120ebc6ba815b095a00843dd8819010e20a41418567030e34ec1f58a84810f0ebc6ba8bc3034e14e440087a30b1234ec2198221010e05640ab80ab025900be37683af044600bc432886310021e8c41285891a761c2c1ef82a70a0a0136026852a810321ec0598882809b0ebc0d3853904f2023c043828302b2158405d804d1a420eca038c0ad000a0ebc29c80130be601f430485ef06820bfc038863d0c82191c2df86b5041612e43ec87e114361c2c51888250ffa217c284803b1a7635d44bd80ae80e32f0c44282550682004c03e8279047e088c017885910ca218c5188801104a00ec2c483df07d201340478080804f17cc009823f020201c443d835f122e0e8c013891306a6043c2bc8c9480e318242f985ef014e16fc056806d00fa029c31e86b50972191c3208029000a0d0417f8089041635d43ec87e1143628c441287fd007634ec704897b029601c4057c0210a4a20640578dac814f029c056c0051c121c2c0858270814f00a4036808917021ce4038c531000a1c2c2828071129d02261a08029000a21644328a310fc600ec513820b03ce07c40f5808912f60302044c27900fa214c0538153043a0e7c2128260806f2dbc0568708805f14e455f40279a2a244c0178027011200da057c4270345026e011802b0002026c55c80ad8dd61bb408589368137180c5b740818ac20a0a038c02f1a2a350c01340678056008c000823f015a076c4b3405785a6259a015c057000200ac12780670b7206441b7827d11a60f043a387490aae32d414585c90bde17cc07e406780ae00040158603039a234c1d28b2480af00ac000807103220f44305805701b238f44cf4057805601c401183d10002036471e88730101009e013805680570004015809b01a2036471e806711a902a606c80d11c7a2354376800110ea236c0508353021e2ae465a83a311ae0c341be80c8813700ac00088d3000a00e2015c0230056026c06c8bd506160db4410834a81370004548892a805701c4054825b0056008c000860b01b2391471e836d061600641068141013620042c483df06c203ac23e8487028e224a054c0010046182c7078320814300642d380d902f205a4277849d01420524197811501e1028600c80d902d205e4192407180460004548822e80d30ea4384402b8046000446c860b00562abc185836d01b22084028cc5b12d900ae06588d8804f06e409740238046093c01582df04ae1922011c02b0046001c01380710056008c16f82510ced009e038802b00460b7c019838f099200ac011802700e20b7c019838f073a0ad41ef8947125600c4289806902fe04e2013c0230056001c01380230056014400982f300e21ee2028c027004600ac16f8001090604c2013c0a9005600cc0e58023056e279400082df00a202c401384c50dd21e0a028c0a9005600cc0e5829f00460b7c00080130c06190c05780bd071e0e74289826301421594028853109721ce443087b30d4219d41dc82fa817b0dd409840af8026037c0004031839600c2054c023050e073c015829f000202a40be4031895600c2054c2b713ca00cc16f84c501f61ada038c02b06f6008a02ec2770a7e134c1c484db027e14ba018c37b015d009e2f785f30151008e011802b05be02f402e89470392096c14f8371089600c416e8293004e03bc038823b062a386a05ec2df11aa023612d829f06e2072408c405d804600ac000805d011a02f406e81171222038c494411781ba072430582df0956045c176859b02660dc41da83390db609a4018829305b208942f24133928a0a2c2db41178392) (ReplayFast.packedGroup 6 0x23bc06c8075006e0b9c1958c0702760a3a024c97713e6011c47789af01b20c9c467804900020b444d783c512be0e8460387f90a1607044eb40458aba0002008c001008a09e4008804701b201d42ae804f029e12ac02688d5128a2f9c60184d10d2a0472026c0010aba0132027c04d0ec22352026c6ed1cee237c61e85b8809303640ae84ab0c4e18bc13982890b2e166c6f8807705f9011600080450dce004406c855d078a011c026804909560b1473b88d910ea235c0d88ab4809b23546108944809300042ae86e70e121c2c7208bda808f000410780d900ea0ac452283790b1a01bc015833a808b0044020c0d906ee00042648d0e8073000406c807505622914104806f14fa0992008c3a90022246c01c8001068e12cc0c7403b800209e403a803f077a01f426c803d0092060201cc64511a5008e339818e80230ea4488801111a600e400680228073194448d4011800201d41588a45040a0c14128858d06f6174c2d48267046208b402a89ef0106004422980e9023605742888206806f00040668527095e215c07b80e103b208440524027800209e403a803f007a01f4440827e80472f9c494400d800212d401f83bd05b204ac3594009800201d401f803d04f201f414081f50766060408282fb00f208e423482ad0d8d000e2de80018046002400686e70002000c0b683af034e14e464081db10c6209401b80270216311c46f4027801a002400080270dce076c49b4027801a05b40018c5f0011008e0008023007200ec48a866d0072008c01d89150682002400686e70002092c54888d909c608cc013403b8682002400080d906da0c2c10080211042182c0284039804600e4000800d00122a4400386e700cd00e6004800d0002011c373807e804b001c1b8851101e6036c2e082ca8047008c012402f9a72259a011c00d0dce000450a800d004600bc373802d07f100be004800d005e361a01acb531a720efa017c009001a1b9c00081db063a00344d7804116a5008e0118025801a1b9c41f4023801200bc282850d009a246a00cc11f1255005e69c80408007002400680010006005c227845112c605b400c891700522a440eb88db05fe02b200ccd15002e006471e81010046236a00bc0030012003400086e7004a005c397835b06aa05b443c8349081a24541b583f6802f009400080170b922a443048038804f13cc28487c50e0d005e0068003002e0094013867d0069009e1a0802680730d0400480ad11bd00de00485630019009e100835e804b000c004800d004a1cbc1ad835502da21e41a4840d01422452012c001009e00343738001188e000c00b800d006e009c01c88d911aa21d40148485004a219201cc0370006009c00b80090002015c004800d0052121442c8865146200ec01280ac806f000c00686e7004e1c2400b80010c8616e431e86090b7e237c00b800d00120cf416a867512ce24dc37383ed0416219c12040278006005c00686e7006a009c38440358006236405488d2804f04041784017801a05b44bb4003802e000a011c2371265005e00680090dce00040ed897a80070da400b800307ba0024006803503760dc40038d1504520a141a282d90886100c4c2840500b605240b7810f16e605142e0821905d1005e1aa83dd037634540a48331093a2b2c27786d90625000e001802d006d000e004800d000200e400b81630006076c4454003801a00e41ee84230012000c032805311a9000e68a80170012000c02280230492275c1bd8026808b345446986211242009e268806a80470024001800100460b4c4d2402383760f7468a80450012003428884d1070a065c298810f004e2b9418f80230b7215e425e88d7019e0dec11889ec80a701c434d8344806f3a3c01b404d899203641bb8a7901160cfa023c0d90509002600480398002182c01b40098012008e00082910019002600680090dce00e4000400980d212ac2dc806d0012011c02680d902260de4029802313e213ac24e829b04ba017c129823d06a10136026800d0dce0004044846906d20d44040808707da0bfc1468a3114ea31fc2fe82408113003402684ab0e2600041b48081010e0fb417f81e90519021e00680011cc624da040c00d0dce09b2026c39d075e18bc0f240478002011c026896680d3042c2798373095616e4036846901ea0d44125888d04660744051870506c603fc2f8404f8be600da023c5b90012003400084b506f6048c442804f073a01b40038069125e02041a88047051a28c453a81c118d2041c23481a4808f00040238936810300042f98ab5000216ac25a837b0246001c034892f001a01b40e4844b00e20b84442804f073a058c255893701021e2c1bf4081801a0f7c25a80850e2613cc0404069801a0b840038163096a12ac0e4808512360bc438380870a1624843038c9502ca01a2043c001096a01c4170837b024622140038911060e003403681c908960f7c027839d02c612ac04287130b560434490808181022164604853101cd02063f78a75109606141c18757024a049c2674069897a0b52026c609006f2acc00640098b72030c006816d074e23bc16c84b5095607241bd800701da01c4042859b0896165c0cd84c501060b0415e800900c6119427880c710ae053412f86ad04a500be5a9800c804f147c0cc84f8804703644f88da68043034463288d4801b))) (q (q (ReplayFast.packedGroup 6 0x72416f803506f6004c0078be080130024000837b03920b7c0218251089600cc0d48030801f0bcc16f8033098a003c35c82c3072d001e0008d7b001600940008ca1000216e400388df0a16005a003c00105b2006425a803500da006c003837b017a007406784c504be018c10b40258002009c22d8001001616e425a801905b2072401688e5006a02f4003837b0d660094225402d800207242dc84b50dd2144c691800105b20064021803500d202ac05e800706f61acc00e8d4f0896097c025845309a218d40ef40278002002c567800111a616e41798035003202f43d78621000e1ee4012c0d50095006e25a80708017009400086e90016006c384400b801626b44a2850d0861002e0058027000200a62ee8a3a804f0004140837b006a0bcc01382f5052e27ba013c00105020dec01a82f308960bd4145804a802f1774387400b8002002c00b4011806e0284024400b800e0044013837b0002022c059800b04ae018412880bd012e015c0fd8063047a024a013c001002f1bbc6914011802e000400889af0212251a00bc0010dde24ac488891b002e2e0a012cacf0001008e6bd8000801b116c000400996820002002cb5700030014004805b015e00040174009800a00240528075010202bc1d4802280170d541ad809e801301d40028081015e058c00480c3004500260048075000a0204057800b12020004610818e80031034000400b845e234a004c00500ea02040438163005a02bc0114005801a001400480e1013600bc014400984f201d403e803f007a006404785e1020a0ecc05480dd009a1152002c00d0012251c002803911de04a455a400580160024002800d004a089a004c00b000a00340048039004600fc0134039895609e403a807f00a602f404c8039014e03bc03284d304ee039429f805d0a5e01dc0c484cb0b3d0026005800d00120014012803b004601d403f80bd01de34a428682710a12259c4a789a51786043c194403b804a001413c8023007301d403f8053017a02742c580ef00b2114a012c09900750056072853f0b350026004802f04f201d41bd807f00a602f412880ef04ce097c269827700aa08c411686e30066020c4f78487016e02d4167819c8017002c0148933008e011437688db17ce2652006c00d01c200a401280790956092c01f80150032023c07984d101a6028427e84dd0a0615342b886ba804b009400680e100520cf401c8079813600ba01cc015003202e2014c917001500960068025002a001c07b400d801a24cc373803912c602444cc871308a2113c023891705fe00a468681dd0fb218f410581e700f100e601c809191b62acc309897a8073266401c891712f603a4339899480b701d4040808b0122016c18a82350142148418d8614812301d405980a90102092c0a88851062e0242026c24b00ea013405684688173092c03a803f007a023c0bd804d014212f451f80ad8172017a052c27d0001021e13d80ac810302cc054808101950026140807d010e0022040c0b301160f44066874d08a6139c14e40358f32004a013c075007a01f40f9802704fe050c234402f800a008e0718708801b002c18e800d0046251c55a81d3031e2ad44d78613013223ba011c00b001a00bc25580bf006a12ac18e802301f603e405080c9031e24bc42a85790b6e2982011c035063a023c0118936806b160c17f807501f200d4027806501de02040ae863d017604d45024065895601d468a83990c4e057437086d902a2019407780a5071500be6c3800d00160bfc01781e7017a0284199818d0052039a017c02f1a2a0312017cc5f005d031603a80ed01e10036062800b01d60014006822681d7002c002841e818b03ac06280f481f702f461788d481eb25143398936818b03ac00582ff01ea031407cc1e709560284064815107320ec44a9853114c2114c27440c5818a03de55980e39c82038c2dc40c580ea00d4027807f06f6004c12880ef1566097c0ae860f045a031207ac011001503c62c180ef80a201ac02f40ed98460e1a075c00b01d3004400640e792a614c428189ff16a5038e7208214806b160c0284011863a00d2005c0110016038606c80b11c89000619b800081bf22ec00040dd8406000201ec03d0001036e07b8000801f003c00040d58bf60002066c0cd000103463188000812b025400040cf8c3a0002065c5f500010326081800081830e4400040bd840a0002059c22b000102c61078000815f0f6400040ad83660002055c175000102a62d78000814f0d5c00040a586060002051c243000102860fe8000813f04dc000409d8b1a000204dc0f9000102661a380008127024c000409781320002048c1110001023e26c8000811706ac000408984260002043c5c3000101be0378000810311d4000407f8562000203cc8a3000101d603a8000807f00fc000406d84360002035c3db000101a61e7800080cf37840004065848a000202fce690001016e175800080af323c0004053948a0002001c003153101462e78000809f118c000404d8b960002024c5cd000100de2d9800080330ef4000400b8022002c46980191236184c70780908033002c46982ab12350056000824b00ea00fc01e83bd0b9611a42d788770986220406380eb1542035400a40118022251c495804711de26bc00c80450092383c0a78001095601144f989af008e) (ReplayFast.packedGroup 3 0x64024400b80021ba4553800a801b0004001815d09560032005c0010052001c001818f02ba00d4005400d80ce13ac504801f01460542005c0030956025405e80d500bd00261bc80c0800b00042dc806f0112044c01a837901be03440158050800700045678001001200146bd80d7000500260008d7b000a14142dc80190012000e00085b90086006428285090a1a000c4d288df012a00440558d4f08a500260278cd90151001e020800b000e002416f808c8013002c0038009001a000400782b705ba35ec2dc84ab00e5003e011800f03920b7c2dc8019095600540428cb5051609a406d827505da209c03d8a60801f)) (q (ReplayFast.packedGroup 1 0x2606c800309560022002c0230002001c06c80050042177455a400780022b3c00086e91a4600043748155000e00d40c7800b018e035c06f881d029a) (ReplayFast.packedGroup 0 0x40038009000a1a6c06c80030162003400f806b02e5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471599 : (runProg 6 (evenMask 217) (s2471599,get4 s2471599 0) p2471599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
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
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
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
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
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
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  intro h22 h28 h58 h60 h64 h76 h100 h106 h122 h188
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471599 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,(R u1 Z3 1),(R u1 Z3 1)⟩,Z901,Z1583,(R u60 Z2656 60)⟩,⟨⟨(R u71 Z332 71),Z3906,(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1073 u69 69),(R u101 Z1892 101),Z2833⟩,⟨⟨(R u76 Z575 76),(R Z4007 u22 22),(R u76 Z575 76),(R u76 Z575 76)⟩,(R u57 Z1242 57),Z2221,(R u121 Z3040 121)⟩,⟨⟨(R u7 Z713 7),Z4083,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1469,Z2435,Z3306⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3757,(R u1 Z38 1),(R u1 Z38 1)⟩,Z922,Z1605,(R (R Z2698 u100 100) u124 124)⟩,⟨⟨(R u71 Z369 71),Z3929,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1129,(R u101 Z1940 101),(R Z2880 u64 64)⟩,⟨⟨(R u76 Z598 76),Z4026,(R u76 Z598 76),(R u76 Z598 76)⟩,(R Z1309 u28 28),(R u101 Z2310 101),(R u121 Z3137 121)⟩,⟨⟨Z761,(R Z4103 u100 100),Z761,Z761⟩,Z1503,Z2484,Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3825,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z971,Z1647,Z2758⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z3970,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,(R u71 Z1172 71),Z2052,(R u57 Z2922 57)⟩,⟨⟨(R Z647 u69 69),Z4044,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1341,Z2358,Z3192⟩,⟨⟨Z799,Z4123,Z799,Z799⟩,Z1535,(R Z2562 u58 58),Z3469⟩⟩,⟨⟨⟨Z293,Z3877,Z293,Z293⟩,Z1019,(R u106 Z1756 106),Z2795⟩,⟨⟨(R u106 Z486 106),Z3988,(R u106 Z486 106),(R u106 Z486 106)⟩,Z1215,(R u106 Z2150 106),(R u121 Z2944 121)⟩,⟨⟨Z683,Z4064,Z683,Z683⟩,Z1390,Z2382,Z3253⟩,⟨⟨(R u65 Z853 65),Z4151,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1554,Z2639,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3666,(R u65 Z21 65),(R u65 Z21 65)⟩,Z905,Z1588,(R u60 Z2661 60)⟩,⟨⟨(R u7 Z339 7),Z3914,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1106,(R u101 Z1899 101),Z2839⟩,⟨⟨(R u76 Z581 76),(R Z4012 u22 22),(R u76 Z581 76),(R u76 Z581 76)⟩,(R u57 Z1251 57),(R u60 Z2229 60),(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R u71 Z733 71),Z4089,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1485,(R Z2458 u64 64),(R Z3313 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3764,(R u65 Z64 65),(R u65 Z64 65)⟩,Z944,(R Z1627 u28 28),(R u37 Z2710 37)⟩,⟨⟨(R u1 Z389 1),Z3936,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1139 7),(R u37 (R u7 Z1962 7) 37),Z2889⟩,⟨⟨(R Z620 u5 5),Z4030,(R Z620 u5 5),(R Z620 u5 5)⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2317 101),(R u121 Z3144 121)⟩,⟨⟨Z778,(R Z4108 u100 100),Z778,Z778⟩,Z1510,Z2488,Z3384⟩⟩,⟨⟨⟨Z153,Z3830,Z153,Z153⟩,(R Z992 u28 28),Z1656,(R Z2776 u22 22)⟩,⟨⟨Z472,Z3975,Z472,Z472⟩,Z1182,(R Z2059 u100 100),(R u57 Z2926 57)⟩,⟨⟨Z653,Z4049,Z653,Z653⟩,(R Z1365 u28 28),Z2365,(R Z3206 u122 122)⟩,⟨⟨(R u76 Z803 76),Z4129,(R u76 Z803 76),(R u76 Z803 76)⟩,Z1539,Z2577,Z3501⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3881,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1023,(R Z1813 u100 100),Z2799⟩,⟨⟨(R u76 Z520 76),Z3993,(R u76 Z520 76),(R u76 Z520 76)⟩,Z1221,(R (R u106 Z2164 106) u122 122),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z694,Z4068,Z694,Z694⟩,Z1421,Z2409,Z3260⟩,⟨⟨Z866,Z4156,Z866,Z866⟩,Z1558,Z2644,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3699,(R u65 Z26 65),(R u65 Z26 65)⟩,Z909,Z1592,(R u60 Z2665 60)⟩,⟨⟨Z360,Z3919,Z360,Z360⟩,Z1121,(R u101 Z1932 101),Z2847⟩,⟨⟨(R u76 Z587 76),Z4017,(R u76 Z587 76),(R u76 Z587 76)⟩,(R u121 Z1271 121),(R u106 (R u76 Z2253 76) 106),Z3105⟩,⟨⟨(R u71 Z742 71),Z4093,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1494,Z2465,Z3319⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3784,(R u65 Z68 65),(R u65 Z68 65)⟩,Z950,(R (R Z1631 u28 28) u64 64),(R u101 Z2736 101)⟩,⟨⟨(R u65 Z418 65),(R Z3961 u22 22),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1148 7),(R u101 (R u71 Z1988 71) 101),Z2906⟩,⟨⟨Z628,Z4035,Z628,Z628⟩,Z1325,Z2329,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z788,(R Z4113 u100 100),Z788,Z788⟩,Z1519,(R u121 Z2519 121),Z3390⟩⟩,⟨⟨⟨Z179,Z3854,Z179,Z179⟩,Z999,(R u37 (R u1 Z1678 1) 37),Z2784⟩,⟨⟨(R u76 Z478 76),(R Z3980 u22 22),(R u76 Z478 76),(R u76 Z478 76)⟩,Z1200,(R u121 (R u106 Z2093 106) 121),(R u121 Z2936 121)⟩,⟨⟨Z665,Z4054,Z665,Z665⟩,Z1374,Z2369,Z3211⟩,⟨⟨(R u1 Z814 1),Z4141,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1544,(R Z2592 u122 122),Z3509⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3897,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1053,(R u37 Z1873 37),Z2803⟩,⟨⟨(R u76 Z526 76),Z3998,(R u76 Z526 76),(R u76 Z526 76)⟩,Z1225,(R (R u106 Z2169 106) u122 122),(R u57 Z3011 57)⟩,⟨⟨Z700,Z4073,Z700,Z700⟩,(R u76 Z1426 76),Z2415,Z3292⟩,⟨⟨Z884,Z4161,Z884,Z884⟩,Z1563,Z2648,Z3591⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3752,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z914,Z1598,Z2680⟩,⟨⟨(R u71 Z365 71),Z3925,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1125,(R u101 Z1936 101),Z2858⟩,⟨⟨(R u76 Z594 76),Z4021,(R u76 Z594 76),(R u76 Z594 76)⟩,(R u121 Z1279 121),(R u37 Z2285 37),(R u57 Z3112 57)⟩,⟨⟨(R u71 Z749 71),Z4099,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1498,Z2477,Z3325⟩⟩,⟨⟨⟨Z87,Z3791,Z87,Z87⟩,Z964,Z1637,(R u101 Z2745 101)⟩,⟨⟨Z436,Z3966,Z436,Z436⟩,(R u71 Z1165 71),Z2011,Z2910⟩,⟨⟨Z638,Z4039,Z638,Z638⟩,(R Z1337 u122 122),Z2345,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u76 Z795 76),Z4119,(R u76 Z795 76),(R u76 Z795 76)⟩,Z1531,(R u121 Z2532 121),Z3443⟩⟩,⟨⟨⟨Z284,Z3873,Z284,Z284⟩,Z1004,(R u101 (R u65 Z1704 65) 101),Z2791⟩,⟨⟨(R u106 (R u76 Z482 76) 106),Z3984,(R u106 (R u76 Z482 76) 106),(R u106 (R u76 Z482 76) 106)⟩,Z1209,(R u121 Z2106 121),(R u121 Z2940 121)⟩,⟨⟨Z678,Z4059,Z678,Z678⟩,Z1384,(R u106 Z2373 106),(R Z3235 u64 64)⟩,⟨⟨(R u65 Z843 65),Z4146,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1550,Z2615,Z3563⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z3902 u22 22),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1064,(R u37 (R Z1888 u5 5) 37),Z2811⟩,⟨⟨Z538,(R Z4002 u22 22),Z538,Z538⟩,Z1232,Z2217,(R u121 Z3036 121)⟩,⟨⟨Z704,Z4078,Z704,Z704⟩,(R u76 Z1434 76),Z2430,Z3299⟩,⟨Z894,Z1569,(R u60 Z2652 60),Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,(R u1 Z5 1),(R u1 Z5 1)⟩,Z902,Z1584,(R u60 Z2658 60)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3907,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1075 u69 69),(R u101 Z1895 101),Z2834⟩,⟨⟨(R u76 Z576 76),(R Z4009 u22 22),(R u76 Z576 76),(R u76 Z576 76)⟩,(R u57 Z1244 57),Z2222,(R u121 Z3041 121)⟩,⟨⟨(R u7 Z716 7),Z4084,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1470,Z2439,Z3310⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,(R u1 Z39 1),(R u1 Z39 1)⟩,Z926,Z1606,(R (R Z2699 u100 100) u124 124)⟩,⟨⟨(R u71 Z370 71),Z3930,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u7 Z1132 7),(R u101 Z1941 101),(R Z2881 u64 64)⟩,⟨⟨Z599,Z4027,Z599,Z599⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2311 101),(R u121 Z3138 121)⟩,⟨⟨Z768,(R Z4104 u100 100),Z768,Z768⟩,Z1504,Z2485,Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3826,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z974,Z1653,Z2764⟩,⟨⟨(R u76 Z467 76),Z3972,(R u76 Z467 76),(R u76 Z467 76)⟩,(R u71 Z1174 71),Z2053,(R u57 Z2923 57)⟩,⟨⟨(R Z649 u69 69),Z4045,(R Z649 u69 69),(R Z649 u69 69)⟩,(R Z1362 u28 28),Z2359,Z3193⟩,⟨⟨Z800,Z4124,Z800,Z800⟩,Z1536,(R Z2563 u58 58),Z3472⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3878,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1020,(R u106 Z1758 106),Z2796⟩,⟨⟨Z493,Z3989,Z493,Z493⟩,Z1217,(R u106 Z2154 106),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z685,Z4065,Z685,Z685⟩,Z1391,Z2388,Z3257⟩,⟨⟨(R u65 Z856 65),Z4152,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1555,Z2641,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3668,(R u65 Z22 65),(R u65 Z22 65)⟩,Z906,Z1589,(R u60 Z2662 60)⟩,⟨⟨(R u7 Z340 7),(R Z3915 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1115,(R u101 Z1901 101),Z2841⟩,⟨⟨(R u76 Z583 76),(R Z4013 u22 22),(R u76 Z583 76),(R u76 Z583 76)⟩,(R u121 Z1265 121),(R u60 Z2231 60),(R (R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R u71 Z736 71),Z4090,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1487,(R Z2459 u64 64),(R Z3315 u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3776,(R u65 Z65 65),(R u65 Z65 65)⟩,Z945,(R (R Z1628 u28 28) u64 64),(R u37 Z2716 37)⟩,⟨⟨(R u1 Z392 1),Z3937,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1141 7),(R u37 (R u7 Z1971 7) 37),Z2896⟩,⟨⟨(R Z621 u5 5),Z4032,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1315,(R u101 Z2320 101),(R u121 Z3149 121)⟩,⟨⟨(R Z780 u12 12),(R Z4109 u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,Z1512,(R u57 Z2490 57),Z3385⟩⟩,⟨⟨⟨Z154,Z3833,Z154,Z154⟩,(R Z994 u28 28),Z1657,Z2780⟩,⟨⟨(R u106 Z473 106),Z3976,(R u106 Z473 106),(R u106 Z473 106)⟩,Z1187,(R Z2060 u100 100),(R u57 Z2927 57)⟩,⟨⟨Z656,Z4050,Z656,Z656⟩,(R Z1366 u28 28),(R u106 Z2366 106),(R Z3207 u122 122)⟩,⟨⟨Z804,Z4130,Z804,Z804⟩,Z1540,(R Z2588 u122 122),Z3505⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3882,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1046 u5 5) u22 22),(R Z1814 u100 100),Z2800⟩,⟨⟨(R u76 Z522 76),Z3994,(R u76 Z522 76),(R u76 Z522 76)⟩,Z1222,(R (R u106 Z2166 106) u122 122),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z696,Z4069,Z696,Z696⟩,Z1422,Z2411,Z3261⟩,⟨⟨Z873,Z4157,Z873,Z873⟩,Z1559,Z2645,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3719,(R u65 Z31 65),(R u65 Z31 65)⟩,Z910,Z1594,(R u60 Z2667 60)⟩,⟨⟨(R u71 Z361 71),Z3920,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1122,(R u101 Z1933 101),Z2850⟩,⟨⟨(R u76 Z590 76),Z4018,(R u76 Z590 76),(R u76 Z590 76)⟩,(R u121 Z1274 121),(R u76 Z2256 76),(R u57 Z3106 57)⟩,⟨⟨(R u71 Z745 71),Z4094,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1495,Z2467,Z3321⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3786,(R u65 Z69 65),(R u65 Z69 65)⟩,Z952,(R (R Z1632 u28 28) u64 64),(R u101 Z2738 101)⟩,⟨⟨(R u65 Z424 65),Z3963,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1158 71),(R u101 (R u71 Z1997 71) 101),Z2907⟩,⟨⟨Z631,Z4036,Z631,Z631⟩,Z1331,Z2332,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u76 Z790 76),Z4116,(R u76 Z790 76),(R u76 Z790 76)⟩,Z1528,(R u121 Z2523 121),Z3397⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3861,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1000,(R u101 (R u65 Z1692 65) 101),Z2786⟩,⟨⟨(R u106 (R u76 Z479 76) 106),Z3981,(R u106 (R u76 Z479 76) 106),(R u106 (R u76 Z479 76) 106)⟩,Z1202,(R u121 (R u106 Z2096 106) 121),(R u121 Z2937 121)⟩,⟨⟨Z668,Z4055,Z668,Z668⟩,Z1378,Z2370,(R Z3232 u64 64)⟩,⟨⟨(R u1 Z817 1),Z4142,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1546,(R Z2593 u122 122),Z3512⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3898,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1054,(R u37 Z1879 37),Z2805⟩,⟨⟨(R u76 Z529 76),(R Z3999 u22 22),(R u76 Z529 76),(R u76 Z529 76)⟩,Z1226,Z2170,(R u57 Z3012 57)⟩,⟨⟨Z701,Z4074,Z701,Z701⟩,(R u76 Z1428 76),Z2418,Z3293⟩,⟨⟨(R Z887 u22 22),Z4163,(R Z887 u22 22),(R Z887 u22 22)⟩,Z1564,(R u60 Z2649 60),Z3593⟩⟩⟩,⟨⟨⟨⟨Z35,Z3754,Z35,Z35⟩,Z915,Z1600,Z2686⟩,⟨⟨(R u71 Z366 71),Z3926,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1126,(R u101 Z1937 101),Z2859⟩,⟨⟨(R u76 Z595 76),(R Z4022 u100 100),(R u76 Z595 76),(R u76 Z595 76)⟩,(R u121 Z1280 121),(R u37 Z2291 37),(R u57 Z3118 57)⟩,⟨⟨(R u71 Z751 71),Z4100,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1499,Z2478,Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3816,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z966,Z1639,Z2748⟩,⟨⟨Z440,Z3967,Z440,Z440⟩,(R u71 Z1167 71),Z2028,Z2911⟩,⟨⟨Z641,Z4040,Z641,Z641⟩,(R Z1338 u122 122),Z2349,Z3186⟩,⟨⟨(R u76 Z796 76),Z4120,(R u76 Z796 76),(R u76 Z796 76)⟩,Z1532,Z2537,Z3449⟩⟩,⟨⟨⟨Z287,Z3874,Z287,Z287⟩,Z1012,Z1712,Z2792⟩,⟨⟨Z483,Z3985,Z483,Z483⟩,Z1210,(R u121 Z2109 121),(R u121 Z2941 121)⟩,⟨⟨Z680,Z4060,Z680,Z680⟩,Z1385,(R u106 Z2374 106),(R Z3236 u64 64)⟩,⟨⟨(R u65 Z845 65),Z4147,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1551,Z2616,Z3564⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3903,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1067,(R u101 Z1889 101),Z2815⟩,⟨⟨Z545,(R Z4004 u22 22),Z545,Z545⟩,Z1233,Z2218,(R u121 Z3037 121)⟩,⟨⟨Z705,(R Z4079 u100 100),Z705,Z705⟩,(R u76 Z1437 76),Z2432,Z3300⟩,⟨Z895,Z1580,Z2653,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3663,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z903,Z1585,Z2659⟩,⟨⟨Z334,Z3908,Z334,Z334⟩,Z1103,(R u101 Z1896 101),Z2836⟩,⟨⟨(R u76 Z577 76),(R Z4010 u22 22),(R u76 Z577 76),(R u76 Z577 76)⟩,(R u57 Z1245 57),Z2223,(R u60 Z3060 60)⟩,⟨⟨(R u7 Z720 7),Z4087,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1475,Z2442,(R Z3311 u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3762,(R u1 Z43 1),(R u1 Z43 1)⟩,Z940,Z1608,Z2700⟩,⟨⟨Z386,Z3931,Z386,Z386⟩,(R u7 Z1135 7),Z1957,(R Z2885 u64 64)⟩,⟨⟨Z605,Z4028,Z605,Z605⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2313 101),(R u121 Z3142 121)⟩,⟨⟨Z772,(R Z4106 u100 100),Z772,Z772⟩,Z1506,Z2486,Z3341⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3827,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z977,Z1654,Z2767⟩,⟨⟨(R u76 Z469 76),Z3973,(R u76 Z469 76),(R u76 Z469 76)⟩,(R u71 Z1175 71),Z2057,(R u57 Z2924 57)⟩,⟨⟨(R Z651 u69 69),Z4046,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1363 u28 28),(R u106 Z2361 106),Z3199⟩,⟨⟨(R u76 Z801 76),Z4125,(R u76 Z801 76),(R u76 Z801 76)⟩,Z1537,(R Z2565 u58 58),Z3488⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3879,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1021,(R Z1761 u100 100),Z2797⟩,⟨⟨(R Z514 u12 12),Z3991,(R Z514 u12 12),(R Z514 u12 12)⟩,Z1219,(R u106 Z2158 106),Z2999⟩,⟨⟨Z688,Z4066,Z688,Z688⟩,Z1392,Z2404,Z3258⟩,⟨⟨Z859,Z4153,Z859,Z859⟩,Z1556,Z2642,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3670,(R u65 Z23 65),(R u65 Z23 65)⟩,Z907,Z1590,Z2663⟩,⟨⟨(R u7 Z342 7),(R Z3916 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1119,(R u101 (R Z1904 u69 69) 101),Z2843⟩,⟨⟨(R u76 Z584 76),(R Z4015 u22 22),(R u76 Z584 76),(R u76 Z584 76)⟩,(R u121 Z1268 121),(R u60 Z2240 60),(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188)⟩,⟨⟨(R u71 Z739 71),Z4091,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1489,Z2463,(R Z3316 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3778,(R u65 Z66 65),(R u65 Z66 65)⟩,Z947,(R (R Z1629 u28 28) u64 64),(R u101 Z2729 101)⟩,⟨⟨(R u1 Z398 1),Z3938,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1145 7),(R u37 (R u7 Z1973 7) 37),Z2897⟩,⟨⟨(R Z625 u5 5),Z4033,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1320,(R u101 Z2322 101),(R u121 Z3150 121)⟩,⟨⟨(R u76 Z785 76),(R Z4110 u100 100),(R u76 Z785 76),(R u76 Z785 76)⟩,Z1513,(R u57 Z2493 57),Z3386⟩⟩,⟨⟨⟨Z160,Z3835,Z160,Z160⟩,(R Z996 u28 28),Z1658,Z2781⟩,⟨⟨(R u106 Z476 106),Z3978,(R u106 Z476 106),(R u106 Z476 106)⟩,Z1191,Z2064,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z659,Z4052,Z659,Z659⟩,Z1368,(R u106 Z2367 106),(R Z3209 u122 122)⟩,⟨⟨Z808,Z4131,Z808,Z808⟩,Z1541,(R Z2589 u122 122),Z3506⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3883,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1050,Z1829,Z2801⟩,⟨⟨(R u76 Z523 76),Z3995,(R u76 Z523 76),(R u76 Z523 76)⟩,Z1223,(R (R u106 Z2167 106) u122 122),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z697,Z4071,Z697,Z697⟩,(R u76 Z1423 76),Z2412,Z3262⟩,⟨⟨Z878,Z4158,Z878,Z878⟩,Z1560,Z2646,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3722,(R u65 Z32 65),(R u65 Z32 65)⟩,Z911,Z1595,Z2674⟩,⟨⟨(R u71 Z362 71),Z3923,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1123,(R u101 Z1934 101),Z2855⟩,⟨⟨(R u76 Z591 76),Z4019,(R u76 Z591 76),(R u76 Z591 76)⟩,(R u121 Z1276 121),(R u106 (R u76 Z2262 76) 106),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z746 71),Z4095,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1496,Z2472,Z3322⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3787,(R u65 Z70 65),(R u65 Z70 65)⟩,Z958,Z1634,(R u101 Z2740 101)⟩,⟨⟨(R u65 Z427 65),Z3964,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u71 Z1161 71),(R u101 (R u71 Z1999 71) 101),Z2908⟩,⟨⟨Z635,Z4037,Z635,Z635⟩,Z1335,Z2339,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u76 Z791 76),Z4117,(R u76 Z791 76),(R u76 Z791 76)⟩,Z1529,(R u121 Z2525 121),Z3412⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3866,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1002,(R u101 (R u65 Z1698 65) 101),Z2788⟩,⟨⟨(R u76 Z480 76),Z3982,(R u76 Z480 76),(R u76 Z480 76)⟩,(R Z1205 u22 22),(R u121 (R u106 Z2100 106) 121),(R u121 Z2938 121)⟩,⟨⟨Z673,Z4057,Z673,Z673⟩,Z1379,Z2371,(R Z3233 u64 64)⟩,⟨⟨(R u1 Z823 1),Z4143,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1547,Z2594,Z3524⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3899,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1056,(R u37 Z1880 37),Z2806⟩,⟨⟨Z531,(R Z4000 u22 22),Z531,Z531⟩,Z1227,Z2177,(R u57 Z3013 57)⟩,⟨⟨Z702,Z4075,Z702,Z702⟩,Z1431,Z2420,Z3294⟩,⟨⟨Z891,Z4164,Z891,Z891⟩,Z1566,Z2650,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3755,(R u1 Z36 1),(R u1 Z36 1)⟩,Z917,Z1603,(R (R Z2694 u100 100) u124 124)⟩,⟨⟨(R u71 Z367 71),Z3927,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1127,(R u101 Z1938 101),Z2860⟩,⟨⟨(R u76 Z596 76),Z4023,(R u76 Z596 76),(R u76 Z596 76)⟩,Z1288,(R u101 Z2304 101),(R u121 Z3132 121)⟩,⟨⟨Z754,Z4101,Z754,Z754⟩,Z1500,Z2482,Z3331⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3823,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z969,Z1641,Z2753⟩,⟨⟨Z446,(R Z3968 u100 100),Z446,Z446⟩,(R u71 Z1169 71),Z2032,(R u57 Z2919 57)⟩,⟨⟨Z644,Z4042,Z644,Z644⟩,(R Z1339 u122 122),(R Z2351 u42 42),Z3187⟩,⟨⟨(R u76 Z797 76),Z4121,(R u76 Z797 76),(R u76 Z797 76)⟩,Z1533,Z2541,Z3454⟩⟩,⟨⟨⟨Z290,Z3875,Z290,Z290⟩,Z1017,Z1728,Z2793⟩,⟨⟨(R u106 Z484 106),Z3986,(R u106 Z484 106),(R u106 Z484 106)⟩,Z1212,(R u106 Z2144 106),(R u121 Z2942 121)⟩,⟨⟨Z681,Z4061,Z681,Z681⟩,Z1388,Z2375,Z3240⟩,⟨⟨(R u65 Z849 65),Z4148,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1552,Z2627,Z3566⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3904,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1070 u69 69),(R u101 Z1890 101),Z2829⟩,⟨⟨(R u76 Z573 76),(R (R Z4005 u22 22) u100 100),(R u76 Z573 76),(R u76 Z573 76)⟩,Z1235,Z2219,(R u121 Z3038 121)⟩,⟨⟨(R u7 Z707 7),(R Z4080 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1442 u124 124),Z2433,Z3304⟩,⟨Z897,Z1581,Z2654,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3665,(R u65 Z19 65),(R u65 Z19 65)⟩,Z904,Z1586,Z2660⟩,⟨⟨(R u7 Z337 7),Z3910,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1104,(R u101 Z1898 101),Z2837⟩,⟨⟨(R u76 Z579 76),(R Z4011 u22 22),(R u76 Z579 76),(R u76 Z579 76)⟩,(R u57 Z1248 57),Z2228,(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R u7 Z723 7),Z4088,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1482,Z2448,(R Z3312 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,Z943,Z1614,(R u37 Z2703 37)⟩,⟨⟨Z387,Z3932,Z387,Z387⟩,(R u7 Z1137 7),Z1958,Z2887⟩,⟨⟨Z609,Z4029,Z609,Z609⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2316 101),(R u121 Z3143 121)⟩,⟨⟨Z774,(R Z4107 u100 100),Z774,Z774⟩,Z1507,Z2487,Z3382⟩⟩,⟨⟨⟨Z141,Z3829,Z141,Z141⟩,Z983,Z1655,Z2770⟩,⟨⟨(R u106 (R u76 Z470 76) 106),Z3974,(R u106 (R u76 Z470 76) 106),(R u106 (R u76 Z470 76) 106)⟩,Z1177,(R Z2058 u100 100),(R u57 Z2925 57)⟩,⟨⟨Z652,Z4048,Z652,Z652⟩,(R Z1364 u28 28),(R u106 Z2362 106),(R Z3205 u122 122)⟩,⟨⟨(R u76 Z802 76),Z4128,(R u76 Z802 76),(R u76 Z802 76)⟩,Z1538,(R Z2567 u58 58),Z3500⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3880,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1022,Z1773,Z2798⟩,⟨⟨(R Z515 u12 12),Z3992,(R Z515 u12 12),(R Z515 u12 12)⟩,Z1220,(R u106 Z2161 106),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z693,(R Z4067 u100 100),Z693,Z693⟩,Z1393,Z2408,Z3259⟩,⟨⟨Z864,Z4154,Z864,Z864⟩,Z1557,Z2643,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,(R u65 Z25 65),(R u65 Z25 65)⟩,Z908,Z1591,(R u60 Z2664 60)⟩,⟨⟨(R u7 Z344 7),Z3918,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1120,(R u37 Z1913 37),Z2845⟩,⟨⟨(R u76 Z586 76),(R Z4016 u22 22),(R u76 Z586 76),(R u76 Z586 76)⟩,(R u121 Z1270 121),(R u106 Z2250 106),(R (R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64) u188 188)⟩,⟨⟨(R u71 Z740 71),Z4092,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1490,Z2464,Z3317⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3780,(R u65 Z67 65),(R u65 Z67 65)⟩,Z948,(R Z1630 u64 64),(R u101 Z2734 101)⟩,⟨⟨(R u65 Z415 65),Z3960,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1146 7),(R u37 (R u7 Z1974 7) 37),Z2904⟩,⟨⟨Z626,Z4034,Z626,Z626⟩,Z1322,Z2325,Z3158⟩,⟨⟨Z787,(R Z4112 u100 100),Z787,Z787⟩,Z1516,(R u121 Z2516 121),Z3388⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3837,(R u76 Z178 76),(R u76 Z178 76)⟩,Z997,(R u37 (R u1 Z1677 1) 37),Z2783⟩,⟨⟨(R u76 Z477 76),Z3979,(R u76 Z477 76),(R u76 Z477 76)⟩,Z1199,(R Z2086 u42 42),(R u121 Z2935 121)⟩,⟨⟨Z661,(R Z4053 u100 100),Z661,Z661⟩,Z1373,(R u106 Z2368 106),(R Z3210 u122 122)⟩,⟨⟨Z811,Z4140,Z811,Z811⟩,Z1543,(R Z2591 u122 122),Z3508⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3886,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1051,Z1833,Z2802⟩,⟨⟨(R u76 Z525 76),Z3997,(R u76 Z525 76),(R u76 Z525 76)⟩,Z1224,(R (R u106 Z2168 106) u122 122),(R u57 Z3010 57)⟩,⟨⟨Z699,Z4072,Z699,Z699⟩,Z1425,Z2414,Z3263⟩,⟨⟨Z879,Z4160,Z879,Z879⟩,Z1562,Z2647,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3746,(R u65 Z33 65),(R u65 Z33 65)⟩,Z913,Z1597,Z2677⟩,⟨⟨(R u71 Z364 71),Z3924,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1124,(R u101 Z1935 101),Z2856⟩,⟨⟨(R u76 Z593 76),Z4020,(R u76 Z593 76),(R u76 Z593 76)⟩,(R u121 Z1277 121),(R u37 Z2278 37),(R u57 Z3111 57)⟩,⟨⟨(R u71 Z748 71),Z4096,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1497,Z2475,Z3324⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3789,(R u65 Z71 65),(R u65 Z71 65)⟩,Z961,Z1636,(R u101 Z2742 101)⟩,⟨⟨(R u65 Z430 65),Z3965,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1163 71),(R u101 (R u71 Z2000 71) 101),Z2909⟩,⟨⟨Z637,(R Z4038 u100 100),Z637,Z637⟩,(R Z1336 u122 122),Z2343,(R Z3183 u58 58)⟩,⟨⟨Z794,Z4118,Z794,Z794⟩,Z1530,(R u121 Z2529 121),Z3424⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3868,(R Z190 u100 100),(R Z190 u100 100)⟩,Z1003,(R u101 (R u65 Z1703 65) 101),Z2790⟩,⟨⟨(R u106 (R u76 Z481 76) 106),Z3983,(R u106 (R u76 Z481 76) 106),(R u106 (R u76 Z481 76) 106)⟩,(R Z1206 u22 22),(R u121 Z2102 121),(R u121 Z2939 121)⟩,⟨⟨Z676,Z4058,Z676,Z676⟩,Z1381,(R u106 Z2372 106),(R Z3234 u64 64)⟩,⟨⟨(R u65 Z840 65),Z4145,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1549,Z2601,Z3545⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3900,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1058,(R u37 Z1885 37),Z2808⟩,⟨⟨Z535,(R Z4001 u22 22),Z535,Z535⟩,Z1228,Z2191,(R u57 Z3014 57)⟩,⟨⟨Z703,Z4077,Z703,Z703⟩,(R u76 Z1432 76),Z2424,Z3298⟩,⟨⟨Z892,Z4167,Z892,Z892⟩,Z1568,Z2651,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3756,(R u1 Z37 1),(R u1 Z37 1)⟩,Z919,Z1604,(R (R Z2697 u100 100) u124 124)⟩,⟨⟨(R u71 Z368 71),Z3928,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1128,(R u101 Z1939 101),Z2872⟩,⟨⟨(R u76 Z597 76),Z4024,(R u76 Z597 76),(R u76 Z597 76)⟩,Z1305,(R u101 Z2307 101),(R u121 Z3136 121)⟩,⟨⟨Z758,Z4102,Z758,Z758⟩,Z1501,Z2483,Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3824,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z970,Z1642,Z2755⟩,⟨⟨Z457,Z3969,Z457,Z457⟩,(R u71 Z1171 71),Z2051,(R u57 Z2920 57)⟩,⟨⟨(R Z646 u69 69),Z4043,(R Z646 u69 69),(R Z646 u69 69)⟩,(R Z1340 u122 122),(R u106 Z2356 106),Z3188⟩,⟨⟨Z798,Z4122,Z798,Z798⟩,Z1534,Z2554,Z3458⟩⟩,⟨⟨⟨Z291,Z3876,Z291,Z291⟩,Z1018,(R u106 Z1755 106),Z2794⟩,⟨⟨(R u106 Z485 106),(R Z3987 u100 100),(R u106 Z485 106),(R u106 Z485 106)⟩,Z1213,(R u106 Z2148 106),(R u121 Z2943 121)⟩,⟨⟨Z682,Z4063,Z682,Z682⟩,Z1389,Z2379,Z3247⟩,⟨⟨(R u65 Z851 65),Z4149,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1553,Z2630,Z3568⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3905,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1072 u69 69),(R u101 Z1891 101),Z2832⟩,⟨⟨(R u76 Z574 76),(R Z4006 u22 22),(R u76 Z574 76),(R u76 Z574 76)⟩,(R u57 Z1239 57),Z2220,(R u121 Z3039 121)⟩,⟨⟨(R u7 Z710 7),Z4082,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1447,Z2434,Z3305⟩,⟨Z899,Z1582,(R u60 Z2655 60),Z3618⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471599 ok2471599)
