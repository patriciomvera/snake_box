import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2479771 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15435874311) (lf 286725) (lf 286725)) (lf 58827026571307) (lf 15906513101) (lf 1941613)) (node (node (lf 1433745) (lf 13893025846) (lf 1433745) (lf 1433745)) (lf 3959840803) (lf 51682885648454) (lf 811091)) (node (node (lf 118209782210711) (lf 138551887888456) (lf 118209782210711) (lf 118209782210711)) (lf 35738356244535) (lf 123709890928845) (lf 16980549869)) (node (lf 6510092321) (lf 125908377215173) (lf 15772475619) (lf 3178801))) (node (node (node (lf 2483101701) (lf 10201194520) (lf 2483101701) (lf 2483101701)) (lf 59926672416781) (lf 53331750395977) (lf 132507057823949)) (node (node (lf 11879456905) (lf 117660227125306) (lf 11879456905) (lf 11879456905)) (lf 1482901) (lf 119311441764553) (lf 1859795)) (node (node (lf 3959676955) (lf 17046683727) (lf 3959676955) (lf 3959676955)) (lf 96114251527134608856825886) (lf 69825364451415) (lf 9445881521099734106334)) (node (lf 3615787041520735256611) (lf 8486430125394151096454) (lf 9003074085041038983332) (lf 3195219))) (node (node (node (lf 188423) (lf 109962706092076) (lf 188423) (lf 188423)) (lf 7449468967) (lf 6107603027) (lf 61030076833839)) (node (node (lf 10403111059) (lf 126456722931776) (lf 10403111059) (lf 10403111059)) (lf 12953510041) (lf 6241869907) (lf 16577650871)) (node (node (lf 2214846491) (lf 126458870415456) (lf 2214846491) (lf 2214846491)) (lf 4362584112) (lf 9371954918371161129118) (lf 1157564759124345056)) (node (lf 125905692565667) (lf 8560262142083443769540) (lf 9076870068535266164902) (lf 3252619))) (node (node (node (lf 110511187435657) (lf 1474639) (lf 110511187435657) (lf 110511187435657)) (lf 132503030849709) (lf 50583239802900) (lf 9372022478413690945710)) (node (node (lf 954862087250813060) (lf 15435874371) (lf 954862087250813060) (lf 954862087250813060)) (lf 12819325083) (lf 68725718605909) (lf 17114816731)) (node (lf 12819095707) (lf 1728707) (lf 123709622460577) (lf 3326217)) (node (lf 15503515811) (lf 1794255) (lf 16175145161) (lf 1597447)))) (node (node (node (node (lf 1106053) (lf 16912449543) (lf 1106053) (lf 1106053)) (lf 129205167038635) (lf 15906611405) (lf 68726792429645)) (node (node (lf 1695903) (lf 125356540198966) (lf 1695903) (lf 1695903)) (lf 12148170915) (lf 122610110881991) (lf 2023669)) (node (node (lf 1253401) (lf 14362001487) (lf 1253401) (lf 1253401)) (lf 35738356211759) (lf 1008927827197329612) (lf 69827243663423)) (node (lf 53330676293649) (lf 117111747289221) (lf 1876069) (lf 3178821))) (node (node (node (lf 4630814725) (lf 123155503644696) (lf 4630814725) (lf 4630814725)) (lf 11611234469) (lf 12396644407632502292496) (lf 132507057627309)) (node (node (lf 7674638256168252833928) (lf 16107651130) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 34638307680295) (lf 119311441666201) (lf 16980549861)) (node (node (lf 102815008776339) (lf 125358553464916) (lf 102815008776339) (lf 102815008776339)) (lf 140200686117047) (lf 105785658228184424664121374) (lf 9445881518900173848766)) (node (lf 12013854883) (lf 40136939708425) (lf 61029808136231) (lf 3162463))) (node (node (node (lf 1237127) (lf 117659287601196) (lf 1237127) (lf 1237127)) (lf 16040468655) (lf 102157552558725185994768402) (lf 13503584176538449985582)) (node (node (lf 1677893651) (lf 13422362691) (lf 1677893651) (lf 1677893651)) (lf 1482905) (lf 14967087323) (lf 8389615723)) (node (node (lf 2080595991) (lf 126459138850916) (lf 2080595991) (lf 2080595991)) (lf 4362469408) (lf 436900847076114464) (lf 3162371)) (node (lf 15369347237) (lf 8560262142083443769480) (lf 57731273498697) (lf 10201653272))) (node (node (node (lf 3020005381) (lf 15033860192) (lf 3020005381) (lf 3020005381)) (lf 16174686381) (lf 121510330785989) (lf 132507192074449)) (node (node (lf 30238650343447) (lf 16912449603) (lf 30238650343447) (lf 30238650343447)) (lf 16980123835) (lf 68725987057749) (lf 2072701)) (node (lf 14966841503) (lf 55530505183301) (lf 9445746397716005126304) (lf 3260687)) (node (lf 127005875364007) (lf 1925339) (lf 7449960547) (lf 13422878792)))) (node (node (node (node (lf 1204359) (lf 94568200896536) (lf 1204359) (lf 1204359)) (lf 1053944579064430763) (lf 647239) (lf 13429720636300764741676)) (node (node (lf 2214731785) (lf 139650191573046) (lf 2214731785) (lf 2214731785)) (lf 12282388627) (lf 122609976533143) (lf 2007219)) (node (node (lf 17593863929864) (lf 15301640271) (lf 17593863929864) (lf 17593863929864)) (lf 69823350956063) (lf 1135030266232471756) (lf 69827176415294)) (node (lf 123708011454617) (lf 8412670172895966150788) (lf 486445941139210276) (lf 3162443))) (node (node (node (lf 13221568645) (lf 138548666662936) (lf 13221568645) (lf 13221568645)) (lf 8707655931444491223180) (lf 132505178579089) (lf 139104127393965)) (node (node (lf 3422724115) (lf 13087801408) (lf 3422724115) (lf 3422724115)) (lf 34088551858214) (lf 123709622395033) (lf 16443547829)) (node (node (lf 102265185853586) (lf 139652204838996) (lf 102265185853586) (lf 102265185853586)) (lf 140200551866543) (lf 123710025195679) (lf 141304359002305)) (node (lf 1351717) (lf 468414498119122952) (lf 131407143526599) (lf 3342687))) (node (node (node (lf 40133852209157) (lf 138550008840236) (lf 40133852209157) (lf 40133852209157)) (lf 12819226791) (lf 14698602707) (lf 140203907735783)) (node (node (lf 5704425477) (lf 14227767363) (lf 5704425477) (lf 5704425477)) (lf 34638576050203) (lf 14967070931) (lf 8523833435)) (node (node (lf 6375596055) (lf 16108011622) (lf 6375596055) (lf 6375596055)) (lf 17248559281) (lf 123710025212121) (lf 3252619)) (node (lf 125906229502117) (lf 745551) (lf 128108608659657) (lf 1474695))) (node (node (node (lf 112159850864772) (lf 16912908412) (lf 112159850864772) (lf 112159850864772)) (lf 12953460881) (lf 9003002018649834406084) (lf 9445818464107210014896)) (node (node (lf 47832447049751) (lf 13422420040) (lf 47832447049751) (lf 47832447049751)) (lf 12953493677) (lf 8389402717) (lf 68727664902236)) (node (lf 35736342749209) (lf 55531042086981) (lf 6913040483) (lf 3227927)) (node (lf 1908903) (lf 6241787981) (lf 16040960235) (lf 14227767303)))) (node (node (node (node (lf 1597603) (lf 105563317338136) (lf 1597603) (lf 1597603)) (lf 59926672416811) (lf 1695943) (lf 139104127639781)) (node (node (lf 5436088337) (lf 109963645616186) (lf 5436088337) (lf 5436088337)) (lf 1482931) (lf 9076770979996205891734) (lf 2023603)) (node (node (lf 10268876937) (lf 1966159) (lf 10268876937) (lf 10268876937)) (lf 69823216705583) (lf 53332690034719) (lf 141304358756543)) (node (lf 2617548835) (lf 98531217785703672605851654) (lf 9003074085041039229092) (lf 3342667))) (node (node (node (lf 13221666949) (lf 102266124582956) (lf 13221666949) (lf 13221666949)) (lf 4228259887) (lf 132506252353681) (lf 9298226494919463764140)) (node (node (lf 3025491222364862709779) (lf 116561118134336) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 9076653868811560468630) (lf 1008925627905540248) (lf 17114783959)) (node (node (lf 50579682574356) (lf 16107880534) (lf 50579682574356) (lf 50579682574356)) (lf 7084410014100092207262) (lf 140202699612375) (lf 141304224686305)) (node (lf 10773348923200854310916) (lf 119310502125765) (lf 9076870068535266394310) (lf 3244399))) (node (node (node (lf 10268778629) (lf 12886376512) (lf 10268778629) (lf 10268778629)) (lf 1450033) (lf 1744981) (lf 140203773485231)) (node (node (lf 117110136316053) (lf 15033172035) (lf 117110136316053) (lf 117110136316053)) (lf 549473243359428634) (lf 1810525) (lf 16980599019)) (node (node (lf 10805829783) (lf 17047617662) (lf 10805829783) (lf 10805829783)) (lf 680003) (lf 123710025179297) (lf 3350935)) (node (lf 56628540137507) (lf 1695949) (lf 15638257865) (lf 12483354682))) (node (node (node (lf 647215) (lf 12214362166) (lf 647215) (lf 647215)) (lf 1466419) (lf 9003002017000365523092) (lf 9445818463007429755056)) (node (node (lf 118207768879251) (lf 123158724870216) (lf 118207768879251) (lf 118207768879251)) (lf 105565599989932) (lf 8389369933) (lf 16980599021)) (node (lf 4362346521) (lf 97926681079912863791333380) (lf 6913024035) (lf 3211559)) (node (lf 1908873) (lf 7315628109) (lf 16040943843) (lf 15033171975))))) (node (node (node (node (node (lf 286727) (lf 15436144742) (lf 286727) (lf 286727)) (lf 32438613270563) (lf 14832738501) (lf 68726792478821)) (node (node (lf 1302663) (lf 116560447045686) (lf 1302663) (lf 1302663)) (lf 3959840787) (lf 51682885648406) (lf 811059)) (node (node (lf 6715326495144419672198) (lf 139651399532616) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35738356244527) (lf 139103322218709) (lf 16980484317)) (node (lf 35736342700049) (lf 117111478853765) (lf 15504007331) (lf 3326257))) (node (node (node (lf 4630585349) (lf 13892780056) (lf 4630585349) (lf 4630585349)) (lf 486415151055323148) (lf 53331750395921) (lf 132507057823917)) (node (node (lf 11879587985) (lf 123157785346106) (lf 11879587985) (lf 11879587985)) (lf 2007221) (lf 119311441764505) (lf 1859763)) (node (node (lf 3959644179) (lf 17047347326) (lf 3959644179) (lf 3959644179)) (lf 96114251522628260181950494) (lf 52232909938719) (lf 9445881521099734106302)) (node (lf 11476967587) (lf 8486466157489704943750) (lf 1892455) (lf 3227987))) (node (node (node (lf 319495) (lf 11543371820) (lf 319495) (lf 319495)) (lf 7449600047) (lf 5704933395) (lf 69826438324271)) (node (node (lf 12013756563) (lf 16107700288) (lf 12013756563) (lf 12013756563)) (lf 1499289) (lf 8255152219) (lf 1144050110474928310)) (node (node (lf 2214846487) (lf 16107962464) (lf 2214846487) (lf 2214846487)) (lf 4362584096) (lf 9371950412022486253726) (lf 1157564759124213952)) (node (lf 125906229436579) (lf 7969930299079227113608) (lf 9076870067985174806694) (lf 3187075))) (node (node (node (lf 13490069641) (lf 1695924) (lf 13490069641) (lf 13490069641)) (lf 12953460911) (lf 46734747664404) (lf 132507192107241)) (node (node (lf 1237015) (lf 15436636262) (lf 1237015) (lf 1237015)) (lf 9224227823600260169882) (lf 6241869909) (lf 17114816699)) (node (lf 14966579355) (lf 1859779) (lf 9445746397716005191888) (lf 3162383)) (node (lf 15503581351) (lf 1925327) (lf 1925227) (lf 1105987)))) (node (node (node (node (lf 1204357) (lf 16912539772) (lf 1204357) (lf 1204357)) (lf 129205167022243) (lf 8707854109071898083468) (lf 68726792429613)) (node (node (lf 1695919) (lf 126456051843126) (lf 1695919) (lf 1695919)) (lf 12148170899) (lf 135804653084887) (lf 2056437)) (node (node (lf 17593863946260) (lf 14362992726) (lf 17593863946260) (lf 17593863946260)) (lf 35738356211743) (lf 1135030266232520916) (lf 69826438225983)) (node (lf 123705863954585) (lf 125908377182341) (lf 486445941139456068) (lf 3227973))) (node (node (node (lf 2508919334607006007301) (lf 125354526933016) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 11611234445) (lf 123709085556937) (lf 139104127590605)) (node (node (lf 1204243) (lf 138550948364346) (lf 1204243) (lf 1204243)) (lf 34638307680279) (lf 123709622493385) (lf 16980549845)) (node (node (lf 120407194820755) (lf 126458065109076) (lf 120407194820755) (lf 120407194820755)) (lf 140200686117039) (lf 105785658223678075989245982) (lf 9408965512754617893054)) (node (lf 12013887651) (lf 44535120437257) (lf 495453140528414790) (lf 3211615))) (node (node (node (lf 1368199) (lf 123156845821996) (lf 1368199) (lf 1368199)) (lf 11745452199) (lf 14430150867) (lf 132507192090855)) (node (node (lf 5704425491) (lf 13423370312) (lf 5704425491) (lf 5704425491)) (lf 1581209) (lf 14832853203) (lf 8389615707)) (node (node (lf 4228112411) (lf 16107995236) (lf 4228112411) (lf 4228112411)) (lf 1581247) (lf 53332622934048) (lf 3187075)) (node (lf 12148056197) (lf 8560262142083443753096) (lf 7047274569) (lf 11543085063))) (node (node (node (lf 5167751181) (lf 15302295652) (lf 5167751181) (lf 5167751181)) (lf 106114751766673) (lf 117112149942421) (lf 132507192074417)) (node (node (lf 47830836387863) (lf 16913031292) (lf 47830836387863) (lf 47830836387863)) (lf 12550840493) (lf 6510321749) (lf 68727664902236)) (node (lf 1318945) (lf 55531042054213) (lf 9445746397715736690848) (lf 3293455)) (node (lf 8486322024707295297670) (lf 1053962173398220994) (lf 8255299691) (lf 1695751)))) (node (node (node (node (lf 1335431) (lf 12080840728) (lf 1335431) (lf 1335431)) (lf 1053944578930204834) (lf 778319) (lf 132507057873125)) (node (node (lf 3288473609) (lf 105565599039546) (lf 3288473609) (lf 3288473609)) (lf 12550824099) (lf 9076798002144061571270) (lf 2056439)) (node (node (lf 88520954929301) (lf 15302516836) (lf 88520954929301) (lf 88520954929301)) (lf 34638576148527) (lf 1826911) (lf 69826371108926)) (node (lf 123708011454609) (lf 1630279) (lf 128108474425541) (lf 3195211))) (node (node (node (lf 10000375941) (lf 139648178307096) (lf 10000375941) (lf 10000375941)) (lf 1433647) (lf 132506252353737) (lf 9298240007368016167084)) (node (node (lf 5570207763) (lf 109964048269376) (lf 5570207763) (lf 5570207763)) (lf 34088551858198) (lf 1008925627905638600) (lf 16443416757)) (node (node (lf 119857371898002) (lf 123159664394326) (lf 119857371898002) (lf 119857371898002)) (lf 140200551866527) (lf 140202833862871) (lf 141304358904033)) (node (lf 55528357404707) (lf 468418346611163144) (lf 127008828350631) (lf 3178861))) (node (node (node (lf 40133852274697) (lf 139649520484396) (lf 40133852274697) (lf 40133852274697)) (lf 16040452263) (lf 14430134419) (lf 132507192058031)) (node (node (lf 117108257235091) (lf 14228676692) (lf 117108257235091) (lf 117108257235091)) (lf 279255615845777434) (lf 16846151899) (lf 8523833403)) (node (node (lf 6375858207) (lf 138553901154406) (lf 6375858207) (lf 6375858207)) (lf 1597507) (lf 123710025212113) (lf 3260675)) (node (lf 125905692565637) (lf 876623) (lf 15638257893) (lf 12214255623))) (node (node (node (lf 112161729912964) (lf 17047126142) (lf 112161729912964) (lf 112161729912964)) (lf 16174817457) (lf 8117540287063797563540) (lf 8892402629997261095088)) (node (node (lf 84023517438318590189256710) (lf 13893173320) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 16980123829) (lf 68725718556749) (lf 8389492828)) (node (lf 53328528793625) (lf 55530505150469) (lf 7181475939) (lf 3277079)) (node (lf 1450149) (lf 7315529805) (lf 15906726115) (lf 14228185172)))) (node (node (node (node (lf 873787397950718084) (lf 10201096216) (lf 873787397950718084) (lf 873787397950718084)) (lf 59926403964965) (lf 1827023) (lf 130307900350637)) (node (node (lf 5436219409) (lf 12482895930) (lf 5436219409) (lf 5436219409)) (lf 12148170901) (lf 9076798002144061472918) (lf 2056419)) (node (node (lf 10805780617) (lf 1966287) (lf 10805780617) (lf 10805780617)) (lf 69823216705567) (lf 69825498701911) (lf 140204310388959)) (node (lf 2886000675) (lf 98531217821735768159698950) (lf 8707908163813707907236) (lf 3178833))) (node (node (node (lf 13221798021) (lf 105564659515436) (lf 13221798021) (lf 13221798021)) (lf 7449485359) (lf 8265082710607389065360) (lf 9298240007367613317292)) (node (node (lf 10134659219) (lf 117660629778496) (lf 10134659219) (lf 10134659219)) (lf 12953510069) (lf 1008925627771322520) (lf 17114783927)) (node (node (lf 50579682574348) (lf 138552827412566) (lf 50579682574348) (lf 50579682574348)) (lf 9371810785588483047582) (lf 122610245099679) (lf 141304224686273)) (node (lf 11611185315) (lf 110514274869385) (lf 9076870068535266394278) (lf 3285391))) (node (node (node (lf 110511187370117) (lf 1474627) (lf 110511187370117) (lf 110511187370117)) (lf 35737416622125) (lf 51132995625029) (lf 140203773452463)) (node (node (lf 117110136283269) (lf 15033983072) (lf 117110136283269) (lf 117110136283269)) (lf 549471593488007194) (lf 53332555817045) (lf 16980599003)) (node (node (lf 12819112095) (lf 139654889193596) (lf 12819112095) (lf 12819112095)) (lf 811075) (lf 141302345490641) (lf 3178761)) (node (lf 56628540203047) (lf 1679555) (lf 132506789388489) (lf 12885426183))) (node (node (node (lf 9961593105864873607174) (lf 13087719478) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3959873587) (lf 9003002018649834291348) (lf 1007715)) (node (node (lf 118208171548823) (lf 125357748158536) (lf 118208171548823) (lf 118208171548823)) (lf 138551351525548) (lf 123709890978005) (lf 16980599005)) (node (lf 6509830169) (lf 117111747322053) (lf 15504023779) (lf 3227943)) (node (lf 1044931881714614408) (lf 3984911095072614285324) (lf 16040943787) (lf 15033491552))))) (node (node (node (node (node (lf 286739) (lf 1966087) (lf 286739) (lf 286739)) (lf 58827831877675) (lf 15906480325) (lf 59930565189677)) (node (node (lf 1433735) (lf 117659958689846) (lf 1433735) (lf 1433735)) (lf 12282405043) (lf 47834259308566) (lf 679987)) (node (node (lf 7895918115861830975622) (lf 14227767375) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 35738356244511) (lf 139103322218701) (lf 9445872513900345131228)) (node (lf 53328528744465) (lf 125907571875973) (lf 15772442787) (lf 3277119))) (node (node (node (lf 2483200005) (lf 116558433779736) (lf 2483200005) (lf 2483200005)) (lf 486413501586505740) (lf 53331750363153) (lf 139104396091597)) (node (node (lf 14027071633) (lf 125356808634426) (lf 14027071633) (lf 14027071633)) (lf 12148056213) (lf 123709622509769) (lf 1728691)) (node (node (lf 6107389979) (lf 117661971955796) (lf 6107389979) (lf 6107389979)) (lf 140200686117051) (lf 69825364418591) (lf 9445881521099733975230)) (node (lf 12013838499) (lf 1646665) (lf 61029942616103) (lf 3277139))) (node (node (node (lf 581639) (lf 13892943916) (lf 581639) (lf 581639)) (lf 11879702699) (lf 6107619411) (lf 69826438291503)) (node (node (lf 7748434236364146507923) (lf 138551351017536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1581237) (lf 6376087579) (lf 2056315)) (node (node (lf 4228128799) (lf 138553498501216) (lf 4228128799) (lf 4228128799)) (lf 35738289045536) (lf 1843297) (lf 1157564758318907584)) (node (lf 12148121765) (lf 8560226109437932765320) (lf 1908841) (lf 3219847))) (node (node (node (lf 13490135177) (lf 14228553812) (lf 13490135177) (lf 13490135177)) (lf 16174686383) (lf 50583239688212) (lf 141303419363565)) (node (node (lf 30238247673875) (lf 1966147) (lf 30238247673875) (lf 30238247673875)) (lf 12953542837) (lf 8389369947) (lf 16846250171)) (node (lf 12819095703) (lf 1613893) (lf 8302034753247350751392) (lf 3211535)) (node (lf 15503646887) (lf 1794243) (lf 7449976939) (lf 1597575)))) (node (node (node (node (lf 1335429) (lf 17046683655) (lf 1335429) (lf 1335429)) (lf 837765199746654370) (lf 1695823) (lf 59930162339885)) (node (node (lf 927837191354318982) (lf 16107618358) (lf 927837191354318982) (lf 927837191354318982)) (lf 12550856883) (lf 122610110881943) (lf 2007267)) (node (node (lf 13745371906056) (lf 15033172047) (lf 13745371906056) (lf 13745371906056)) (lf 69823350956087) (lf 1135030266232520908) (lf 69827176546398)) (node (lf 123708011454623) (lf 7822338331541218279556) (lf 486445941139456036) (lf 3227975))) (node (node (node (lf 9463472261) (lf 126454038577176) (lf 9463472261) (lf 9463472261)) (lf 11879686285) (lf 132505178579145) (lf 139104127590573)) (node (node (lf 1543675923) (lf 139650460008506) (lf 1543675923) (lf 1543675923)) (lf 30239992635415) (lf 123709622493337) (lf 16980549813)) (node (node (lf 120409073901723) (lf 16107864148) (lf 120409073901723) (lf 120409073901723)) (lf 140200686117023) (lf 123710025195735) (lf 141304359002353)) (node (lf 15235113123) (lf 57729796874249) (lf 495453140528414758) (lf 3277151))) (node (node (node (lf 1630343) (lf 125355869110316) (lf 1630343) (lf 1630343)) (lf 12819226795) (lf 14698586323) (lf 140203907735787)) (node (node (lf 1677893637) (lf 1695811) (lf 1677893637) (lf 1677893637)) (lf 105565331554456) (lf 16846135515) (lf 8389615675)) (node (node (lf 6375596059) (lf 138553766936676) (lf 6375596059) (lf 6375596059)) (lf 12953575601) (lf 53332622835744) (lf 3195139)) (node (lf 15369412773) (lf 647245) (lf 7047258185) (lf 11543830572))) (node (node (node (lf 112711552868493) (lf 15436513382) (lf 112711552868493) (lf 112711552868493)) (lf 132504104607917) (lf 121510599237829) (lf 132507057856721)) (node (node (lf 47832447000599) (lf 17046683715) (lf 47832447000599) (lf 47832447000599)) (lf 16980074677) (lf 68725987057741) (lf 8389607532)) (node (lf 2214846489) (lf 46734143692805) (lf 9445746396616225063072) (lf 3326223)) (node (lf 1450151) (lf 1679437) (lf 7449960491) (lf 1105999)))) (node (node (node (node (lf 1335443) (lf 100065759117336) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 909391) (lf 139104396091627)) (node (node (lf 5435957257) (lf 12482797626) (lf 5435957257) (lf 5435957257)) (lf 12550824083) (lf 8191327264458147414166) (lf 2023651)) (node (node (lf 10805780631) (lf 15435874383) (lf 10805780631) (lf 10805780631)) (lf 34638576148511) (lf 53332690034775) (lf 141304358985967)) (node (lf 864779649745617040) (lf 56630687899719) (lf 130307497681093) (lf 3244363))) (node (node (node (lf 13221601413) (lf 12081004588) (lf 13221601413) (lf 13221601413)) (lf 3288719403) (lf 123709085524113) (lf 8855504637150434525356)) (node (node (lf 1812127763) (lf 12885549120) (lf 1812127763) (lf 1812127763)) (lf 30239925518358) (lf 1008925627905638552) (lf 1135041811574325428)) (node (node (lf 6241394709) (lf 125358687682646) (lf 6241394709) (lf 6241394709)) (lf 140200551833775) (lf 123710025162911) (lf 141304358904001)) (node (lf 55528357404677) (lf 468418346611146760) (lf 135805726941383) (lf 3162479))) (node (node (node (lf 9739988966106397196292) (lf 12215287862) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 16040583343) (lf 14698569875) (lf 140203907735727)) (node (node (lf 117110136283283) (lf 14362001475) (lf 117110136283283) (lf 117110136283283)) (lf 549473243359494186) (lf 14967070875) (lf 8255135803)) (node (node (lf 3468267126628559306774) (lf 139653412798566) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 565315) (lf 141302345490653) (lf 3285391)) (node (lf 125906229436549) (lf 876635) (lf 132506789404873) (lf 12214919222))) (node (node (node (lf 647185) (lf 102266795671606) (lf 647185) (lf 647185)) (lf 16174686353) (lf 9003002018649834406036) (lf 9445818464107209818288)) (node (node (lf 84023517546408279781031942) (lf 116561655005256) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16980123821) (lf 6241820749) (lf 17249050875)) (node (lf 53330676293663) (lf 55531042021381) (lf 6778806307) (lf 3195163)) (node (lf 1908901) (lf 6241755205) (lf 16846266603) (lf 14362001415)))) (node (node (node (node (lf 1089541) (lf 13087473688) (lf 1089541) (lf 1089541)) (lf 26941055082509) (lf 1958095) (lf 139104127639725)) (node (node (lf 10805715085) (lf 13893058618) (lf 10805715085) (lf 10805715085)) (lf 12148170901) (lf 9076798001593970114710) (lf 2056403)) (node (node (lf 7969714099905612644488) (lf 16912449615) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 69823216672815) (lf 53332690001951) (lf 140204310388927)) (node (lf 3422871587) (lf 127008023060679) (lf 9003056068993060733092) (lf 3211601))) (node (node (node (lf 1105927) (lf 11543273516) (lf 1105927) (lf 1105927)) (lf 7449468971) (lf 1728595) (lf 1957999)) (node (node (lf 10403094675) (lf 123158187999296) (lf 10403094675) (lf 10403094675)) (lf 1499317) (lf 1794139) (lf 16577781975)) (node (node (lf 50579682525196) (lf 139652339056726) (lf 50579682525196) (lf 50579682525196)) (lf 1581121) (lf 140202699579551) (lf 141304224555201)) (node (lf 12148056227) (lf 119311039013063) (lf 8781695141208057757862) (lf 3309935))) (node (node (node (lf 13490004101) (lf 1597620) (lf 13490004101) (lf 13490004101)) (lf 35737416605713) (lf 46734814781461) (lf 8855513644349823500462)) (node (node (lf 810731505810817156) (lf 15301640259) (lf 810731505810817156) (lf 810731505810817156)) (lf 4501284809600976371738) (lf 68725987057755) (lf 16980598971)) (node (lf 14966595743) (lf 1614019) (lf 123709890961617) (lf 3211529)) (node (lf 10846928735012479320070) (lf 1794253) (lf 16175145189) (lf 12886007872))) (node (node (node (lf 1187975) (lf 109963377180726) (lf 1187975) (lf 1187975)) (lf 3691405347) (lf 1761367) (lf 1007699)) (node (node (lf 118209782161559) (lf 126457259802696) (lf 118209782161559) (lf 118209782161559)) (lf 138550948823212) (lf 139103322218715) (lf 17249050861)) (node (lf 4362346513) (lf 125907840344261) (lf 15772459235) (lf 3309863)) (node (lf 1400875) (lf 14027432133) (lf 15772442795) (lf 15301640199))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1966215) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102815948431523) (lf 13758931085) (lf 68726792478765)) (node (node (lf 1433759) (lf 123157516910646) (lf 1433759) (lf 1433759)) (lf 12550840499) (lf 51682885550102) (lf 67076786634802)) (node (node (lf 7896026205551489900678) (lf 14228774996) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 69823350956091) (lf 139103053717709) (lf 2089087)) (node (lf 53330676293657) (lf 125908377247941) (lf 8634112179769926238370) (lf 3350935))) (node (node (node (lf 4630683653) (lf 117657945423896) (lf 4630683653) (lf 4630683653)) (lf 11879686315) (lf 12396576851988690042896) (lf 139104396091565)) (node (node (lf 14027202705) (lf 126456320278586) (lf 14027202705) (lf 14027202705)) (lf 1499191) (lf 123709622509721) (lf 9224480056518695862450)) (node (node (lf 10404369013426501148690) (lf 123159530176596) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115691372719) (lf 105784551419033653416149022) (lf 9445881521099197104318)) (node (lf 11476983971) (lf 44535120453701) (lf 61029808365607) (lf 3342675))) (node (node (node (lf 1122439) (lf 116559775957036) (lf 1122439) (lf 1122439)) (lf 12819243183) (lf 5839151123) (lf 13503516619794991923246)) (node (node (lf 1220629) (lf 139650862661696) (lf 1220629) (lf 1220629)) (lf 12953493657) (lf 4501428942933745877018) (lf 8523849851)) (node (node (lf 6375612447) (lf 139653010145376) (lf 6375612447) (lf 6375612447)) (lf 35738289045536) (lf 53332622934096) (lf 1157563658807279808)) (node (lf 11611185285) (lf 8560262138234951729288) (lf 7047274597) (lf 10200743943))) (node (node (node (lf 3020038157) (lf 14362771542) (lf 3020038157) (lf 3020038157)) (lf 132504104607919) (lf 119311307530437) (lf 132507192107217)) (node (node (lf 47830433718291) (lf 1966275) (lf 47830433718291) (lf 47830433718291)) (lf 12953542829) (lf 53332555767885) (lf 16846119099)) (node (lf 14966579351) (lf 46734412161093) (lf 9445746397716005191840) (lf 3244303)) (node (lf 127005875298467) (lf 1925315) (lf 7315742819) (lf 13422362631)))) (node (node (node (node (lf 1597573) (lf 17046757502) (lf 1597573) (lf 1597573)) (lf 1053937981860438178) (lf 663631) (lf 68726792233005)) (node (node (lf 1187857) (lf 138550679928886) (lf 1187857) (lf 1187857)) (lf 12282388643) (lf 122609976631495) (lf 2007251)) (node (node (lf 17593863946248) (lf 15034081376) (lf 17593863946248) (lf 17593863946248)) (lf 69823350956079) (lf 1135028616763703500) (lf 69827176546366)) (node (lf 123705863905425) (lf 8412634141899923931268) (lf 468429893160960036) (lf 3342663))) (node (node (node (lf 10000343173) (lf 16107372568) (lf 10000343173) (lf 10000343173)) (lf 15906218125) (lf 132506252353741) (lf 130307497500845)) (node (node (lf 1812111379) (lf 12885450816) (lf 1812111379) (lf 1812111379)) (lf 34638307581975) (lf 119311307448473) (lf 16443547861)) (node (node (lf 120409073868947) (lf 138552693194836) (lf 120409073868947) (lf 120409073868947)) (lf 140200551866551) (lf 140202833862875) (lf 141304359002337)) (node (lf 8338730055520019054755) (lf 468418346611163204) (lf 468430992672604198) (lf 3318163))) (node (node (node (lf 1122313) (lf 16107536428) (lf 1122313) (lf 1122313)) (lf 16040452267) (lf 14295916691) (lf 132507192090799)) (node (node (lf 5704458261) (lf 1597519) (lf 5704458261) (lf 5704458261)) (lf 1531963) (lf 14832853147) (lf 8523833451)) (node (node (lf 4228112407) (lf 139653278580836) (lf 4228112407) (lf 4228112407)) (lf 1581217) (lf 53332488618016) (lf 3227907)) (node (lf 15369281669) (lf 876621) (lf 132506789404901) (lf 1474567))) (node (node (node (lf 94567664820356) (lf 1966260) (lf 94567664820356) (lf 94567664820356)) (lf 132503030833297) (lf 119311307415701) (lf 9445818464107210014928)) (node (node (lf 47832446984211) (lf 17047249022) (lf 47832446984211) (lf 47832446984211)) (lf 16980074669) (lf 6510321741) (lf 8389607516)) (node (lf 4362346527) (lf 55530236715013) (lf 1859683) (lf 3211543)) (node (lf 11879637129) (lf 5436448837) (lf 4501501009324950700074) (lf 1695879)))) (node (node (node (node (lf 1597587) (lf 102264782405656) (lf 1597587) (lf 1597587)) (lf 26941055131685) (lf 1712335) (lf 132507057873069)) (node (node (lf 3288604689) (lf 13087752250) (lf 3288604689) (lf 3288604689)) (lf 6863008549520194945170) (lf 9076798002144061571222) (lf 2023635)) (node (node (lf 10805780629) (lf 15436734566) (lf 10805780629) (lf 10805780629)) (lf 69823216705591) (lf 69825498701915) (lf 141304358887647)) (node (lf 1335331) (lf 98530627489893313900199942) (lf 9003074085041039229124) (lf 3260747))) (node (node (node (lf 11074183301) (lf 100067101294636) (lf 11074183301) (lf 11074183301)) (lf 3288719399) (lf 132505178546321) (lf 9298240007368015970476)) (node (node (lf 5570256915) (lf 13893107776) (lf 5570256915) (lf 5570256915)) (lf 34088551759894) (lf 977398781112287384) (lf 17114783975)) (node (node (lf 17593931038732) (lf 126458199326806) (lf 17593931038732) (lf 17593931038732)) (lf 140200551833759) (lf 140202833862815) (lf 141304358772929)) (node (lf 1315075282931302404) (lf 114912455614661) (lf 131407143297191) (lf 3211631))) (node (node (node (lf 9740205138888510980100) (lf 12483723322) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 8781505959783715651750) (lf 8043744303020015894674) (lf 140203773485287)) (node (node (lf 117108257235077) (lf 14362894422) (lf 117108257235077) (lf 117108257235077)) (lf 549473243359494170) (lf 9224371956933029675162) (lf 17114833147)) (node (node (lf 10805829787) (lf 16913399932) (lf 10805829787) (lf 10805829787)) (lf 581699) (lf 123710025212065) (lf 3326211)) (node (lf 1368103) (lf 12175328519692063703106) (lf 16175145191) (lf 12482723847))) (node (node (node (lf 647199) (lf 105565330604086) (lf 647199) (lf 647199)) (lf 132504104607889) (lf 9002984002601856041108) (lf 9445818464106941382832)) (node (node (lf 87421443301523) (lf 117661166649416) (lf 87421443301523) (lf 87421443301523)) (lf 16980025517) (lf 8389369941) (lf 139105067180253)) (node (lf 2214797329) (lf 97926090784102505085681668) (lf 7181492323) (lf 3178789)) (node (lf 1908913) (lf 7315497029) (lf 15906726059) (lf 14362402902)))) (node (node (node (node (lf 1409359877) (lf 109961363914776) (lf 1409359877) (lf 1409359877)) (lf 59926672416805) (lf 1712209) (lf 139104396091621)) (node (node (lf 10805715081) (lf 116560715481146) (lf 10805715081) (lf 10805715081)) (lf 99517816152213) (lf 123709622509781) (lf 2056371)) (node (node (lf 1269787) (lf 16913129596) (lf 1269787) (lf 1269787)) (lf 69823216672799) (lf 69825498701855) (lf 140203773386943)) (node (lf 6644097059) (lf 7896134315035445444742) (lf 9003074083391570215076) (lf 3342673))) (node (node (node (lf 73735) (lf 13087637548) (lf 73735) (lf 73735)) (lf 4228243495) (lf 5839167571) (lf 69826438324327)) (node (node (lf 12013707411) (lf 125357211287616) (lf 12013707411) (lf 12013707411)) (lf 1581239) (lf 6376104027) (lf 16577781943)) (node (node (lf 1302559) (lf 125359358771296) (lf 1302559) (lf 1302559)) (lf 35738289045536) (lf 8265145767599913156766) (lf 141303419248833)) (node (lf 15369281699) (lf 128107668906183) (lf 9076843046387410583718) (lf 3342703))) (node (node (node (lf 10268844169) (lf 13423247432) (lf 10268844169) (lf 10268844169)) (lf 1369121227842879504) (lf 50583239802948) (lf 9372026984762365821102)) (node (node (lf 954862087250813074) (lf 15302418532) (lf 954862087250813074) (lf 954862087250813074)) (lf 12819325099) (lf 6510321755) (lf 17114816747)) (node (lf 10671579287) (lf 1630403) (lf 123709890961569) (lf 3227913)) (node (lf 10847144907794593103878) (lf 1925325) (lf 15638241481) (lf 548871))) (node (node (node (lf 1302673) (lf 12214460470) (lf 1302673) (lf 1302673)) (lf 3691405331) (lf 52232641470487) (lf 1007667)) (node (node (lf 118209782145171) (lf 16107765832) (lf 118209782145171) (lf 118209782145171)) (lf 1564735) (lf 139103053766869) (lf 17249050845)) (node (lf 6509830161) (lf 112713432342661) (lf 15369789603) (lf 3326247)) (node (lf 32438747504683) (lf 14832771277) (lf 9224444023324234498218) (lf 15301927012))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xaca4aec38108e1 0xc2c4afc4830d0a 0x12124b0c0f10a3a 0xf9c00d496381da) (w 0x2596278854687cf 0x97c3b187c30f01 0x25a604b896780f6 0x1bb24b5c2690ce1)) (q (w 0x1d643ab496d8d9a 0x18043764757800e 0x143e1f4850e92df 0x1e524b8c5030e09) (w 0x1c1eb874f0f82 0x1fc040833892e7 0x25de0c0834292eb 0x14141f5497985fe))) (q (q (w 0x141c1f5497b89fa 0x1d443a7497d89fe 0x1f143b2497f800e 0x2606003807b0e9a) (w 0x4e403481230242 0x11543534983827a 0x261e15e887c930b 0xd0a4c4c30112ed)) (q (w 0x61c1a1498b82f2 0x263e3118598931b 0x264631181d10b31 0x7aa4c9c1d703f5) (w 0x13c42a54995834e 0x1ec3ac876c932f 0x1bca3b6c78f0eb3 0xad23c7c60109b2)))) (q (q (q (w 0x1d6a4ccc5ad0d06 0x1ec02b87630f86 0x26760bc83489337 0x11824cfc04f021d) (w 0x268e21f89a189ee 0x1bba4d2c2c910bd 0x113c23a49a789ee 0x112c24949a981a6)) (q (w 0x26b622584969357 0x40a4d7c5130e19 0x16ea4d8c15f0182 0x1a9a4d9c57b0ba6) (w 0x6042a549b58dba 0x112c24c49b789d6 0x26ee18683409373 0x16724dec50308e9))) (q (q (w 0x1e4a233c6a108ce 0x1ec1eb87650f8a 0x270618b8710937f 0x19da099c1630265) (w 0x176c437416384e6 0x9cc33849c390d6 0x271e39788bc938b 0x225e44b87d90035)) (q (w 0x6a4e4c44f0189 0x241c04649cb81a6 0x1a8423849cd8fe6 0x273e35783810b2e) (w 0x27462b885c70b1d 0x6a4e9c4330791 0xb2c42c48d391a6 0x21324ebc2c913ab))))) (q (q (q (q (w 0x13ac23249d9838a 0x277606a89c893b7 0x125a3bac7c50ee9 0x10fc23149df8d72) (w 0x15fc4e5847693c3 0x11d24e5c6af0d42 0x98c04649e3889a 0x91c0ad808c84c7)) (q (w 0x1abc1c0859c93cb 0x27a64e888be93cf 0x1bb24f5c6cd0ddd 0x27be36389ed8c16) (w 0x27c61ce86bd0931 0x1c8a4f9c301067d 0x1b5c38249f58ca2 0x1014201870493ef))) (q (q (w 0x27ee0ae819493f3 0x18044fec4d90e09 0x280630f859893ff 0x165a501c62d0b31) (w 0xcb40464a058af6 0x12c42b64a078656 0x1b6c1f54a098866 0x10ac2b64a0b8db2)) (q (w 0x283628d87108857 0x1c92507c317118d 0x1cbc508c5330d72 0x285630f88c29427) (w 0x285e19883330119 0x166250cc79307ad 0xe7424e4a1b8afe 0x287e1c08596943b)))) (q (q (q (w 0xaca510c67f0ddd 0x99433b4a23862e 0x1ce44934a258caa 0x19fc3884a27925a) (w 0x28ae36982d49453 0x28b61d88095075d 0x162a517c43f0905 0x4c2518c5e50bd2)) (q (w 0x1b1c3764a3382c2 0x28de2b8858c946b 0x116e343845b0b15 0x1d2e3a5879107ad) (w 0x28e605182490119 0x23251dc4370119 0xf0a51ec27704ce 0xcc01a811d0922))) (q (q (w 0x28fe2f086788923 0x1c8a4fac6d713e9 0x35c23b4a418d36 0x29162be85969487) (w 0x9940464a478c26 0x292e0df85989493 0x16e2526c44d08e1 0x19ba527c64b0b02)) (q (w 0x294e3268a518c2a 0x1abc0e7838b0b39 0xe042e8859c94ab 0x113423c4a578af6) (w 0x296e1c3847094b3 0x29760ae80a30119 0x1e163b487bb0f09 0x2962191c07b0646)))))) (q (q (q (q (q (w 0x19ec3764a5989fe 0x10c15a4a5f8b1a 0x174c5254a618082 0x38c0854a4b8af6) (w 0x29961c2859c94c7 0x1a6c2be897b0e09 0x75c2d7497b8d52 0xf5c3aa879694cf)) (q (w 0x251c39c89588eab 0x10ae258842a8f2f 0x21ca534c2730cf1 0x174c2cc4a6b8dae) (w 0x29be1b5846494db 0x118a4f0c36b13c1 0x29ba538c58f0d02 0x15c42c54a7389d6))) (q (q (w 0x29de21f845e94eb 0x162a53cc60512e5 0x15c44e889f3043e 0x2244419895502f2) (w 0x171415e82c90bae 0x1e563ca83d694f7 0x117c3a784e30ea2 0x1a042b98575000e)) (q (w 0x29c42c780d10196 0x110c53c845a8e9f 0x6cc34086850882 0x1d3c2318465036a) (w 0x20cc17b8853019e 0x203449086c50592 0x248c50583ed11da 0xdac53586d711de)))) (q (q (q (w 0x17744ac445b8b9a 0x1a6c34581cd0b32 0x1d462e785988e9f 0x253c315874f14d5) (w 0x23bc4918a0b08b6 0x1cec4ac445b8dae 0x29c621f84608e9f 0xd2253cc2f314d5)) (q (w 0x10ac4194a7d8302 0x2242215c16b02f2 0x251c21589f3057a 0x1bec33c825914fa) (w 0x10b43128a6b0dea 0x22b447789231416 0x178453c88c70dba 0x256436b845b1206))) (q (q (w 0x914108442b8dae 0x15b41fe847088b7 0x1a7434584ad0df7 0x1a7434586fa9207) (w 0x29ae17988728df7 0x1b5c53c8179118d 0x60453588c694f3 0x29e44198903128e)) (q (w 0x24c44be8a0b02d6 0x248c36c88ef0856 0x15c42d549038dae 0x167c152887294d7) (w 0xa96315838708f2 0x282c34e869b0d16 0x23bc215893112fa 0x29e636b89230db2))))) (q (q (q (q (w 0x9644ac8a7b0cf1 0xbdc463885314fa 0xd9420283fd05e6 0x248c50586dd115a) (w 0x21cc53c894f11de 0xa8423c4a7f8dae 0x1b644be868b14fe 0x24c4439869d1246)) (q (w 0x29fe36b88ef0856 0x1ea540c3fd0cf1 0x9644f947658eca 0x29ec15e86791122) (w 0x1a74150847906ca 0x1b644be86dd115a 0xbdc429842f1206 0x256431282f3118e))) (q (q (w 0x1a2c47789231416 0x10ac4988a7f128e 0x240e36b88730dae 0x1a2c48182a5129d) (w 0x25f4505869d0d36 0x1b64477842b1262 0x42a152c6d71246 0xc044c5490381da)) (q (w 0x282e37a82a492fb 0x16ba53dc17b0a9d 0x3b41594a7f872a 0x29d61b58a749507) (w 0x2a1607480e51301 0x25ca543c67d08c1 0x11ea544c5770af2 0xd0a239c4730d1e)))) (q (q (q (w 0x1b344f6447b8602 0x2a3627f84d69517 0x2a3e22584a108e9 0x19da548c69708e1) (w 0x1e641eb4a938be2 0x2a5627886ee8f33 0x112c25c4a978d9a 0x1c1254cc47908e6)) (q (w 0x1a4c3448a9b8c4a 0x1adc2c186a6953b 0x1adc32885b8953f 0x1d7e3e0875e9543) (w 0x1a3c5c7c10f15 0x1c423a4c7c30e92 0x14542404aa38d8e 0x194c2dd4aa5888a))) (q (q (w 0x2a9e344868d03c6 0x1662103c207035d 0x83a554c6a9039e 0x1b0435345fb8bf6) (w 0x1f663ec808c9557 0x1bba556c57b1541 0xffc33c4aaf8d8e 0x14441ee850a9563)) (q (w 0x14462ed85968a17 0x166a559c43f0909 0x117a2cdc5a10d1a 0x2ad637785a18cfa) (w 0x2ade20e84170ced 0x1c9e39486930e4d 0xfaa02fc05f0151 0xcdc046472991ce))))))) (q (q (q (q (q (q (w 0x9c41314ab9866a 0xd741af83c084c7 0x2aee31e89ae84e3 0x2af620183ff0781) (w 0x132e26584c90925 0x19e420485f107d5 0x17742cd4abf8cee 0x2b0e26c8aae9583)) (q (w 0x1176340845d0b1d 0xf22562c67d0dd5 0x18c0544ac7809e 0x175432886769593) (w 0xe461ae83909597 0x19d2138c271157d 0x29045504abf8c52 0xabc2424acd8ca2))) (q (q (w 0x1da63dd8768959f 0xc86190878500f5 0x125624a86970935 0x166a24dc6570e45) (w 0x26fa3c2c6230392 0x19e2568c5250a42 0x188c2cd4ad38bba 0x2b5e4f5889295ab)) (q (w 0x27aa3ecc89d0fb1 0x195433a4ad989b2 0x203c35d82b895b7 0x1c9256ec0490096) (w 0x1eda56fc4cd0992 0xf5c32387930f8a 0x2b8627489ea8f27 0x2b8e13782610119)))) (q (q (q (w 0x2b9621984a50ac5 0x1ecc3084ae78a66 0xf5e1eb87910f86 0x16ea308c6c70dd5) (w 0x15fc0d747918d36 0x279605189e48f67 0x1baa574c36b075d 0x1d340034aeb89d2)) (q (w 0x2bb607688a08e9b 0x2bbe35d86e30e55 0x120a3b4c76900f5 0x16e2578c43f01da) (w 0x159a579c6bd073a 0x2a1c3774af58a66 0x26c602489b095ef 0xe82127c24f0bf5))) (q (q (w 0x107433043a186be 0xe7e1af839e8bf7 0x14fa1d1c35f0745 0x106c2a1453f8836) (w 0x161e1b185868a87 0xe3a32fc41d0cbd 0xd8422b438f86ba 0x150620d854088af)) (q (w 0x19720f5c04b03d5 0x92c4ca465d883a 0x41e02481068cc3 0x412081c0490205) (w 0x105c21d41058092 0xe361ae838c8877 0x29724cac6ab14b1 0x1abc52b4a598836))))) (q (q (q (q (w 0x28e620e8a3894af 0x2a9a52ec32f15dd 0x1ac44c84aa78bae 0x3ce02080f29323) (w 0x10a207ac04101e9 0x1141cb4429881e 0xe660228398872f 0x1521cdc0450735)) (q (w 0xfc02b4055807e 0xdde1aa837680af 0x149a294c4130a51 0x104c29545278826) (w 0x191e20a86468a57 0x109a1bcc35506f1 0x10543244427881e 0x11261ac84488c93))) (q (q (w 0x7720efc04303bd 0x9ec51141dd8086 0x28de2e38a369447 0x2a32529c72d14a5) (w 0xd8c4bd4a8d889a 0x1bee28086fa92f7 0x272a4cdc03f1335 0xd6c54449cb86c6)) (q (w 0x1e4e20a87929513 0x2a12016c02d0921 0x2adc13844918082 0x1e3a9800684e3) (w 0x1ea3a9c76700f5 0x1dac03d47638ec6 0x1d9e3d0844880f7 0x11223b5c7a50891)))) (q (q (q (w 0x1e8c22447a18f4e 0x1e8e3e187a88893 0x1d8a3d2c7c30f69 0x1f143a647638f86) (w 0x1e9e3e28a188e9b 0x1e323b3c7c50ecd 0x1f043b8478d8f82 0x1dee3e0877a8ee3)) (q (w 0x1a224c7c10891 0x1ebc03d40078f76 0x1d863c3876080f7 0x1e0a3bfc7870efd) (w 0xd8c00d47838f0e 0xd761ae801a86c7 0x6a1edc3db0035 0xd4c00d436186c2))) (q (q (w 0xd7e1af801a86a7 0x6a1f2c3e50035 0x233c00d47878fc2 0x1ebe465801a8f53) (w 0x6a3dac83f0035 0x237c00d47bb91de 0x1f0e471801a8f83 0x6a3e2c8d70035)) (q (w 0x22c400d47e190ba 0x217643d801a907f 0x6a40ec81d0035 0x236c00d487b91d6) (w 0x6e473801a9163 0xfaa00bc01707d5 0x641f5400f801e 0xfae3f283ea8033)))))) (q (q (q (q (q (w 0xe621cbc357072d 0xd5c1cd439986ae 0xe5e20883968737 0xe6a1ccc4110731) (w 0x10641d0439b8822 0xe7e20c839e8743 0x19821d1c4190745 0x1f8c1a9404b8096)) (q (w 0xd7e026835e86a7 0x1ea2330c03d0f0d 0x1fbc1f547878fda 0x1ea636d8a8c87d7) (w 0x1ed23d7c7e90f5d 0x203c3dd47b58f9a 0x1f063ff87c08f77 0x1f123e1c8030f85))) (q (q (w 0x1fcc46947c58fee 0x1f863e887e08fcb 0x21723f4c7dd107d 0x1f2440e47ed8faa) (w 0x1fce405887a8fdf 0x6a3ffc7fb1161 0x12a4016401b900e 0x1e5430481b8805b)) (q (w 0x6e63a4897f0eee 0xa4c403c35d08f1 0x1f9240ec6910d4a 0x4bc1f2483f802e) (w 0x16f434a85c0825f 0x1a4435284788b7b 0x1a2c34e847690bb 0x3dc09480c490f7)))) (q (q (q (w 0x167a07bc295089e 0x15d434341298d5e 0x102420284789163 0x233e357895c9197) (w 0x234e03084370151 0x235e14a829307c9 0x236e357857d0d4d 0x125424b86bd0741)) (q (w 0x238e37384d691bf 0x239e32b85810bfd 0x149c04b87590f61 0xd043778147097e) (w 0x23ae3638aa30686 0x23be21c87330cf1 0x236448687f91301 0x46608c81fa92bb))) (q (q (w 0x2606345869d08e9 0x286635b86570b71 0xe6a542c6010b19 0x1c921cdc4110eda) (w 0x8143c9476d8a26 0x20fe00c883e951b 0x2bbe00c8017112d 0x2be600c80170fdd)) (q (w 0x2bee00b80190f69 0x1fca57ec0e31445 0x3c3f44aff8512 0x1f82580c019002e) (w 0x2c0e00c8017001e 0x2bea582c0170f81 0x15e40d04afb801e 0x147c4df45798406))))) (q (q (q (q (w 0x5a426b4b078a2e 0x3c5774b0982c2 0x2c2e2b885ae95df 0x2c363a9878d0731) (w 0x2c1e2128421160d 0x1182532c1d514c9 0x1fb2587c0cf09d6 0x220400c800f002e)) (q (w 0x2c4e05d81049623 0x2832581c8631605 0x2c0a58ac6d3060e 0x1e6a58bc62b0c32) (w 0x1d4a58cc4270e96 0x2c3a58dc30f0622 0x22dc5804b1d887e 0xb6e09182da9603))) (q (q (w 0x20fa58fc3071315 0x13c088483f801e 0x47c28984d69643 0xdf42e885969647) (w 0x14461be8510964b 0x136e22084db08c1 0x16ea593c3070e21 0xd6c3434b298c7a)) (q (w 0x104c3864b2b86b2 0x51c3884b2d882a 0x12fc2304b2f828a 0x1cc43a74b318882) (w 0x231c39688c28e9f 0x1ce448c4b338e9e 0xc141a14b35921a 0xd542314b3782e2)))) (q (q (q (w 0x2cc42634b3986b2 0x131e220812509c6 0x2cc639e873b1285 0x2cee20784130a99) (w 0x2cf61b083630d4d 0x2cfe1f883ef08c9 0x2d06397872d1285 0x271c46347978f2e)) (q (w 0x1cc439e8946938f 0x10401f810e8e7b 0x2cac13d88789687 0x1b6436d8af89657) (w 0x53c0854af99046 0x2d1e0c38348968b 0x2d2636c86db1605 0x2d2e437861f10d5))) (q (q (w 0x189400c800f1609 0x1ca2582c94b1226 0x187c31587299236 0x189c3188728969b) (w 0x2c0431288c28c63 0x2c165a68b04969f 0x2d46354861f0e09 0x1b64411800f15f1)) (q (w 0x241c41f4af98db6 0x2d4e2898710907f 0x6400780170fe5 0xc541594b55923e) (w 0x2d66358894c96af 0xe325adc1710685 0x15fc2cf4b5d8bb6 0x2d8613d82b296bf)))))))) (q (q (q (q (q (q (q (w 0x44250ec6bd1439 0x11443534b6380a6 0x23743fe89be96cb 0x29843e94b679222) (w 0xd641aa845e96d3 0x2db614587ec96d7 0x252c49f8733129d 0x2dbe0c18348929f)) (q (w 0x2dc640688ed137d 0x117a321c6430e1d 0xc5c16e4b738882 0x2dd618b870e85bb) (w 0x1afc2c181e70b75 0xe4c24e4b778baa 0x1e542ba897e96f3 0x193436f872096f7))) (q (q (w 0x9ec0748b5696fb 0x2dfe2b9858a96af 0xb5a5c0c23b0f25 0x1b344d341418282) (w 0x2e1622186869707 0xd0a458c2811161 0x19d20a0c3050282 0x15ec4c84b878c9e)) (q (w 0x2e2631e870c9323 0x2aba5c5c3b70cdd 0x1a3c2cb4b8d89ee 0x115414586a6971f) (w 0xc5418987529723 0x17a62f48686862b 0x1bba5c9c1d50f69 0x1a0422f4b9589c2)))) (q (q (q (w 0x18f42d54b978b16 0x2e6e18687109733 0x11da32cc6590e45 0x26aa5cec68d0d42) (w 0x2e742ce4b9f8a66 0x2afa5d0c6af0702 0x1d32137c26f0862 0x1d4a13ec27d04fe)) (q (w 0xd7255fc7950a46 0x2afa5d1c28f0522 0x1214243844712fe 0x11142238972974b) (w 0x2ea633f870e974f 0x21ee43d84031301 0x11d45d5c039071d 0x40a5d7c471175b))) (q (q (w 0x1e343ca4bb182b2 0x9d45244bb3872e 0x92c0d3820e9493 0x2ede0ba8342976b) (w 0x1b344474bb98616 0x12bc23b4bbb90ea 0x2efe2ee8a00977b 0x237a5e0c2a516a1)) (q (w 0x16fa5e1c0e30a26 0x2e643904bc58af6 0x2f1e201859a9733 0x150a5e4c17b0215) (w 0x2c0704bcb82ba 0xe542d540df81be 0x2f3601d838c81c3 0x19e433782490bf5))))) (q (q (q (q (w 0x2a0c3428482979f 0xe0c5214bd181da 0x2f5627f847497a7 0x16aa5ebc5810d4d) (w 0x2f6e2408bd98d02 0x26fa5eec04f0765 0x112c2384bdf8da2 0x2f8e21f848097c3)) (q (w 0x165a5efc6cf17bd 0x2ec0814bcd979a 0x1264249816717cb 0x1ccc52085c297cf) (w 0x162a520c6b70ca2 0x19ec3754be986ca 0x2fb61ca83b297d7 0x26fa5f7c17b132d))) (q (q (w 0x162a5f8c30f0622 0x19ec2c54beb97d6 0x2e662898b9897e7 0x147628e8515137d) (w 0x2ee41848189137d 0x1bba5fac3410692 0x2fe626e8bf78d96 0x25fa5fdcbf717e9)) (q (w 0x3b40874bfd8192 0x3006342848497ff 0xe5424286850569 0x59c0814c0381da) (w 0x137427687a6980b 0x30263d58528980f 0x26fa605c395090d 0x2bb40874c0d89da)))) (q (q (q (w 0x26fc307825e95db 0x1bbc37986c90d96 0x1bb2607c7630f02 0x97c608c6c90c0e) (w 0x303c26e84ed0f32 0xc2c3ac87630f02 0x2b1422f47818612 0x303e03183c4958b)) (q (w 0x19da609c5e104e1 0x2442a64c158bc2 0x5a43914c17812a 0x306632886b70e42) (w 0x306e26e84ed17e9 0x1bcc364860f17f5 0x2fee6088c1b0dde 0x1c8250fc6af143d))) (q (q (w 0x1bb260dc5330e66 0x173c5564bf397e6 0x2b2c60c8a3a955b 0x192c2c085ba9477) (w 0x192c2c08af2983b 0x26462e78990983f 0x15ec610c6a90b2d 0xf22612c5cf1847)) (q (w 0x1adc4fa4c2780ca 0x175c55049f58e5a 0x8ec11b85ac9853 0x14cc35c84929857) (w 0x25c63558970985b 0x1d4a617c77b0ea5 0x153c2a5809b02a6 0xcac3914c318472)))))) (q (q (q (q (q (w 0x1e241bb465b8cb6 0x13945fb4c338e92 0x196e35b865a97ef 0x152a5bdc57316f5) (w 0x162a61ac4df0a2e 0x1bb261bc4630d02 0x1baa61cc6c90c06 0xa5c59e4c3b950e)) (q (w 0x30f600b800f07d6 0x2f622a80bd09ad 0x40a61ec0191879 0x1ae424e8493094e) (w 0xd841af87c50a66 0x30fe1f580170032 0x2d9637086b916c9 0x310636e86e716a9))) (q (q (w 0x1af42ec839d0b81 0x1aac2818bae8b83 0x16fa621c44b093e 0x15ec0e781bf06be) (w 0x311e3638a94988b 0xe42624c28f06bd 0x1b843924c4b8062 0x127c4de4c4d8a5e)) (q (w 0x313e0af8104937b 0x314620e841b0e41 0xcac629c6550e45 0x11c406a835c98ab) (w 0x1e0c3cc4c5788ea 0xf1420283908f07 0x28060e68a00880b 0x1c3a62cc4eb0a95)))) (q (q (q (w 0x313a62dc30f0c8a 0xe141e240c18182 0x13c42a7405d80ba 0x7642d7438582f6) (w 0xcbc3914c4f8ae2 0xdbc4b94c5d8dc6 0x15c453f4c5f86d2 0x10942a64a7f8b92)) (q (w 0x10940c4854e98c3 0x114c07f849c98c7 0x319e1c7847898cb 0x16ea585c5c91615) (w 0x29ca634c58303c2 0x1341cf4a73819e 0x2f162e98bc4873f 0xe04522c5df1489))) (q (q (w 0xa3c14887e098d7 0x146c28b8bb298db 0x12741df84969767 0x79435f8bc4877f) (w 0x1a54344859898df 0x2f665ec848498e3 0x31ce27d85010031 0x2f2263ac2690ce5)) (q (w 0xe0423b4bc981da 0x17241b5858e98ef 0x13242a14c798ae2 0x93412a85fe98f7) (w 0xe8263ec6930d2a 0x1341d143a1809a 0x31063728c408747 0x2bba07bc0d301ed))))) (q (q (q (q (w 0x211457d4aef913a 0x28662c08a1895f7 0x271a473c6df11cd 0x18645a6473d8e7a) (w 0x187630e8630938f 0x307a318c61f1849 0x1b046324c1f8baa 0xe6e022839a984b)) (q (w 0x2c92288c6210a21 0x1aa45df4b258af6 0x1d462bd8750977f 0x315260dc6b91835) (w 0x1aac4de4c558e6a 0x1762ef805c937b 0x31aa53ac5c914e9 0xa5440e4c658d5e))) (q (q (w 0x15e61408578903b 0x2b325cac6cb1729 0x174c6224acd8d6e 0x2dc64908b70988b) (w 0x30ca5d3c359174d 0x1acc62b4c3386aa 0x2ece2098bb298af 0x2b42263c6d5098d)) (q (w 0x104c55f4ad18826 0x1476209851c957f 0x317a583c413160d 0x2cec6184c5f86aa) (w 0x18cc1ef863a9863 0x18ee2748aae8c67 0x106620c841d0b79 0x1b8c36f86e115dd)))) (q (q (q (w 0x26f622589bc98d7 0x26825d9c3571765 0x13fc38249a1819e 0x32061528c7f8d56) (w 0x320e3578b9d0b2d 0xb8a5c7c6a1171d 0x17fa642c6e50bee 0x82610486170c96)) (q (w 0x321e314861716a9 0x3102594c1d71651 0x6ec1034c4190f6 0x2d52103c2930b06) (w 0x1bca644c6210c26 0x1dcc07a4c8b89da 0x185458840f58ed2 0x323630985988ee7))) (q (q (w 0x167c2cc840316b9 0x323e08f82d296bb 0x1ef2648c69b0e49 0x90c38647bd80f6) (w 0xa245b64c938e22 0x30de1b58c3696db 0x193433a4c958b9a 0x10043384c978c26)) (q (w 0xc5c15844018cee 0x186c31780189933 0x32763638a0c9937 0xac2103c1e1040d) (w 0x6ec31a4c9f8d06 0x28d44914635837e 0x326613d8c989943 0x1062651c5d70831))))))) (q (q (q (q (q (q (w 0x328220cc5d703ca 0x2ada650c6010e6a 0x328665085dd04e6 0x1c9c3998bfb121d) (w 0x1fac206841b083a 0xbfc1a04ca5919a 0x26ec4918ca5194f 0x243c5dc8c0c994b)) (q (w 0x304449186cb0e66 0x19dc51a86f30dda 0x329412c825b04ba 0x1fac2068417083a) (w 0x218a606c5dd119a 0x1c1c19d4ca585da 0x32ae17988629953 0xb541a08217146d))) (q (q (w 0xce439389230da6 0x1074153827b0602 0x22dc04580890836 0xaf44404089913a) (w 0x180437e88630112 0x2266558ca3122e 0x22e36b872d18a1 0xf8c5828ca50111)) (q (w 0x1d92044c91b07c2 0x31463d3825b04ba 0x2bbc52e8c0d1101 0x28d437689230d9a) (w 0xf8c20d83d9083a 0x328445b860107c2 0xf8c1ec8639123e 0x211448d8089108a)))) (q (q (q (w 0x303618083408113 0x2ada650c3070681 0x246c04481f103da 0x328e3008a34956f) (w 0x1cd4491873b123e 0x32b612e89be9957 0xac45dc8bf50612 0x243c52e84ed1102)) (q (w 0x1b34365873315de 0x304437989230cfe 0xf6420e8a350dda 0x10341f083e30836) (w 0x211430088cd0fd6 0x1bf448f4caf916e 0x2adc65581d7195e 0x1e02044c91b0112))) (q (q (w 0x25b444e4ab784ba 0x321c431860105d6 0x246c04483e10c3a 0x187636089aa8113) (w 0x1642655c0e30939 0x128c4d54caf86d6 0x243c623891e9963 0x1cd439f873b1246)) (q (w 0x107445b82730cea 0x32ce044891b082e 0x32d64f782691089 0x19d465a85dd1225) (w 0x105c20e87070e86 0x1ba419e80891236 0x227265ac5451966 0x106c20e8a5d152e))))) (q (q (q (q (w 0x32de1b58ab4913b 0x1b2c4df8c2b17e9 0x1bcc3778c630c12 0x15c446687eb081a) (w 0x14aa65ccbb91872 0x26c2d5854d072a 0x1edc3ac86490312 0x1e643d38c2b0f56)) (q (w 0x32e426e84ed17ea 0x1fac2068c391772 0x22744408571119a 0x1784489891711e6) (w 0x248c2e285dd0bae 0x6243ac489d9236 0x32cc65a889c9227 0x1c9c12c8ca6913b))) (q (q (w 0x106c20e87330cea 0x30ae044891b082e 0x12fc5978097137d 0xd0c2f2823b07f2) (w 0x1c443878a35155e 0x248c363830d1376 0x23343f5840d1856 0x248c39987269857)) (q (w 0x106c20e82ff061a 0xaf46158880994f 0x218c659889d121e 0x30ae1768aee913b) (w 0x19d43968923060e 0x10741a4834304b2 0xf841f1841707b2 0x218c0c080891236)))) (q (q (q (w 0x243c659889d123e 0x22e35d808a90c7 0xd0265ac30d12ed 0x19d412c8881194e) (w 0x22420e891b0e72 0x32945774ca7882e 0x329c04589231942 0x9641f083e307b2)) (q (w 0x107448d87390cea 0x247c43184170112 0x29f2045ccb3113a 0x1ce448788b704b2) (w 0x1074339866f0e76 0x22c044891b082e 0xd4413482fa87b3 0x10741a8874314ba))) (q (q (w 0x107463a43518836 0x246c0458089082e 0x1fac2068bfa87c3 0x21144878259119a) (w 0x218e13988b687c7 0xd4444083e107c6 0x246c045866f0ce6 0x247c20e84170112)) (q (w 0x5ac2b2435187b2 0x106c557834909b2 0x248c45b8259082e 0x172c1d943e1923e) (w 0x26420c8917072a 0xc3c44089bf0122 0x2cbc1a089bb1822 0x2abc1a484f309c2)))))) (q (q (q (q (q (w 0x1b1c46687eb081a 0x19cc12c8269108a 0x107420b80891236 0x12c448588f3120e) (w 0x248c1f084ad094e 0xd4439f8733116e 0x246c045866f0ce6 0x247c20e84170112)) (q (w 0x267445b435187b2 0x19bc33982590e7e 0x105c044891b0116 0xf661a88823083a) (w 0x243c4318259168d 0x246c045867307b2 0x208c20e84170112 0x7345df408986a2))) (q (q (w 0xd4607184868117 0x12021ecc4f90de5 0xd941e243e1872a 0x10360768bd887c7) (w 0x153220bc3070685 0x233a1f8c54b07e2 0x1b9410444198942 0x27e45d542098b02)) (q (w 0x11d220dc47108ea 0x11ca01cc4710072 0x71c0fd8031005e 0x1b8c1498a9e805f) (w 0x236044808c8063 0x28f20e3c08912f5 0x224571441d8112 0x208e0448a068fd7)))) (q (q (q (w 0x2ae2422c089142d 0x2244f248638112 0x6604480189103 0x3a00bc089002d) (w 0x224524400f8112 0x22de0448a3a913b 0x30fa466c0891879 0x22463948f38112)) (q (w 0x242e0448c9a920f 0x1062044c08904c5 0x15ec4c742638896 0x258c29544198392) (w 0x245e6028492921f 0x11a635084690b3d 0x284248dc5071601 0x19442dd491f85fe))) (q (q (w 0x15ec0e4859c9247 0x263e063810a92f7 0x14f44f2c6550119 0x281e43187250e46) (w 0x285e024804d0931 0x28ee312842d0cdd 0x2d3a51ec72d16a1 0x1a9a524c8c30c2a)) (q (w 0x643d74a5d851a 0x29763718a5c8f5f 0x19ba550c5d51541 0x37255cc6510baa) (w 0x13451c4ae38176 0x28e61e086790cde 0x2d3e397873312ad 0x166a5d5c6511835))))) (q (q (q (q (w 0x1a9a5fdc3870c5e 0x18ac4fb4c058afe 0x30fe3578507187b 0x5c00c800f0f85) (w 0x5c00c835c8f87 0xe1c63ac3eb18e7 0x643ff4c9b8716 0x1f12650c017001e)) (q (w 0x329600780170032 0x30f635485051879 0x1bea653c4a50ad5 0xd7c4d546fb893e) (w 0x127c483800f002e 0xa4462449078a02 0x312664d859c8523 0x2f12659c6010b15))) (q (q (w 0x32825e2c1e50522 0x2f143534cb98a0e 0x2f162e9857b14aa 0x32ee23a83b908f1) (w 0x167a65ec6df11b5 0x16042e146198c32 0x1e4460d45c38cae 0x175c32885bc8f23)) (q (w 0x241e27d89069837 0x1e4632885d70f21 0x32fe36b872f0e41 0x2325c0c5e51701) (w 0x144c3934cc180c2 0x331617f863d1987 0x16fa663c8db1935 0x1b8464d41e783ce)))) (q (q (q (w 0xe7c1db8ab89993 0x2ae6556861f0c62 0x19bc665c0a70ce1 0x23ce00788f2999b) (w 0x1f02667c0fb0671 0x1f0600780170032 0x280a668c0170fdd 0xd0a501c6a90392)) (q (w 0x78c0464cd385fe 0x29e053843a99ab 0x1c8266bc2df0419 0x25aa66cc6e10a72) (w 0x74c094496b8bae 0x14e439541d38716 0x1b7c24d4cdb8dc2 0x337621b8aca8937))) (q (q (w 0x4a2521c38b1485 0x1abc5214cdf8c36 0x338620f83ae9487 0x2ae2671c3650ce6) (w 0x646684ab98e5a 0x33962838cd1801e 0x339e1d88a2d00a9 0x33a606a80db1679)) (q (w 0x1c320f3c58303cd 0x1d42675cc930f26 0x18c430f838d0076 0x25da677c40319db) (w 0x10445864cf1860e 0x33ce1888bb6961b 0x33d60b7817d0ea5 0x16620bfc17f18c1))))))))) (q (q (q (q (q (q (q (q (w 0x2c0a630c61f0bb6 0x11c6604cf78c4a 0x330612e8348808f 0x33e60208045090d) (w 0xd6446a851b0901 0x1b4c5934cfb86ae 0x33f610c858c964f 0x201a67fc63b10e1)) (q (w 0xe541d8480786c2 0x340e176889e9a03 0x1fa2682c2ed12a5 0x772683c1bd0396) (w 0x1212684c74d0ef2 0x1922056c447015a 0x107c2a74d0b8f6e 0x31de3578c769a1b))) (q (q (w 0x1a9a687c09b0a99 0xf02688c6dd0d56 0x120a689c3810bb6 0x7f40d74d15829e) (w 0x246e27f891a83fb 0x20d268bc4370791 0x10f424042ef85de 0x345e2f08d169a33)) (q (w 0x1941c085df078d 0x31662898c589a37 0x1d9268ecc4710e1 0x301e60886ef180e) (w 0x347e186830710e9 0x3486426836b1081 0x348e31e81d70b79 0x26d2687c0971a1d)))) (q (q (q (w 0x10c15b49b5850e 0x5d44894d258082 0x32e627f8cb89227 0xac21a3c25d068d) (w 0x349e11b823b1752 0x2612694c615107d 0x3ec24a4985852a 0x10fc22180f29a57)) (q (w 0xd160b583449a5b 0x19c2697c4ff1935 0x108c3ac40a7814e 0x108e32387930f7e) (w 0x34c62c182931a21 0xe7a5e1cbc30e21 0x1dc40794d3394ae 0x34de16488549a6b))) (q (q (w 0x1c4a69cc1c918e1 0x230a69dc4150826 0x26c2a74d3d977e 0x35060da89d09a7f) (w 0x2802535c5c714d5 0x2eb45f04a018af6 0x28062eb8a00975b 0x21526a1c30d0685)) (q (w 0xb2465ac2c3196a 0x1e863ab87a09a8b 0x2f526a3c5cd1461 0x21625eac6ab089a) (w 0x18626a2c2c91a8a 0x2aa41c646198afa 0x352616488689553 0x352e0dd81e103f5))))) (q (q (q (q (w 0x25126a2cd451a91 0x35c4e54d4d971a 0xbb44c488ac9a9f 0xb0c44888c7128e) (w 0x2fd26a8cd4510e6 0x354e5dc8c11195a 0x214c3078bf504b6 0x1b2436588ad05d6)) (q (w 0x203437786f30d9a 0x22444a3892111da 0x35444ad88730586 0x256c2788d45118e) (w 0x35166a289471aa2 0x31465dc8c5117e9 0x16626a8c63b1061 0xdc42324d558afa))) (q (q (w 0x2d4467786309aaf 0x356602781fa99df 0x10c43394d5b83ae 0x32b66088cac8863) (w 0x109c02b87610f3d 0x44404a8b3f0756 0x19ca3b0c4650a9e 0x8fc2d64d5d8c7a)) (q (w 0x35144bb88289abf 0xc1c17688169ac3 0x35866a288131ac2 0x276c08880230ec1) (w 0x61c0678d6389d6 0x19ca6b2cd6110d2 0x7ea6b3c61f0bba 0xaf468f4b219642)))) (q (q (q (w 0x35ae17689771ad3 0x2c7c4514d6d9aca 0x35b46b28d6105da 0x359668686749ac3) (w 0x35426b6c6030dd5 0xbac40b4d51931a 0xaf44474d6f9022 0x3544186863b1ae3)) (q (w 0x18ee6a28d6119fe 0x33fe22980ff092d 0x3d26a8c6230cf1 0xcf431d40418082) (w 0x70c50d40f58e0e 0x3264594870e8c77 0x2ca60c187649437 0xc1c45182ed1a99))) (q (q (w 0x358612d8cac9a9b 0x35144148d4d1315 0x3d4383833d10d2 0xf8e1f1858a81eb) (w 0x353630f81c7177d 0xf826b9c17d15a1 0xd6c2d54d75887e 0x17844e94d7786ae)) (q (w 0x35e634a85fe93a7 0x117a1a3c17d068d 0x2b446bdc4f506e2 0x316c388863f068e) (w 0x23dc420843f0e1e 0x35f646487e711f6 0x22626bfc1bd0fe5 0xbb44504d8185da)))))) (q (q (q (q (q (w 0x36163008a369b07 0x177430f81c70b2d 0x35326c3c6a90e72 0x14143824d4d8e72) (w 0x35360e68d4c9b13 0x1a40da80510055 0x362e4fc83908057 0x36361aa835b0b15)) (q (w 0xb546c7c19b03bd 0x5c00787ae9b23 0x2ca60b88b288f5f 0x161a6c9c60114e9) (w 0x71c5014d958be6 0x35bc4094a038c5a 0x8ec65689689b2f 0x1c3c1a083430a4a))) (q (q (w 0x138427986c71546 0x8ec4754969955e 0x3d42a289690682 0x42a475c6c70e1e) (w 0xaca4b4c179019e 0x4040464cad84fa 0xbb41774d998092 0x2db61428b6c85df)) (q (w 0x321a644c61f1911 0x1afc0f34c878c4e 0x170e35b85c283cf 0x336224dc6b70935) (w 0x1ae466d4cd98d72 0x30f63978c3c99b7 0x32e230cc6a90c31 0x1ac431d4cb98a06)))) (q (q (q (w 0x33fe3608cfe8c77 0x29724bdc5d312f5 0x173c20c4a5d8d76 0x11a634784688833) (w 0x26d2233c6af08cd 0x1aa463049b58d5a 0x345e0318d1698c3 0x2c325e9c4af17a5)) (q (w 0x1aa45004b0d808a 0x1e4635c87909403 0x33a2676c6a919d9 0x1aec5034d9b8d66) (w 0x2f1635f8bc4940f 0x106a5bdc35b16f5 0x1054211441b8d56 0xae1b7802a8847))) (q (q (w 0x32ba5e2c6af1789 0x3340154caf8b9a 0x367617688548057 0x5340a48a290565) (w 0x1b4c6c88c989b3f 0x19fc1594d9184f6 0x21aa6d0c143165e 0xf0a6d1c6a90d5a)) (q (w 0x6459e4da5808e 0xbb468f4da7801e 0x2ea65d48a829b53 0x49a6d5c75f00ad) (w 0x2d40204dad89c6 0x79415c41498292 0x18242c54daf8d7e 0x19425889d29b63))))) (q (q (q (q (w 0x191c3bf87be93a7 0x1c3c12085ed1b22 0x364613d8c991456 0x20c2696cd2d0d0d) (w 0x10c2d74db3971a 0x72c6bf4045808a 0x172c2e388fa8397 0x36c06a87ee9aff)) (q (w 0x1dce31287729b6b 0x1b9c6dbcc9b08e1 0x1a9a6dcc69d0dca 0xd722c9c4710b26) (w 0x35c2394dbb8076 0x1ce45a84dbd8716 0x279c6a78ba09b7f 0x32326a7c3810bbe))) (q (q (w 0x348c15b4c8d8afa 0x1202691c0ed1752 0x315a6e0c4bf088a 0x30045414c578072) (w 0x1b4c5e18a229803 0x30060768c009787 0x1d9e29387670f55 0x370e2f285770b55)) (q (w 0x1a9a6e2c6e71935 0x18842cb4dc78dce 0x1d8c3cd84289b93 0x236e37288da9b97) (w 0x373630786070f31 0x12fc5c04dcf89ba 0x2e0651a8aaf07f2 0x135a6e8c6210b35)))) (q (q (q (w 0xd7a6e9c49d1362 0x2a0a688cd11052a 0x1b6c6db4dd584f6 0xeca6dbc69d0db2) (w 0x34c46884dd780a6 0x1a842c18c569a23 0x11c41bd8c749a63 0x146c5e84c758072)) (q (w 0x288651082b297a3 0x33a26ecc4f307ad 0x2e8434a869b0afe 0x1abc2ef81cd0b3a) (w 0x96c4cd4ce98702 0x7642484ddb8126 0x377615882b303b6 0x20926efc2c31b65))) (q (q (w 0x223a6efcddf0586 0xc346ef8883171a 0x351407a88249bbf 0x204a6f0c707067a) (w 0x378e183881705da 0x21526f2c2c31bbe 0x377c1868de51b52 0x4400487ee9bbf)) (q (w 0x29d410f8c789bcb 0x37a615e88129bcf 0x4d453b4deb8586 0x2cfa4f0c36b13c2) (w 0xebc6738dcb01a2 0x96c67a839b0ebe 0x5f41b585cd1bce 0x13f46094b3f82de))))))) (q (q (q (q (q (q (w 0x304e50484b10866 0x1f1c40d882111d5 0x85c67e48eb9062 0x28ac2b885c70682) (w 0x2044369827b1b22 0x23ac17682f7102e 0x2dca10bc8151026 0x34dc10b48eb89c2)) (q (w 0x162a5b9cddf1bd6 0x2f7c1b88ce78c1a 0xb244384cfd8cf6 0x259a6f6cb8d1a6f) (w 0xd0c0be816f1a4e 0x349e69d8d250682 0x377c6f58ded042d 0x37c617688a89bdf))) (q (q (w 0x2cfa6f9c2c910dd 0x85a4f0c34313c2 0x2cfe6ef8deb1be6 0x5ac50484fd04e1) (w 0x28261a0834304b2 0xd046928d3b13c1 0x125457e8d8093c3 0x1c446be8513094e)) (q (w 0x217c46483a119fa 0x34ec69285a3042a 0x5ac0b78c130b8e 0xd0c1a3825904b6) (w 0x364257ec7390682 0x360442f4c138da6 0x1ce45044cfd9826 0x33f42f084330962)))) (q (q (q (w 0x37842a289e115fa 0x2dcc6ef8deb042e 0x377c6938b3f1bde 0x169c696421796e6) (w 0x1dc45118c990e1e 0xd0c12d816f19ea 0x304c13d86d30682 0x24443fe82ed114a)) (q (w 0x37ac4448b8d129a 0x85c43582171bbe 0x253417b886a8b4f 0x85c2d3884d171a) (w 0x169e4f78928842f 0x1dc641282c910c9 0xdf46e849e1842e 0x37846a688129413))) (q (q (w 0x2bf66d989e1105e 0x2cfe36d84fd1b7d 0x2aa25b9cded15f9 0x2d442828d870bba) (w 0x1ce430f81c70dba 0x19e40f985989553 0x1ce421985db038e 0x21ba0e3c6a90c3e)) (q (w 0x71c6f94c1385da 0x2dcc57e89e11bc2 0x177450182f8838f 0xcf455487391a9a) (w 0x71c5b989e11bc2 0x16620e3cafd1be6 0x21844b34a03979a 0x444188830f0126))))) (q (q (q (q (w 0x33c1a183491686 0xc3442a4aa982f2 0x21ac51b886c96e7 0x88410e84d91b7e) (w 0x2f3606781370272 0x5243ba8dad14e1 0x2f3405a88610eca 0x21bc5b9828d1b5e)) (q (w 0xc34188830f0126 0x2d0c08880e305fe 0x25a455483430692 0xb3c07a8179019e) (w 0xd0a07ac2ed0dba 0x3d40a4c1791ad2 0xa041018a2a9553 0xa0658f88568407))) (q (q (w 0x35c207acaa901ea 0x2e341a18aa9861a 0x24725e6c0f502f2 0x21c2596cb2d0d8e) (w 0x3d65e68b8d01ea 0x259c12f87df0f05 0x1e0e3998a1084bf 0x1f7e27983711569)) (q (w 0x1bca5e6c51315e1 0x1f7c4df4cf58c12 0x26823efcb951872 0x23924d0c9a70cfa) (w 0x236447688d50f06 0x67e0cf82b48f07 0x13cc67ec60f0de5 0x23543fa89be9a4f)))) (q (q (q (w 0x67c36586869a5b 0x1eb44bf827d0a52 0x67e3b487530eca 0x2cea099c4d50265) (w 0x35a64868d4d830e 0x26fa564c89d1591 0x2dbe6088d6116de 0x1c94391853713c9)) (q (w 0x2f8c48449e58e66 0x24246964d7d8822 0x2d160a28b449a5b 0x35f268ac1531a29) (w 0x19443954d7d8826 0x361e5a283229b03 0x364636b86e31155 0x360e49d8d8310cd))) (q (q (w 0x36b66c88b4f1422 0x12626d9c2ed1289 0xdf425d83a114c6 0x1d442cc859b0d42) (w 0x1ac40e685dd1912 0x25321bec3dd0212 0x1ae41be8ddf85da 0x15fc0f58b2086fb)) (q (w 0x2d9412c86550ca2 0xbfc5aa834919b6 0xbb42ee8c8d1342 0x377c14386b1039a) (w 0x36cc0c3845906fa 0xeb461b437d9342 0x1814295854d084e 0x26fc4b387ad0f36)))))) (q (q (q (q (q (w 0x136c04987690ec6 0x61c07a83490222 0xeb42738d56875b 0x26846d9837d075b) (w 0x2c0a1bec30b0612 0x17745e082591562 0x21ac1a485390c9a 0x61c39287231696)) (q (w 0x21c4434872d075a 0x268417f80f506fa 0xdf618583090d72 0xdf21d6cd9d111d) (w 0xdf64d083ad1672 0x2bbc31289fd0a95 0x1c8c28985390c9a 0x61c39686ad0e4a))) (q (q (w 0xdf445188ab10ae 0x26846d68d910d72 0x61c5a1437d85fe 0x33c1be43ad8ff2) (w 0x360c6d683ad1ad2 0x21ba1bec2ff1342 0xdf41d6c9571be2 0x8e46c3437d9342)) (q (w 0x61c503808f0692 0x21843e788690e5a 0x364415382bd10e2 0x3d41468add1342) (w 0x26da273c0cf05fe 0x27f639687250a26 0x139c6c888a31156 0x1aec4d082ff1b06)))) (q (q (q (w 0x26846d6837d075a 0x26846b8437d85fe 0x21c41be8301075b 0x316439244e79342) (w 0x2234443872d030e 0x3d42158a130d72 0x2ac600b8da6940f 0xbfc18082bd140d)) (q (w 0x2b762208460940f 0x21a435c89fd10dd 0xbfc07a842b1426 0x27f6273837d140e) (w 0x281e312850513ed 0x2c863968c4d194a 0x193459089b71265 0x1cb439287230a26))) (q (q (w 0x3d435d86ad0856 0x27f443388851272 0xdf418082ff09ce 0x139e076896886fb) (w 0xeb24b4c9a1111e 0x26844388969054e 0xfac55843ad86fa 0x19345038b1092d3)) (q (w 0x31342898af1111a 0x10ac17f87250e46 0x2a724fec0f50d5a 0x13645384ab18a0a) (w 0x2234588861513ee 0x18c005840495e3 0x55c25b8131011a 0x198c32a85690ac6))))) (q (q (q (q (w 0x135c38287270cce 0x2bc427e8b3f0a5e 0x223406782ed1562 0x1ab422c81090faa) (w 0x11f435b83a30d2e 0x3d421582ff09ce 0x2c3c443440593fa 0x2c3c45149fd887e)) (q (w 0x27f4180843f05da 0x2c3c5a04405880a 0x101615e8405087e 0xdf24fec0931335) (w 0x281c58144e789ce 0x23ba503c72f0c9a 0x189415c81f103da 0x19345038b030d22))) (q (q (w 0x120c071886f13ca 0x313439287230a26 0x10ac21f82ff0e5e 0x215435d87d101ea) (w 0xdf41d6840509ce 0x7b4587886883db 0xdf421f83ad080a 0x7c6180888e83db)) (q (w 0x16321bec5870d4d 0xc0444343ad836a 0x104c5f144059146 0x18ac61144e78822) (w 0xbb443948ef93f2 0xc0445689a112b6 0x27960f680f51122 0x27924fcc4330ac5)))) (q (q (q (w 0x7b407a8873057a 0x7b60678a7081eb 0x19ba4f2c7331119 0x24d2503c6210bb6) (w 0x3d41a14ab19b26 0x2bc63d6852881eb 0x15dc3778dd90dd9 0x2c3e5ca867b0ae2)) (q (w 0x1ccc2198533194d 0x2b9e3998ae69643 0x2a242d685ed0341 0x30dc4ff84648bdb) (w 0xce24ffc5cd06d6 0x18544a54b3982b6 0x250a4e3c9c7160a 0x374a582cca10c2a))) (q (q (w 0x3d25f1c4510a72 0x18946c440f582f2 0x114417084d69847 0x11f419988f309fa) (w 0x1ae42998b7d1426 0x11444b448f39846 0x5941d0849d0d4a 0x23cc59c83391642)) (q (w 0x9545be8bab1846 0x284c29986b9197e 0x284e2f08a5291e7 0xefe24e83bf0741) (w 0x268a51fc437147d 0x211462949a3819e 0x2d644384b21811a 0x1ab44364b599b46)))))))) (q (q (q (q (q (q (q (w 0x13442a14bab92a6 0x114429c849698a7 0x277c1dc849c98b3 0x10c6218808c8773) (w 0x2ada5cfc49f173d 0x2d1c4728919100a 0x28f636b8a3c9943 0x166c1c5812f1935)) (q (w 0x1996127866505c6 0x652653c3ff04e1 0x79460d4cbf814a 0x355e64d8dc89837) (w 0x2b526accd59021d 0x35a62f081c90702 0x1ea257ac49f15e9 0x186c6aa4d878a72))) (q (q (w 0x362617f898a9aab 0x26326c9c6e31422 0x61c1a4825d0f02 0xe542e58bd89b47) (w 0xe7c0eb8a411256 0x1efc1d282b50c92 0x1d943ac89fd04fa 0x96c17f830b003e)) (q (w 0xd0c085810f04ba 0x1fc448287070692 0x2494076892d11a2 0x364c608817901ea) (w 0x249c441892f108e 0x25f444f4d9381ea 0x368c07a88831b26 0x23443f889051106)))) (q (q (q (w 0x364e07a892f108e 0x364a48fc6e3123d 0x188433c4d93857a 0x301e59b8c069b5b) (w 0x364e07a8d9310c9 0x36ce49387331259 0x23443f889051b46 0x21926e4c0f5108e)) (q (w 0x37246ecc883057a 0x364e07a892f1b26 0xe8421c8cd50f21 0x2bd4573856302b2) (w 0x285c5cf8b7d120e 0x14cc22589df0d72 0x16c432e4791893e 0x1c8435383310bf2))) (q (q (w 0x1ae437182871422 0x56465f465d8a66 0x112c4ef8af50ac6 0x232573c49f0a66) (w 0x1c844ba816504aa 0x2b9c48386df1422 0x285c5cf86b30cba 0x14cc22589df0d72)) (q (w 0x247c1a1465d893e 0x11ec44649079152 0x241e3c88179120e 0x104400f80c9033d) (w 0x42c087848306ae 0x13e469680ed090a 0x19fc33e86cb16d2 0x326a0cfc6ed0de6))))) (q (q (q (q (w 0x3234638859b189a 0x2fdc5b381cd0bba 0x67c300860b0c1e 0x304435985450e0e) (w 0x33041a183090616 0x7342ee8992833f 0x8645d388890342 0x1bb427c860b043e)) (q (w 0x1a1433e86810dde 0x43c241801f009e 0xc8c0a78153168a 0x96412e825b0686) (w 0x1f4c43f88850692 0x30443838cd3033e 0xc2412d8340833f 0x1b2c29484828343))) (q (q (w 0x12fc241491f8cfa 0x1bbc3768dcd088a 0x1da43ac87ad123e 0x67a4c9c0ed123f) (w 0x326c2cd419f82f2 0x12f40e685dd191a 0x18043058dcd1112 0x96c59b86ed0eb2)) (q (w 0x1f4c43f834904ba 0x1b34359847b10f2 0x259a0cfc19f02f2 0xd0c04983090616) (w 0x2a0a508c10f0692 0x2842573c27b0602 0x20dc42480ed02f2 0x67e0cf87cb1086)))) (q (q (q (w 0x239448c89931271 0xd0c12e830b100a 0x5e444681a10692 0x213c4c9c5450e0e) (w 0x67e6c98907033e 0x241e1ab83590909 0x247c2088413090d 0xcf408482cc923f)) (q (w 0x1e4432e419f833e 0x1214223897e8cbb 0x29044a9839503b2 0xe9415a839f03ae) (w 0x1d4c3b289fd04fa 0x96c00f82ff0616 0x42c1a1895704ba 0x23a448e8349021e))) (q (q (w 0x5e449d80ed1012 0x364c19e81090cba 0x21c40cf888f10a2 0x226c6d1419f833e) (w 0x374232ec8a3112a 0x4cc1714791998e 0x1e42520c015035a 0x17145208587039a)) (q (w 0x25a4328844b0d4e 0x1c8c32687250a72 0x1b8c35982870d72 0x238448a8da295eb) (w 0x2bd42d64b699282 0xbfc391863d055e 0x112c14386a70ade 0x2e7e35986b90dc6)))))) (q (q (q (q (q (w 0x1d3436580b30d0d 0x76420887651ac2 0x26646bb85ab0552 0x43c085801f15ea) (w 0x25a41f68b69173e 0x194432685390ade 0x1c8c39286a70c7a 0xc2c32e86e3050e)) (q (w 0xd0c12e82ff0602 0x112c35c83491686 0xaa60bc81a10d66 0x20e468786e30ed9) (w 0x2d1c17f83010f02 0x210c41e87cb131a 0x1ae4154876d9096 0x136469842a99b26))) (q (q (w 0x182c2e386f31282 0xa1c3538ce9127e 0x1ae450b86b30dc6 0x67c15449998896) (w 0x246455b89428553 0x5e45a1834911ca 0x2adc4c68942956f 0xaa60cf82a9109e)) (q (w 0x35dc3cd85cb084d 0xfc42a687810ec6 0x2da412e88691676 0xc2c0d08b430692) (w 0x2bd60c38868956f 0x18f43288513156e 0x2ade17f87230e4a 0x19725cfc98d10d1)))) (q (q (q (w 0xc0455b86e30fae 0x2ade35c876d173e 0x1db45cf8ca110d1 0x67c35c82a9156e) (w 0x1db60c18cc08553 0x1fe449980ed123d 0x258c46a4ab791b2 0x2d0c6d1835706b2)) (q (w 0x2d6a5cfc1871676 0x2e7c55b4b5b8616 0x2ade5ad81a10eda 0x212c07681871421) (w 0x2adc3e588431092 0x67c38382a9173f 0x31360a989968553 0x1f4c38382cf0646))) (q (q (w 0x2eec6034ca190fe 0x1f4c43c8ca110ea 0x96c12e818710fe 0x1f4e443898d168e) (w 0xaa60cf82a9106e 0x161c0e685dd0f21 0x112c35385f90ca2 0x29044b486b30d72)) (q (w 0x1c94353864d0a72 0x22ac6c882870e46 0x112c35c82ff0602 0x2eee4ab83430d66) (w 0x7644a985d71599 0xad41d2874d073e 0x7c13e89fd0192 0x43c085876505fe))))) (q (q (q (q (w 0xd2412d89610686 0x2024474891d0eda 0x2eec49d80ed12ae 0x223c4a2818710e2) (w 0x364c0cf82a910a2 0x6640358224833f 0x2dbc6e682b50336 0x1d645fb827d0e9a)) (q (w 0x246400f80c90eca 0x2d0c087810b11ca 0x5e45ad81a10eda 0x112c29989df01c6) (w 0x2e72112c733093e 0x34c46cd89690806 0x175c01885b3183a 0x1acc37182870d4e))) (q (q (w 0x31644dc844b142e 0x23746d142a98d72 0x2d0c4cc85c71676 0x112c35c8a1719d2) (w 0x1ef432445b3850e 0x16cc2d547bd882a 0xaa41c98b690742 0xa1c353856f1372)) (q (w 0x1acc35c86e30896 0x2d6c6088b430f7a 0xaa6383876d0342 0x93c2018cdb12d1) (w 0x6b42fe8475173a 0x26c408582e3018e 0x1a9c08482a901c6 0x1ae4371844b050e)))) (q (q (q (w 0x24446d142a98d66 0x2da42bd893f11ba 0x368a2d9c5cb0b9a 0x266647c88c911e2) (w 0x42c00f80c912b9 0x16b415781d9021e 0x78c465843093fb 0x28642de8d9b12d2)) (q (w 0x27f45b485d70062 0xa1c353856f0ff6 0x2d0c32e86e30896 0x2fbc35986b90602) (w 0x144c38b85390a7a 0x68422586b9093a 0x12246c083a08863 0x195410747178d72))) (q (q (w 0xb8c39581ad0bfa 0x1c5c21889b1091a 0xaa425089990b66 0x1b8c14386a70f7a) (w 0xd245a182590cba 0x112c35c87070212 0x6843b686b3044a 0xc0417f8c1116b6)) (q (w 0x368a154c98b02f2 0x21a45a18b3b10b6 0x8943a382a915ea 0x8966c9819f067a) (w 0x213a154c3f50b15 0x128438b44318e66 0x1b8c28989df093a 0x1e0407188391a1e))))))) (q (q (q (q (q (q (w 0x263450882ff0602 0x1d1c42581870692 0x1f2c41e88430862 0x1ae40cf833d044a) (w 0x264a112cd930896 0x67c3838ab70e66 0x10c45cf45b3844a 0x67c11285b30e0e)) (q (w 0x20dc4f287d2844b 0x1caa218c19f044a 0xbfc18085131b22 0x2d922d9c3430a96) (w 0x295464487f30516 0x1acc0e6857b0ea2 0x175c35c865118d2 0x2a641b28b7e8bfb))) (q (q (w 0x181421383a50b9a 0x366c2898c510a9a 0xa1c39584df09de 0xc043cd88ab1b22) (w 0x2d6c1a1876305fe 0x1db412d85b309b2 0x23a448e81090692 0x61c35988091016)) (q (w 0x17f44a685b3928a 0x1d1c2eb865118d2 0x1ae4428833d169e 0x1c54326837c8cbb) (w 0xcf43a386b30b66 0x2de42d5437d929a 0x1cac171863d1362 0xdf43538a41035a)))) (q (q (q (w 0x112c35c86b30212 0x254c4a685c70ae2 0xc046c888ab05fe 0x223c4a281870686) (w 0xd0c18088ab050e 0x25140c3865d10a2 0x1e444b441ad911e 0x1a9c2bf866519b6)) (q (w 0xdf664686b90896 0x9f44bf81d90569 0x3b45e480c9019a 0xa1c1be865d9276) (w 0x22ac6c885dd128a 0x255c5a787650ea6 0x97412d82ff0602 0x24745ad83490686))) (q (q (w 0x2144404880b11d2 0x254c6b881cd0d66 0x2d3c4a281871b26 0x2ab42fe8d3286fb) (w 0x7346c9895706fa 0x31a42d98d7086fb 0x255c35b85d70ca2 0x17f6071898e8b67)) (q (w 0x6b43b2865d0ea5 0x23a448e82a716b6 0xd2412d825d1012 0x35c44a2818710a2) (w 0x21445a785b312a6 0x6b61be894d1b26 0xdf61ca85cb0b5d 0xd0411a821912cd))))) (q (q (q (q (w 0x1b3437682d50282 0x16ce37084d6846b 0x1bca32ec6df17ad 0x20e445286658c16) (w 0x213238ac6ef0d9a 0xd823a3cc391822 0x332435347818386 0x1e023c8c479197a)) (q (w 0x182c52f41d583aa 0x10c40d6819e8f03 0xd5c3d6890e835b 0x26c4df87690646) (w 0xfcc33e86c902a6 0x1bbc5f7854f1676 0x2d0c54b8bf70de6 0x13c45578b470472))) (q (q (w 0xd4415c47d3830e 0xd4635d87230d3e 0xb8a3fdc5dd1aa1 0x8e45ef422b8456) (w 0x2c32421c70d0e26 0x243e241848101e2 0x2f824c9c0d51a0d 0x17744614999893e)) (q (w 0x27965e488ba93bf 0x1c3a491c6b71245 0x8f618c82d5047a 0x832105c20b049d) (w 0x2f2218cc2df049a 0x36fc41449fd819e 0x13fc6724a11905e 0xb5c0a687109483)))) (q (q (q (w 0x75c0fe414d8636 0x7f613d82b105aa 0x1bbc1fc8dc307ad 0x2bf4412431b8dda) (w 0x2ade6d489769533 0xd0257ac15d18a5 0x1b1c551870f1702 0x19da586c30715fb)) (q (w 0x1b246b64b47886e 0x2da63728dc4969f 0x30045ec8cc5090d 0x12241cf4b7981da) (w 0x14c0c2810e8913 0x2e062898c0a830b 0x17fa5cfc6cd0d0d 0x2dd25ddc723049a))) (q (q (w 0xc5c5e14b758da6 0x2f5e34b89689787 0x5c1ae836108e1 0xfae1f58019001e) (w 0x346c52a81bf06bd 0x1962603cd4f0bbe 0xdec63946598dbe 0x2ec5d84c538706)) (q (w 0x1a245484bb18226 0x340e18b5c9523 0xac40a780f298e7 0x317c6d840f3856a) (w 0x32862238445174e 0x3e622980f90931 0xe4601a84070721 0x1972203c57b14d9)))))) (q (q (q (q (q (w 0xe545bc4a6d8d6e 0x373c3764b798b96 0x242c5af4cbd8dde 0x184c310800e9217) (w 0x1b6430a8970997f 0x1ce4572852d18a6 0x12640b58a6295cb 0xe8462186930df6)) (q (w 0x254439c8ae50836 0x1aac4cc844b1006 0x26f406c882d018e 0x36fc4a846fb8b12) (w 0x1aac37d89491b6e 0x25c6178d8e8df7 0xac416a8141046e 0xc0413d8c0d0686))) (q (q (w 0x245440081418d9a 0x1f4e3e989769007 0x24ac0e3c0f5038d 0x11e4465838e9333) (w 0x2b963058bf29197 0x190a53dc4eb14f5 0x1d8c3a5852b063a 0xfbc1bc87890f46)) (q (w 0xeac04a80e90046 0x136c543854b14f6 0x33c088810b13b6 0x1b643e1431d89d6) (w 0x1a5464843ef8db6 0x3a40b6810a8c87 0x2d140a3895e8f47 0x18425f9c0e90216)))) (q (q (q (w 0x1b4c4e04c2f8c02 0x1b2c26e86ea9383 0x277614589dc9887 0xaf44458989114d) (w 0x20b2648c2c51182 0x26f449b82c91506 0x200c4a9830104f6 0xb1446082bd1116)) (q (w 0x24dc24f86fa937b 0x26f406c882d1506 0x254c281830104f6 0x230415e888b1006) (w 0x25f444546fb858a 0x26f616288c1057a 0x266616289991181 0x26644aa8a3d12a1))) (q (q (w 0x229c40189530df6 0xb1446082bd1116 0x325a660cc911282 0x83439382450aa6) (w 0x193463985ff0632 0x1c0c4a88cc58afa 0x330427e87c305ee 0x255453c8c3d0e5e)) (q (w 0x200c5d589531332 0xb1446082bd1116 0x229c64889410df6 0x23f42198a12987b) (w 0x13f43e1845f06d6 0x274c47e4cc189b2 0x12c44fc49d38b9a 0x2dfc27a897293f3))))) (q (q (q (q (w 0xdac068819908be 0x27e447e89ff195e 0x274c15982b101de 0x18543e184bd0a5e) (w 0x24dc21f8cc113ee 0x25444798c230746 0x85c4aa842b0e5e 0x3d44168c3d1292)) (q (w 0x32444a086fb1256 0x9ec48a88e11002 0x200c5d589530602 0x230415e888b114e) (w 0x10fc49b46fb858a 0x27dc4798c231982 0x116410b89550856 0x1ce415e82c51182))) (q (q (w 0x21ec1f742178b12 0xfbe4b884ad01b2 0x20b41f782171255 0x33143e142178e72) (w 0x255453c82f70a0a 0x25244cc8bc1167e 0x2eac41683ef042e 0x254c39c86fb0c02)) (q (w 0xaf444588a71006 0x229c4de82c51182 0x7342cd421792a2 0x1bee39689f687df) (w 0xc0410b89771281 0x230415e888b114e 0x13a43794217858a 0x255417582248e5f)))) (q (q (q (w 0x20b40bc8343061a 0xaf410b888b0592 0x89616288c10dd2 0x34123d9c1d70f65) (w 0x85e4368217044a 0x89622584a308e9 0x1c92048c0910765 0x1aec36b83290e62)) (q (w 0x1f0e0fc80a88e63 0x1f92400c2550bf5 0xaf43e84803838e 0x187c1f747d58faa) (w 0x225c54b880a87df 0x2400882e505e6 0x443ff882d8026 0x1f72436c0130012))) (q (q (w 0x2e2416c187105a 0xa42c540b9888e 0x20b43ff487b946e 0x7442be8cde905b) (w 0x24008882c9117 0x20b63e880131bca 0x202a453c6b917c5 0xc043ec82ed0fa6)) (q (w 0x214041807d0686 0x20b46f287ff0faa 0x4c00880090fd2 0x1f4416487d110da) (w 0x1f2616487c8905b 0x2e0c405486d81ea 0x1f7417282f3112e 0x4c004801110da)))))))))) (q (q (q (q (q (w 0x4617287d88013 0x1b4c40582ed0fb1 0x144c3ea8b9b0d8e 0x203c0268049092a) (w 0x127c2258a170d72 0x2140418009139a 0x42009c82d00fa 0x203c00987dd1382)) (q (w 0x285c24a86b90a26 0x134024844b093e 0x244e6882d0faa 0x2603e80850106) (w 0x1f72008c135021d 0xc3448f4013858a 0x5e40d0876d0686 0x202c1758b5b0f9a))) (q (q (w 0x3b457387d905da 0x20b42a287e3007a 0x1fdc03e80850106 0x1f243ea80130012) (w 0x138456e40098fa2 0xf61398ad28027 0x1b0a024c6130cdd 0x173c10b404d8b46)) (q (w 0x20e2d183a080fb 0xe8a042c5a30bf5 0x15ec10b41358b46 0xe8e2c082168743) (w 0x85a270c5a30b0d 0x194410b457b8b6a 0x161e2dc82168b03 0x85a2dac5bf042d)))) (q (q (q (w 0x16f410b45b98b76 0x7ae2d181ea8b77 0x85a025c5a30095 0x174410b45bd8baa) (w 0x173e35f82168b7f 0x85a2e8c5d9042d 0x175c10b45d38ba6 0x175e35e82168bab)) (q (w 0x85a2ecc6b7042d 0x160c10b41e583ca 0x16c62d882168b07 0x85a2fdc64b042d) (w 0x194c10b464b8cae 0xe761ce82168ca3 0x85a0f0c1e1042d 0x78c10b45b78b6e))) (q (q (w 0x7a60f4821683c7 0x85a329c9f1042d 0x292c10b465794ae 0x1af654f82168d6f) (w 0x85a35fcacb042d 0x286410b46c3954e 0x1f2647382168edb 0x85a3e6cb77042d)) (q (w 0x2ab410b47d1964a 0x1f6660c82168fab 0x85a318c631042d 0x1d4410b47dd93ea) (w 0x1f8e60e82168ea3 0x85a3fbcc1f042d 0x2bcc10b480b959a 0x20b645b8216901f))))) (q (q (q (q (w 0x85a436c5a3179d 0x196c10b48b79322 0x230662282168cb7 0x85a2e0c5c1042d) (w 0x287410b4207840e 0x826104821691c3 0x85a018c031042d 0x25ec10b41e783ce)) (q (w 0x23ce55c821691cf 0x85a47ecaa1042d 0x170c10b4915978a 0x247e50282168b87) (w 0x85a24dc49b042d 0x25ac10b44198832 0x24de66e82169257 0x85a4a0c9b3042d))) (q (q (w 0x280410b494999da 0x254e677821692a3 0x85a4aacd4b042d 0x168c6ca496b98de) (w 0x25ee634821692e3 0x85a4c8cdaf042d 0x293c10b49999a46 0x26f669882169367)) (q (w 0x85a4e6ca1b042d 0x23bc10b49d39a22 0x27c660d821691df 0x85a1dfc5a3077d) (w 0x197410b49239246 0x27d653682168cbb 0x85a203c407042d 0x168c40042179852)))) (q (q (q (w 0x195419587268b47 0x32e455787f29003 0xf9c3598c5709b2 0x127c61687bb0a8a) (w 0x27e6004835f06c2 0xd4248bc9170931 0x7942da43519986 0x303a500c5d50b9e)) (q (w 0x1f12502c5e1086e 0x1aec35c87ed15ce 0x369c4be8b6c942f 0x1f8417987e9142e) (w 0x1b5c1ed83e507ce 0xfaa50cc009112e 0x286e2a284ad1972 0x1f1250ec29d01b9))) (q (w 0x297435c87ed1206 0x3740bc86b31b36 0xf941f38aef18d6 0x1eec1b0836307b6) (w 0x3d43f28a1d018e 0x50ec0090fde 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372529668),(4,135),(7,128657491853445),(8,418848510717370376),(9,68725584338964),(11,128657491853459),(12,128657491853475),(13,131952268165252),(21,454903697558937605),(22,552186244958834735082623836293),(23,574470677118448055489593131141),(24,9408938471362221334630),(28,9003002018649834406021),(30,9445818463007228428481),(32,212949262803023434589264822288),(34,57181517660167),(35,905319193217540233),(36,77380144857965714686648528),(37,100067035111527),(38,1144050109400924263),(42,1188963496839159812),(43,1188989885118226436),(46,1031438677367636101),(47,7674638256168789745804),(61,14942214005766452543494),(62,132506789388390),(65,13423403111),(66,1144045712696524903),(68,106114751643782),(69,1139543212245663925),(70,95668115996806),(72,3837283095438648680465),(83,5192893617573557357054497390166216),(86,47833453600787),(92,3209958663101958225939),(94,9224371956933029175443),(96,117658147291287),(111,116560313385109),(112,4058752127208774099017),(121,84023517550922875531362322),(122,5704785945),(123,959369535638675603),(124,9076770979995400216723),(129,819742003801809042),(130,963857191877664914),(131,963870386419859607),(140,8560081975006121369749),(148,8707894651364685938852),(151,8080516166485946712196),(153,14966546578),(154,14362927207),(160,37782695350064707480772614),(164,837769045016584217),(166,572024226845179935),(177,9445818464106941382849),(191,53332622778385),(194,436889297707253777),(207,77380661429821032251269145),(208,35737819275309),(214,77078318979200409028534297),(220,1393944955634238029669111417706056277599240196),(227,116556756066369),(229,1135006622973837436),(233,8707894651364685750405),(234,8449559144797226287238),(238,1324087980348203042),(239,1324114368627269666),(240,11208515686),(241,11745419366),(242,12282290278),(243,1044943977483362406),(244,100617059360870),(245,819750800901554279),(246,50583374045209),(248,9297978736455878959163),(254,559602701007230945243043422263),(257,571991241496305699),(259,102815948365926),(260,1085496715363328102),(261,1076489516108578987),(267,1148550411298848870),(274,9003002018100078125204),(277,75564874330933331513000077),(282,309508586273183539191775100934),(286,572024226845179951),(295,131403183644834),(303,2150158270771006041674036698923024),(305,1031445275377049801),(311,9445818464105129156753),(312,5192893615759615162255549444726960),(318,14499438109751106387972),(320,837768495260770329),(328,109413689352324),(338,140754468954238),(340,3984965149814424313933),(365,549471593488007187),(366,38387896044061079367925786),(375,16980074540),(394,119686534117683002794442758),(396,105014904578210),(397,20771662145633617718882062355829112876),(398,16617317553994381932070272602304880646),(400,2555776748051376657561661292544006),(401,2555776747748960717202868393869318),(418,88515048620080),(419,35738289020945),(424,633902377916621096989640810566),(425,89070240825411),(430,887298196832829572),(431,109412279795844),(432,950348591616016516),(433,1022406185653944452),(443,11953868503918762827780),(444,11953940561512800755716),(446,463924643527991334),(450,68725986951193),(454,954875284611965060),(455,1026932878649892996),(456,125358554259597),(459,179226167279687),(460,179227241021511),(461,3763523139640452431888),(462,118210990497894),(463,14362935495),(464,15369789542),(465,15772442726),(470,3984965149814423920645),(476,631423777164772998001934770326),(479,74357535088955371765809255),(491,269902968788186869195566759980),(492,8389492813),(493,923326993851793540),(496,463922444504809545),(497,4706034071859358215387355275894882),(498,986377388634980484),(499,1058434982672908420),(501,73753109063630655013429452),(503,9335137996365947764917),(504,53332622811168),(512,9445818464106941358256),(514,8264979114614571147327),(515,1099008066819752038),(518,33249297426088228964196377),(523,69823350923296),(524,1099010815598895206),(525,5192923331760982463072209833967816),(526,1085473624947933318),(529,18445188629502782599727253331441336326),(531,1513254010118275088),(532,1513262256791060496),(533,139105066270805),(536,77078318979195458072092697),(541,1008921229187940496),(548,14647120165776485146642),(555,981902380739747986),(557,1053944579265757355),(558,3837377677628765667349),(563,8560320693827207323812),(564,8707894648615906992292),(569,990910679573102740),(573,35738087776288),(580,122610110759111),(584,1582191373794443236556237485244420),(586,999917878962077846),(589,1153061708111528038),(611,50033483800596),(613,9076793500193768792262),(621,53332421550100),(624,1053967672365301863),(627,5839167567),(645,138553499295956),(647,1135036313546424524),(648,9003096601389707141321),(654,2150175607069896720337866078683142),(659,12913153249393756520478),(660,12913288357932669026334),(661,12913288357382577635358),(671,1008928926708973726),(672,1144037465621479582),(673,1144036915530088606),(700,3800295016303744548899),(701,135805726679142),(704,140203907735654),(705,15235047526),(707,9076870068534930620518),(713,41543364945226286889026084396324241586),(717,1062977070777794724),(720,67626139820100),(721,1144045712696664167),(723,8412670130559935741997),(728,131406874861670),(729,9408839397670125191322),(730,9076843043636752203878),(731,131404995551334),(732,9076870068534930358374),(733,1071984267951915110),(734,132506789159014),(735,128108474212454),(736,1071974922304405606),(737,1148547110884655206),(743,16577388646),(744,15638012006),(745,15638241382),(746,16175145062),(747,16577650790),(748,17114783846),(756,549500184615862322),(758,9774951978612027426485860510397357251030140633092),(765,132507192090726),(766,83023127379993),(776,69827377856604),(780,1139539913710534820),(782,8191327264458348740791),(792,1139543212245418086),(793,1135039063399366828),(794,8855504637148823593123),(797,1062977070777671843),(801,1153061707574919358),(803,1648378493627318318),(804,1648386740300103726),(805,140203773485158),(808,132507191599206),(809,7969961829224621981798),(811,1031441426146426982),(812,9445881518899972260015),(813,9445881521096176820326),(814,77078097897524390775898214),(815,1144046262788374702),(816,89070240825351),(818,68726255484973),(859,1099008066819743846),(862,77078245471463234409357414),(863,77380661380295731948421222),(865,134706349072486),(893,9408979022454189818076),(906,1026922981165604956),(907,631424986791577897380039155902),(915,1153061708313116862),(916,131957100593356),(919,68726725288021),(920,1148557008100139191),(926,1157564200911634496),(931,125355869315179),(932,14351864145614343290884),(933,14352044320389790793794),(934,14499438098204019703812),(935,141304224292990),(936,9003096605238198829158),(937,14610172612439680614406),(938,14794766178158820032578),(939,15089733908562725355524),(940,15089787958356128956422),(943,3252489),(944,29319845709387882234544132),(945,14351918195407746891782),(946,14462598659850004201478),(947,237713202851810149244262924306),(948,14794640053176776130566),(949,14757800630218742456338),(950,1148547113166618726),(952,14227767320),(953,9335137999113988522038),(954,3219739),(957,3252519),(959,3350823),(960,563007134804320292),(961,9224227790059651907651),(962,1085495068914647213),(963,89070240825423),(965,3252549),(966,3252551),(967,15906611325),(968,42374132442590650273090883088098410644),(969,33551602663466231138893870),(970,14610298737421724516418),(971,141304223744096),(972,15053020595190753755202),(976,1825629815405912092242252031639556),(977,30238650343444),(978,3187055),(979,14499618272979467206722),(980,1139532766214004890),(983,1053962173263970376),(985,8449410519962142138407),(986,774708206148550700),(989,1144003375592931454),(990,38085258972452033805811718),(992,1053967671761666148),(993,8597119583838905966732),(994,963859390498111574),(996,1148547663123529830),(998,8892402610752518905958),(1000,9003074083390160969830),(1001,68725986828313),(1002,1148550411500175462),(1004,9445881521099397914726),(1006,1148557009375182950),(1007,2535551290036946105958170873692166),(1008,98966919331972),(1009,9076883580983482564710),(1010,954852191243370580),(1012,864780198695960640),(1013,1085464828586475654),(1014,819744202422255670),(1015,729666712316706840),(1017,1134996176338190460),(1019,1085496717242605670),(1021,9445818459157528182957),(1023,1008895386771816544),(1024,9445881516150320799919),(1025,7822149150665692143681),(1027,604181237950387018668943917188),(1029,77380661380308925886742630),(1031,8781695138458540515430),(1038,66498779234051551420006532),(1041,1148524020670529670),(1046,5192928283521619134348840108343398),(1055,1053962173800874068),(1057,21103725730898245409430911948840632326),(1058,1148522920890466438),(1070,990909029164671124),(1073,1148522920622030982),(1078,633902075796053851399440171111),(1085,3984965150914137309189),(1088,105015240040582),(1093,8671001156069300281517),(1099,837758600931737658),(1102,132503030710406),(1107,631424986016823653483358371992),(1112,549494685379813411),(1115,1085493416425791590),(1120,9076829499850306502758),(1125,4949494795786518098501909433450628),(1126,5071211541165355067697820354396340),(1127,8449599696438547857609),(1129,72845197015620544632070284),(1131,986391134744920196),(1133,74357608907455764484284594),(1135,67103352950441143751065734),(1136,8191322758109136601190),(1137,8191345281055680061594),(1139,1099004216314536038),(1141,68725584339012),(1143,633901773896676368766224408678),(1145,9408979020804116889702),(1150,9408924969360372056166),(1153,391843406298685460),(1155,5839020054),(1157,73752924587170621149184163),(1159,252568180981081323446043262992),(1161,123616244075262640916799494),(1162,9224403478281526370406),(1163,609131789255712101706524459154),(1165,9335106465120168443968),(1167,9003074085041038983270),(1169,9408924972660584398950),(1173,9445818464107209531494),(1179,77380661380291881979748454),(1184,1108016365586137190),(1188,76473450452709699896279142),(1191,1157550457016320096),(1192,1139543212245295206),(1193,5192923331761572853465307472789606),(1194,8560081978854344818790),(1198,554626153516774707917492453380),(1199,423386197889835030),(1200,436896996973273119),(1201,391858252256043033),(1202,68725987065936),(1203,23575861470594266571079686),(1204,75566940623005555088785586),(1205,125907370434662),(1206,8389492795),(1207,15905824890),(1208,1067478471247413351),(1209,2150158270771006118228631549427716),(1210,864796144299327633),(1211,6510092350),(1212,12818587713),(1213,1108016365787439206),(1214,35738087776281),(1215,14647012050793696116740),(1216,1130524467246309524),(1217,125236872338649382154235876181535344427014),(1218,75566940623001157109244051),(1219,109963310071862),(1220,53330676506679),(1221,4362584089),(1222,53330676531225),(1223,81915763957782),(1224,855784546460942438),(1225,7859177766045600620608),(1226,1139531116543770772),(1227,68725987065888),(1228,574464024742419781414476505113),(1229,23576710020813959689478148),(1230,4362469401),(1231,75318694191126),(1232,8389304345),(1233,68725315903513),(1234,13423026248),(1235,8389607509),(1236,9003002018649833939091),(1237,9076798002144061595846),(1238,9076798002144061595798),(1239,122604070322286),(1240,100065961246871),(1241,9076883580983482826854),(1242,9335160511064274591925),(1243,53332622876737),(1244,9076770979996407218326),(1245,69823350890544),(1246,604183353829068991418288095334),(1247,2150158270771006118235229424582662),(1248,69825297080375),(1249,128106594992228),(1250,9445818464107210014913),(1251,139104127500388),(1252,7859114700806403817619),(1253,567045152502920110435027959940),(1254,4990047234985534171455081400459319),(1255,71335183677958597983772873),(1256,56631627382820),(1257,5132058764535369091421189289574502),(1258,12080848960),(1259,1253440),(1260,1026920231916568620),(1261,53332018757652),(1262,959366236768223379),(1263,128108474138688),(1264,1026937271796375576),(1265,9003002020299303198868),(1266,64684615335991317232820244),(1267,8560320698775009566884),(1268,8412580045369423429668),(1269,8389361723),(1270,68727664844845),(1271,69827377799213),(1272,1148550409419677798),(1273,292766415063482400),(1274,9408938485107660308582),(1275,9445881522748867313884),(1276,68010010412640823489478788),(1277,1004408280825659536),(1278,436896998315450393),(1279,633901773896676296738548031508),(1280,1085491768299282534),(1281,604186074354943536047022768328),(1282,1085478024404041873),(1283,77380144857962414540955849),(1284,8892375604549394178212),(1285,16980598910),(1286,572024229395619902),(1287,9371810715761507786807),(1288,76473782494107421224206360),(1289,9408979020804519493833),(1290,1139541013222129728),(1291,631424077182307821549712269337),(1292,631425893596483432065046446105),(1293,626471412987488567751905738905),(1294,401138517407395897063221239866),(1295,8707908163813708046537),(1296,563000535117389846),(1297,69822948237334),(1298,9445881516150992011439),(1299,1157564206682996820),(1300,69825297104947),(1301,571991241496346666),(1302,468414498119122961),(1303,51682885672982),(1304,499958389490360388),(1305,105015843971218),(1306,8523849836),(1307,59380540940324),(1308,42540184510209612195661434540143157406),(1309,77380587593335931865243849),(1310,1148557009375502556),(1311,9445818463005349118097),(1312,9335106465120168116248),(1313,8449581680390569140357),(1314,9003074086690306465988),(1315,9003096604688644874436),(1316,1139541012483932224),(1318,9003002020299303198916),(1320,77380587593335932066791632),(1321,9408979020804519690448),(1322,1044961022799683717),(1324,1004400035360940166),(1325,73752924596188818204934349),(1326,9408938480159858057399),(1327,563009334029361188),(1328,3691397127),(1329,83015275585556),(1330,73753035317191153861173381),(1331,752158319288533062),(1332,9445818463007429755073),(1333,60480052568134),(1335,454914145604149268),(1336,50583374045204),(1337,454916894383218713),(1338,486445391383535689),(1339,50583374045252),(1340,139105067114622),(1341,53332018855961),(1342,6510092336),(1343,463926292795432998),(1344,77380144848956864352264368),(1345,391847256133091353),(1346,1067410293070250020),(1347,67626139820052),(1348,255045572327589054522597621764),(1349,68726255214637),(1350,2251600032976984778332598683672619),(1351,9003002018100078518420),(1352,1112510068736827588),(1353,77380144853462115059105968),(1354,8389607521),(1355,8389402683),(1356,954846692409614360),(1357,77380587633871627650564301),(1358,9445872512250876231885),(1361,69827377741886),(1362,53332421566534),(1364,9297974234509478469695),(1365,75566866754954021060403378),(1367,8523849820),(1368,71637267491291341035053129),(1369,47834460635158),(1370,68725651447876),(1371,9334872255943540482113),(1373,131406605836410),(1374,8560284664479895593158),(1375,8032096675049588280127517135863814),(1376,1085497267937902756),(1377,14832099453),(1378,563009333223923780),(1379,8560262142083443769353),(1380,596749970494485033661232152710),(1383,3210102802482041643047),(1384,2576128491667288936085706539925510),(1386,8892375604548789969060),(1387,864793391425880128),(1388,14832083003),(1389,77380661380311125580972207),(1391,9445881518899032973502),(1392,68725986992187),(1393,810731505945059460),(1394,563007134804508717),(1395,391848905669009433),(1396,3837377677628564643910),(1397,563017030879158357),(1398,64684393799417097904922632),(1399,1053962173263855674),(1400,14757962765303624187934),(1402,1144036915261628577),(1403,68725651447828),(1404,1139548708125474840),(1405,1053962173263740972),(1406,4686036000755170156606),(1407,9297974263098257735804),(1408,1053962173263904832),(1409,128657491853492),(1410,9335119977568653639776),(1411,2576128492272047016320048250077190),(1412,9224362949183414984863),(1413,463926291855884326),(1414,4686036000755170156603),(1415,37782732338139443466092588),(1416,1053962173263822902),(1417,963857191877664917),(1418,572010484829003835),(1419,1139541013222342836),(1420,262470492148165809933201719312),(1421,119688341966159519812812806),(1422,53332153114649),(1423,69823350923289),(1424,5192928283521803781939608538972294),(1425,9224362949183414198299),(1427,69825297129531),(1428,118477608307068424572575750),(1429,100063745957947),(1430,16912474191),(1431,69827175915551),(1432,141304224292960),(1433,141304223744064),(1434,141304223498319),(1435,35738087579673),(1436,7084410014100092207265),(1437,6510207008),(1438,619044377583409274917980520580),(1440,141304359002208),(1441,2147688455),(1442,34636696854548),(1443,77380144857964063338397841),(1444,139105066909876),(1445,139104127189092),(1446,1139541013557977306),(1447,68726658211932),(1448,9445872513900143747292),(1449,122604070322238),(1450,1135035763589218428),(1451,32439284260889),(1452,16442687588),(1453,35737819144217),(1454,4949504701725016120719537022992516),(1455,9003074083389556687011),(1456,34088820334614),(1457,328780366661976081),(1458,9408938480160462266546),(1459,564532698138107373520033136656),(1460,1130529414847176891),(1461,6174711875),(1462,99517815881782),(1463,170156138857637947955733449976270035296262),(1464,628911625031406149845175746576),(1465,819754096751288383),(1466,69826370822199),(1468,77380660758732454326886425),(1469,250093812170447533423001124868),(1470,9445881518900375281886),(1471,486447590608248900),(1472,1004359347591520278),(1473,8389304379),(1474,549493036313624595),(1475,77380144848958513820860591),(1476,131400163344478),(1477,633898146676459638310772990149),(1478,8523849813),(1479,1062977070777917636),(1480,75566940623001157109194899),(1481,69217681669002059599462444),(1482,8389353557),(1483,3984965149814021595204),(1484,5192928283521803164900276073914438),(1485,572024229194113079),(1486,1022435876964696212),(1487,563003834994483250),(1488,70126147119328882098208916),(1489,887309743919513732),(1490,1182057926747326108451040083808557375556730884),(1491,262469585527588075253608267780),(1492,4685968438514153873433),(1494,4949472510447811757483962417119432),(1495,604183656060523895077528502472),(1496,100066363891861),(1497,38387305919409498479984711),(1498,128654404575399),(1499,53330676531231),(1500,53330676473887),(1501,5192928283521803768455752859795631),(1502,73752334255334215747051668),(1503,1139543212245663908),(1504,9445872508951536042110),(1505,534855084482621869633850269751),(1507,8707908163813372436644),(1508,436896996301938708),(1509,1144036915530088609),(1510,1004350551364132889),(1512,4685909891718998056985),(1513,9002970490153102155909),(1514,1139531116745236628),(1515,75566866790984467414089906),(1516,4058752127208035762198),(1517,4058752127208505663558),(1518,617050328923709510),(1519,2576170576490284032236265043787782),(1520,9003002018649968648388),(1521,5172633493307874108342654270357656),(1522,819742003801809045),(1523,609131789255712101706524459157),(1524,887268507200036962),(1525,4612172464368527310916),(1526,3837386685927331012616),(1527,68725987065881),(1528,21103644591356310488466182758950109190),(1529,391843406231576596),(1530,17614238560734473457059873699916021766),(1531,1024091),(1532,8389402715),(1533,8560320691627646886052),(1534,119988322720105807885680644),(1535,391843406298685448),(1536,391851654649405465),(1537,3800421132487614578713),(1538,75566940623002805772632227),(1539,567044850271465209526513451142),(1540,14462814860124271362078),(1541,463922444504735766),(1542,35738087776304),(1544,8389484589),(1545,16980508859),(1546,9445818464105330712752),(1547,53332622319625),(1552,9335115478367811158212),(1554,999917328065290387),(1555,8560262142083443769497),(1557,9335106463470296932410),(1559,130300651741276),(1560,119687235224564391571881990),(1561,207996898847158477818741964804),(1562,69825498669088),(1563,3984965149813551734804),(1564,8389484645),(1565,563009333223923732),(1567,9445881522747860492493),(1568,9261238419632245866620),(1569,68726725288027),(1571,8523849825),(1572,604185469892033728732838142116),(1573,1026937276964839561),(1574,563003283963379743),(1575,3837386693623241170979),(1576,17614238560734473457059873699915997190),(1577,8634058128326315778182),(1578,9408965512754818982063),(1579,604181238061297200779406622854),(1580,9408947483511224983702),(1581,572024229798092847),(1582,9445881518900173562039),(1583,2150185509078721673959301611405318),(1584,9335137994716479037604),(1585,436899746289295377),(1586,1062978720045375689),(1587,4949472510447701054496573549084804),(1590,100617395003524),(1592,1112518865903722660),(1593,4949504701725016120719537023131811),(1594,604185469449262325870014120137),(1595,8449581680390569533588),(1596,463926292661215268),(1597,1144036915731415198),(1598,1112518866104737967),(1599,9445872513899808121045),(1600,9445872506202085826686),(1601,71335183677956398759051412),(1602,8744815141316914987162),(1603,1085497816955330684),(1604,1085497817693896828),(1605,68726725288013),(1606,9003096604688644874404),(1607,698092031062720554),(1609,69827176415279),(1610,486444290798067732),(1611,77380661380310577234706608),(1612,69822948237350),(1613,1053968221517553861),(1614,572025878663061566),(1615,54429986775078),(1616,1393940871913751135490910928358373325824638980),(1617,15905841277),(1618,1053962173935091798),(1619,5192893615759615162255549243400368),(1620,7084410011900531949695),(1621,9076798001593970114583),(1622,118779397026608461018873860),(1624,9076798001594171441305),(1625,1067410293070250052),(1626,810732054089834561),(1627,563005484933226569),(1628,1139539363417989216),(1629,73752592523266994701131924),(1630,123315045836203089296113709),(1631,1085497817693896837),(1635,619044377030187124733630783666),(1637,77380144857966264442298513),(1638,9445818464107210014865),(1639,532372252379549026161985265815),(1640,1053962173263577112),(1641,12818325536),(1643,860283197883506850),(1644,1153061708313092311),(1648,941309501624598596),(1649,4888650045273935947001352677826630),(1651,3837377684775188856877),(1652,69218973125754596474896518),(1653,314473646127153998485709750338),(1656,69825498456123),(1657,69825498456095),(1658,68726255485005),(1659,9335137999115062558900),(1660,6308945927),(1661,117656267792451),(1662,68725651382317),(1663,999917878961954963),(1664,3837386685926861209608),(1665,1139527266104672314),(1668,163424407381511107640194809860),(1669,1765480330611736622),(1670,114905475416096),(1671,53332622581777),(1673,72846230213461798211363014),(1674,47834259251231),(1675,1085486270942593169),(1676,116004785676358),(1678,138550545735777),(1679,837769594772398143),(1680,8412616112100734443564),(1682,4161200135),(1683,68725181620269),(1684,76473450488741795987030100),(1685,8191327264457341788313),(1686,529870376669163829950157144080),(1687,9335106469518751998149),(1690,14647102120587623063570),(1691,16912687228),(1692,1112518865903722669),(1693,8523472958),(1694,9335083949869401145408),(1695,436899744678412305),(1696,463926291520135173),(1697,69823350890528),(1698,139653010686105),(1699,499958389288804420),(1700,15033639008),(1702,53331616079897),(1705,170157302175528129783450955514526300479494),(1706,9003069581441411424420),(1707,4949504701120663904890212757184717),(1708,70124191539250138139795478),(1709,1044931881579372553),(1710,8892393620597372223599),(1711,4058752127208773902383),(1712,20771013044145257318815120054573842438),(1713,436895895246807060),(1714,633898146676459607517467213856),(1715,9335137999664482746544),(1716,1085493418573504685),(1717,1139510220050669633),(1719,815235099330445336),(1720,138550612820022),(1721,21103644603738430964414118422443728902),(1722,463922444504834121),(1724,9224484556820459643050),(1725,55531042127949),(1726,14361993295),(1727,125357748199527),(1729,117656066375738),(1730,130299040931876),(1731,9408979008708549451930),(1732,12818325529),(1733,633901773896676366566060236932),(1734,59380608049219),(1737,9408974501257744490521),(1739,83566776385560),(1740,968374536876777616),(1741,619044376439724661944037318790),(1742,139100771762230),(1743,571991241227755547),(1744,571991241227771935),(1746,534852968530387177594783252633),(1749,1787968635558502404),(1750,77380144830940816776732848),(1753,1157565306194624596),(1754,7859128216003466666008),(1756,75869098223371226418159803),(1757,887299847174111366),(1758,8449599696438547390597),(1760,51133398310982),(1763,74357940935341590908985522),(1765,237708971168674583382570696710),(1766,123315045777652445849600045),(1769,41543364890752995782598201984075350168),(1770,391847256401567769),(1771,3837283095438648614929),(1772,14227767350),(1773,193140409191569816914415919108),(1774,2089281327771814240621441486815236),(1777,9334737118263744389144),(1779,3800484189480675581997),(1780,12282167320),(1781,1499160),(1785,1966233)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2479771,get4 s2479771 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2479771 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cf436b8b1f0f75 0x26d444b8ae716da 0xd841b186ab0fc2 0x225e00480f50fca) (w 0x3ac0498b6f12cd 0x42c08883430472 0x31c0bc899d17ee 0x28d426c83f9100e)) (q (w 0x1e1c3308353155e 0x26d600480f50fca 0x1f944fc87d30ffd 0x1fcc4da87c501ea) (w 0x1acc3f049b58fc2 0x26d607a87e5136a 0xf941f38b1f1855 0x26d43f0800907b6))) (q (q (w 0x201c1678a1c936b 0x1aac3dd81091432 0x27e600480f50fca 0x14ac0938a17112d) (w 0x4e408580b5098a 0x1da43d687650eea 0xd2411c854f0136 0x1eec1a181530cc2)) (q (w 0x32e40c384d90a96 0x3d43f289b513f2 0x2d6004878707ce 0x225c35d89890fd9) (w 0xf9c07a87e51972 0x26245b641278012 0x49c3e286b9167a 0x32e435587e10dae)))) (q (q (q (w 0x241f380f50fca 0xf941f388071856 0x1f9435587e107b6 0x2d2093c00901ea) (w 0x2d63dd8127018e 0x29743f982eb0861 0xf6c1f28aef06c2 0x1f84004836307ce)) (q (w 0x201c56c80b50f76 0x3d43f287e10d66 0x1f841508009136a 0x1fcc4da80b4824f) (w 0x1aac50d40b5824e 0x1c1c6a28803024f 0xcf41ed83e507ce 0x198600480b50fde))) (q (q (w 0x1fb45b686bb1679 0x262461547758012 0x1eec36b87e10eea 0x49c3ff86ab0cc2) (w 0xf6c1f380b50fde 0x124a093c00907ca 0x7842dd43db8942 0x1dd627886f287cf)) (q (w 0x2223ddc4f70de5 0x2404640898012 0x1fb600489ca811b 0x10723f9c00914b1) (w 0x243f5441d8012 0x200e00488228fd7 0x218a411c0091089 0x2444048458012))))) (q (q (q (q (w 0x220600488de90c7 0xf921b0c00906c1 0x241b143e58012 0xd76004835c86c7) (w 0x235a40ec0091039 0x2409748978012 0x2276004889c825f 0x20b246bc0091745)) (q (w 0x246cd482d8012 0x201e004880691bf 0x26f24dac00918ad 0x2456449bd8012) (w 0x27e60048ce89397 0x301a50bc0091641 0x246dd4a198012 0x28760048bc29437))) (q (q (w 0x752525c00918a5 0xa5400d40098012 0x175c35341d58526 0x173c15c4a4f8896) (w 0x18ce10a863294af 0x288a52cc0d90449 0x211419c4a5d81da 0x33340b48823048e)) (q (w 0x29b639187210ce2 0x176454fc5810baa 0x29a550cb410dae 0x32e4529864d18ca) (w 0x187c2ee8a3d187e 0x3172053c797128e 0xa3c35347978d76 0x1242553c5830b9e)))) (q (q (q (w 0x2ab6088810d02ee 0x286254dc73b1535 0x17ec3384a19895e 0x175439d82730c2a) (w 0xe8c2fd85fe9573 0xe043184ac98db2 0x1aac65c8c749597 0x2b4e5198724959b)) (q (w 0x2b664a282f310d1 0x277256ecb1f128d 0x28dc0718219191e 0x86613d82b3067e) (w 0x2c146c3853915a5 0x161465c87050c4a 0x1ab422586b90d4e 0x21a414480151286))) (q (q (w 0x16164a286d71682 0x251a4eec57f0115 0x249c1678b1f0b0a 0x161656c88bd01ea) (w 0x20a42c282ed1145 0x21a22c2c94510d2 0x12843294ad38532 0x16042e088f895df)) (q (w 0x2a8247cc5c70b9a 0x25746ee81b3150a 0xacc07288d9121a 0x1ffc10c81de91b3) (w 0x236400e8001036a 0x1ec0eb877d11f2 0x97412d8b570562 0x24fc353856f067e)))))) (q (q (q (q (q (w 0x24344a380a70d72 0x112c4a186ad0ff2 0x5e407a89270b0a 0x22f4202882915a6) (w 0x9ec17b884b15b2 0x221c4a282ed1146 0x20a458f8869057a 0xbb44518ad9117a)) (q (w 0x2b72053c869128a 0xbb445180a70dae 0x20a456c88bd128a 0x17542dd40a790d2) (w 0x18f40eb85a90433 0x30045d482b70726 0x228a2c2c0ed061a 0x22f44a282ed15ce))) (q (q (w 0x221c053893315b2 0xb244148869057a 0x160439040a790d2 0x1ffe30f87508ff3) (w 0x1a9a07cc39d01f1 0x1604391484b8742 0x119c23c48a38bb2 0x119e35783811742)) (q (w 0x236603e83a11245 0xd8a47ccc550119 0x2d9464d490d8afe 0x24ce1218648924f) (w 0x165c22781bf1435 0x184c2be88db191a 0x33f246dc6af0bba 0x1074416493f89f2)))) (q (q (q (w 0x250e13d8b9e905b 0x16024a2c2c510d1 0x257624987270106 0x1804542c4f71875) (w 0x2b661868afc95a7 0x29c37482bd0861 0x35244148945117a 0x262c41440a790d2)) (q (w 0x251445e830d1a92 0xaf444380a7128e 0x328c20340a790d2 0x10144c54887839a) (w 0x251617580a6880b 0x21a44a282bd0809 0x10146a48828880b 0x29e17880a6880b))) (q (q (w 0x20a62eb839d17cd 0x21a420280a71179 0x28fc6c28936814f 0x5400680dc880b) (w 0xe0425787ec90d3 0x7f618b81fc917b 0x13742768cf31ac1 0xc5c4e64937955e)) (q (w 0x1084276854e928b 0x152c04d851c928f 0x10542d549cd8a9e 0xc3469d4add8822) (w 0x2c160e3890495e7 0x2c8620984110901 0x2b72592c0f51209 0x2cfe2408b3d8d02))))) (q (q (q (q (w 0x104420785c915d1 0x104420783ae8b93 0x2c96592882096cb 0x2db635781c9080d) (w 0x1a7436c86db1599 0x5c007878696df 0x18ac3e84b778032 0x13ac2a347d18d52)) (q (w 0x29462fd8a50973f 0x29a5d0c409178d 0x1cdc05344ab8956 0x1ce639c80a68e6f) (w 0x29a281c503014d 0x1cfc05344ad895a 0x15462a880a68e7f 0x29a399c733014d))) (q (q (w 0x140405345058a0a 0x10be21780a68a03 0x29a2aac555014d 0x14bc05345338a66) (w 0x14c629880a68a5f 0x29a29bc537014d 0x14d4053455b8ab6 0x154e2a980a68a6b)) (q (w 0x29a2abc557014d 0x10d405344338866 0x10e621c80a6886b 0x29a2b0c561014d) (w 0x12c4053455d8aba 0x129625280a68963 0x29a253c4a7014d 0x1564053449f893e)))) (q (q (q (w 0x6460c880a68ab3 0x29a2afc55f014d 0x13f405344fb89f6 0x14b629680a689fb) (w 0x29a0c6c18d014d 0x64c053418b8316 0x63e0c780a68327 0x29a2b6c56d014d)) (q (w 0x159c05345638ac6 0x15a62b480a68acf 0x29a2b2c565014d 0x151428540a78ad6) (w 0x14fe2a2853e8a17 0x10ea2a0c5450a81 0x15143a2443b8a8a 0x12e62a284b88ad7))) (q (q (w 0x1432284c5450a11 0x151425a450d8a8a 0x12ee2a284ba896b 0x1d0a259c5450965) (w 0x15143a047438a8a 0x1d062ee87848a8b 0x2dba3a2c7351001 0x10b450347858956)) (q (w 0x3e625480f89003 0x2b324e5c07f1395 0xf746ab4a078956 0x10e0218d08959b) (w 0x5320a2c1451b41 0x1b4c11e414d8da6 0xc760bd831c847b 0x15b2002c0050bd9))))))) (q (q (q (q (q (q (w 0x19da2f6c4b10322 0x2dbe046841d0ca2 0x158c2b6815d0326 0x2ea629987209747) (w 0x21825d5c4fd16ed 0x35344104bc385e6 0x11da5e2c4af0956 0xbfc3ee4bc79496)) (q (w 0x2f0c45a898b1232 0x140a5e7c9211042 0x10f423a84d90a8e 0x104c208840f0902) (w 0x22d45e280d90d5a 0x1db45e34c079786 0x24225e3c39d0896 0x3645ea8bc7180e))) (q (q (w 0x2f0c45a8bc5179e 0x24625e3c9210d5a 0x139c696839d11fa 0x1e403b80750d42) (w 0x23f61e983d1079a 0x1c845bb8b9f0a5d 0x1cb42c08a6d0c4a 0x2f0c209840f1232)) (q (w 0x2f1c48289210dae 0x241447e86ad0cba 0x2dda32ec921178e 0x1db41e3853906fe) (w 0x139c696839d0926 0xa2c144878700b6 0x1dc03a88fd0cba 0xf4c1e883cd00f2)))) (q (q (q (w 0x241407a88211242 0x16e5e188b5178e 0x208402d84a91af9 0x22d45e3890501ea) (w 0x3e450d405b9786 0x31843188d2d0386 0x246427388210742 0x1d422c80f513c2)) (q (w 0xf441e6807900ee 0x3e65e188b507a6 0x2f541e3c5410a05 0x139e35680d9044a) (w 0xf1e5ea83c708e9 0x35441481e70169 0x139c41083c701b6 0x112c24c89ab02ce))) (q (q (w 0x2f1438386ad073a 0x22d402d80f9120a 0x346435341e79786 0xa242c18d4d0f0a) (w 0x35406c86611042 0x22d4209841101b6 0x3e448286ad1786 0xf1e0f3890900b6)) (q (w 0x35342818d1908e9 0x2082273c4130822 0x2f14273865d8592 0x22d435680f9120a) (w 0x79c48483c71786 0x2bcc43f405b80b6 0x22d42ec85cf1242 0x174402d40f99786))))) (q (q (q (q (w 0x1c4a02dc86101f2 0xbb445a889b060e 0x2184209841505e6 0x14bc25c841a81f3) (w 0x18545bb844d0a72 0x2a7c39087030c4a 0x1b5c396858112a2 0x42407c89210bb2)) (q (w 0xbcc45a80f5120a 0x79e48c805b10c2 0xf1e208840f15d1 0x12b220acb211211) (w 0x139e4ca84770a7e 0x1c14640853f0a05 0x139c1b2858b0c02 0x36420a843d0d02))) (q (q (w 0x24442e683c7120a 0x79c41086ad11e6 0x17642c087210fb2 0x248448c872d0dae) (w 0x16c478886101f2 0x79e0c08b3a80b7 0xbcc45a805b0a66 0x1b5c2ec85810e42)) (q (w 0x3e449089190e5a 0x2cf41f0405b90c2 0x172c48480f98826 0x10562198678878f) (w 0x139e2098411167d 0x1c8207cc5cb01f1 0x187c333841b0d2e 0x174628185630866)))) (q (q (q (w 0x1db648484e700b5 0x24645b3838107dd 0x17142e585c711e2 0x1d46be89050eda) (w 0xf441e6807900ee 0xfbe02d886107a6 0x21840f382f31169 0x79c2828baa83cf)) (q (w 0x129c24f8b248edb 0x2f0c45a81e707de 0x2d9c5828bc09137 0x1dc03a89050b92) (w 0xf4c1e883cd00f2 0x23c402d8bc3116a 0x2cd444d85630866 0x6522e4c1e71232))) (q (q (w 0x1724225847501b2 0x10cc041849502b2 0x1ab42b38563014a 0x2f0c1f7805b10c2) (w 0x79c59a89191136 0x1e1430a87048b93 0x172c5b24785940e 0x2f841b2878511e2)) (q (w 0x16c43086ad0896 0x14b459a89191136 0x2c140f383ef0b92 0xfbc2e485331242) (w 0x16e0f38bc3116a 0x172635c853316f9 0x140c3b68b051242 0xfbc48c8b3500b6)))))) (q (q (q (q (q (w 0x16e5e188b503ce 0x2962b380a50ac5 0x27d20f3c39d07b5 0x13ec3c38b770512) (w 0x11c406d80d50a02 0xe8450f43ef88ee 0x73432b45bf8b7e 0xfbe1b283ee8edb)) (q (w 0x1f543c3cb2d1241 0x139a07cc0f900b6 0x27c443f44e78b9a 0x121c59680ed1242) (w 0x3e448884e789ce 0x242441088f1073e 0x104424f84ad0956 0x3e648c805b0826))) (q (q (w 0xebc21e83ef1241 0x10442078481165a 0x2184359805b0826 0x21fe21c880287df) (w 0x226e07c85cd07dd 0x23ce21785010ac5 0x1e1a47ec44b1759 0x23f427d8b7716fa)) (q (w 0x1d444d8d2d0bae 0xf441e6807900ee 0x1acc02d88f307a6 0x244407c891910c2) (w 0x1c9c3c3407591e2 0x2ddc13885fb10c6 0x10cc2b180a709f6 0x3e447980750b7a)))) (q (q (q (w 0x2b7203ac05b1232 0x1e62e380778ae2 0x2cb203ac91100ea 0x13ec5bb43cd80b6) (w 0xe042ed8563148e 0x246407c88f30866 0x11d21e8c0750d5e 0xf4e22684fb0542)) (q (w 0x2df42ec86b9078d 0xf3449083d316ee 0x3e403a86af11e6 0x1d61e888f11232) (w 0x218207cc1cd1919 0x326c3a0407580ea 0x2cb4490852f033e 0xb1416488b51042))) (q (q (w 0x323402d8075057a 0x1abc2ee8861039a 0x13242688470833f 0x67e0cf8918878f) (w 0x14dc03b889d0d7d 0x244421983cd1242 0x1de48c8075033e 0x1dc478807907dd)) (q (w 0x1de484819f1222 0x122441084e711e1 0x242403b84ad0956 0x244402d84130822) (w 0x1de48c8075033e 0x1dc29983cd1241 0x292c1e0407780ea 0x12ac296839d0fee))))) (q (q (q (q (w 0x7bc2dd40798866 0x14c45bb41ef8cee 0x7bc32885fb011a 0x345c1e083c906f6) (w 0x7be21984ab00ea 0x5745bb85010ad9 0x18c1dd808d078e 0x1a9a1ddc4ab00ea)) (q (w 0x132426889e30536 0xeec1e58a4b09a6 0x1d42bd86510b62 0x7bc21984ab0d66) (w 0xeec52583ca8537 0x19dc44e82650a62 0x12ac35980750536 0x1e1a0f7c1ef0866))) (q (q (w 0x17ec33b889d0a6e 0x2464478843303de 0x1dc2e285cd0b8e 0x1d40cf891100b6) (w 0xe84493407590c2 0x246203bc44b13ea 0x1d41e689210e66 0x104c207896480eb)) (q (w 0x16e02d891d00ea 0xe743fb84cb1495 0x128434689bd0bae 0x67e29b872680eb) (w 0x7be21a8193014d 0x197214dc2c510c1 0x218402d890501ea 0x23202dc29b116a)))) (q (q (q (w 0x7344ec429b831a 0x204407a883a8777 0x1a0c156837c878f 0x1b6c36c8b4c879b) (w 0x11e4069801a87a3 0x1b6c64d869d0d52 0x1be42cf401b8db2 0x326c34d86a903ea)) (q (w 0x3720fac6d90db6 0x73400b84790036 0x18ac30f86f70c6a 0x7d4610859d14aa) (w 0x326c34e869b0d52 0x198200dc6d90db6 0x2c0400b8019001e 0x29e40e38d3c83eb))) (q (q (w 0xf4e179869b0036 0x6c1e98bbf1259 0x177443743d38d36 0x1aa434d8b170b32) (w 0x7341e9c3d30db6 0x144c612885487df 0x165c2ee8728881f 0x1aa400b80191436)) (q (w 0xf4c36d86d90d36 0x7944a0441187a2 0x9cc5408c208827 0x21bc1e8869b0bba) (w 0xf461f784110dea 0x260a1f7c42f0ad9 0x16c4cd441180b6 0xc8e02d8322886b)))))))) (q (q (q (q (q (q (q (w 0x2a22248c05b0921 0x16c0dc44d180b6 0x134e02d87528373 0x1d8a273c05b0f29) (w 0x16c03d463580b6 0x197602d876480f7 0x1d62330c05b0ed1 0x16c3cc46f780b6)) (q (w 0x1d4e02d87a68e53 0x1d2a3aac05b0ea9 0x16c1eb474b80b6 0x1d6602d89be87af) (w 0xc523b1c05b1635 0x16c190431580b6 0x1d9602d8ba48643 0x2fd23b4c05b174d))) (q (q (w 0x16c62f478780b6 0x1e6602d89128f2b 0x2f7a3d3c05b16f5 0x16c02047f780b6) (w 0x208602d8d528083 0x259a430c05b18a1 0x16c6b0489b80b6 0x23c602d8b28916b)) (q (w 0x3772482c05b17e1 0x16c6e5490980b6 0x1f7e02d87de9223 0x25ca12fc05b04bd) (w 0x16c6e6491380b6 0x247602d8dda9233 0x12490c05b161d 0x16c11a400580b6)))) (q (q (q (w 0x249e02d8b18846b 0xc6a421c05b1085 0x16c650431b80b6 0x50602d81409283) (w 0x32f218ec05b0639 0x16c556496580b6 0x16e02d893692cf 0x6c0e681c710c9)) (q (w 0x19d200dca7907a6 0x216249bc081010a 0x6c1e98973839a 0x25fc269401b87a2) (w 0xf4e3c584e687a3 0x112c0f3498386ee 0x17643fc41e78bae 0x1262fd80488ff3))) (q (q (w 0x266e09180c90271 0xe741ed85bd00f1 0x233a03cc44b0bae 0x31221edc44d09f6) (w 0x2dba467c6af191a 0x26f639f8193031a 0x26fe27e850503e9 0x27661fc85e507ad)) (q (w 0x104a323c7b90c8d 0x188441f44138b9e 0x227433b49f18c26 0x1c7e29b871f13eb) (w 0x2094258818f014d 0x227404687fb1b26 0x18c0fd4a078866 0x1ae42998724943f))))) (q (q (q (q (w 0x10562f0841494f3 0x8d2540c96d113d 0xc046068343012e 0x2df441f423584f6) (w 0x2ab621c86749513 0x29a56ec2f3125d 0x18543384af38872 0x10e4046883f0c9e)) (q (w 0x10cc1e44b05885e 0x2c5e3058a36961f 0x2d4258cc6251a51 0x14b42b14b1b8036) (w 0x2c9668188649643 0x232594c3090eb1 0x19d2596c18d0326 0x12942b147eb8fd6))) (q (q (w 0x2cee2998492966b 0xbc445c87f10469 0xaf4175889f1106 0x2cfe1648824967b) (w 0x24ba5a6c305176d 0x244a59ecb3d05ee 0x12125b2c123024a 0x1b2c3ca8b6781de)) (q (w 0x162c3768c390cfa 0xe542e385710c16 0x6d41b7858e96df 0x220c5bc8b3e96ef) (w 0x2e7e2c289e096f7 0x22e45d2c9ef15b9 0x220c5bd8931173e 0x24a44968b3d108e)))) (q (q (q (w 0x2cf45d2884696f7 0xaf45bd4b9f9252 0x2e9658f889e96f7 0x10c44984ba785da) (w 0x2eae42386e913de 0xc044f9825d1211 0x227c0bc802b04f6 0x29a4f9c8d105da)) (q (w 0x125441f811507fe 0x129c29984cb16fa 0x26246814bad8d72 0x24b45d6850b176f) (w 0x4244f089311106 0x162c1b488208a17 0x24bc30581a11886 0x15c43f888d1176e))) (q (q (w 0x4542b34bad8b8e 0x2eb42538533092a 0x20c59e88470a16 0x24a415e8883074a) (w 0x249408489e11262 0x27cc497450b96f6 0x211c28588251756 0xaf44418929167a)) (q (w 0x27ce56e88b88a17 0xb945404b7b8a16 0x2cf44238b7b0c16 0x142e494850b1172) (w 0x9c23d0c7a10d0d 0x1962138c5e104e6 0x196612382451af2 0x24ba512c5e11449)))))) (q (q (q (q (q (w 0x2e7c45c89ef174e 0x20944948b3d108e 0x350a540c9310592 0x267445c4b7b830e) (w 0x2094496825904e6 0xaf44414b9f8592 0x12944928ae7174f 0xbb42978563113e)) (q (w 0x10cc20a8b190e06 0x2e7c496850b11ea 0xb244128b3d1b26 0xabc4414bab9502) (w 0x7ec02782bd021e 0x28dc2d681b103ae 0x19e433b86010c7a 0x142c47a85e10ae2))) (q (q (w 0x24a42e38343173e 0x20945d58187125a 0x199c39342af8592 0x153426c85130e0a) (w 0xbfc157841f0a9e 0xa945d581870686 0x24b459e8d930d5a 0x2a0438382c9104a)) (q (w 0xabc16288b8855f 0x1d1414d80a6855f 0xa6e219853303de 0x142e0c68535014d) (w 0x2a0627e8505107d 0x1f72544c5051511 0x227c67889311b12 0x24b456e88b905da)))) (q (q (q (w 0x2c1256ec92f055e 0x1f64297871f113a 0x175436b87dd0ff2 0xbb45d288b88e3f) (w 0x24bc38f893105e6 0x2b7656e892d055e 0x22e44f0871f1261 0x24bc157892d05e6)) (q (w 0x25dc45c471f95ba 0x24b43ee82ff05e6 0x1c7e38f892f055e 0x1c7c49889e113e5) (w 0xd340cf471f95ba 0x27b4423419f883a 0xb9444f86cd1252 0x2cfa1a6c71f167a))) (q (q (w 0x169c49886e91b26 0x211c38f834d1172 0x2e2c48f434d967a 0x1c7e2c087d500fa) (w 0x1b843ec865b1059 0x144438f8613107e 0x20b61a683a10d62 0x254449786b1110d)) (q (w 0x20b41cf4887869a 0x16046c98cd91172 0x2cf444389310faa 0x73420389f112a2) (w 0x1fe2416c34d0d62 0x20b459f48878a5e 0x2546186898a905b 0xb2415e88251106))))) (q (q (q (q (w 0x19da4f6c2c51172 0x129414d49f38872 0xa9c37484308537 0xbb4573889e95bb) (w 0x24c459e8add125e 0x2cfc16288b913da 0x13f42998a8895bb 0xee425d4a898d72)) (q (w 0x2b7c19c816518b2 0x1a8428486550992 0xb242cd8ba114da 0x2a240e685dd177e) (w 0x187c00d8a3d05da 0x1ae415382c5069a 0x27b44988add124a 0x1ca448c8c8a8773))) (q (q (w 0x23c37b89650d96 0x285c0d08bb91822 0x234411a889f0dc6 0x249435c84bb8fe2) (w 0x211c4f6893115ba 0x24bc16288b9167a 0x13744104a178772 0x14f450b44dd89da)) (q (w 0x27b44988add124a 0x1c9419984ba8a7b 0x1fc411a889f0dc6 0xb1445c8b3d108e) (w 0x24c456e89250d72 0x14f41dc892f13da 0x129c21888248977 0x166229ec92f054e)))) (q (q (q (w 0x114422989f10012 0x28e2229c6b10d42 0x100e4f8883f0806 0x100c66c8655140d) (w 0x10cc053856302b2 0x114c24984970106 0x14f435c853316fa 0x24941dc84bb069a)) (q (w 0x24c416288b915ba 0x177459e882d13da 0xff4337434d869a 0xd345d343b98b2e) (w 0x100e432834d925a 0x19d2070c5cb01c1 0x140c3824453913a 0x1d4c68544bb8d56))) (q (q (w 0x20b60d989128a7b 0x110422180d108ba 0x1f8a4f6c45f08ca 0x1ca24f8c5d503ca) (w 0x117c3ab84e309ea 0x1a042ba80250196 0x162c61b859116fe 0x20b2503c5cd06d6)) (q (w 0xf2a416c60d0c0a 0x1ef250bc5e10866 0x28b40a882411462 0x35d45598a7f0b56) (w 0x28c61ca857106d6 0x2dc251cccab0215 0x30445fb891907b2 0x97440686f711da))))))) (q (q (q (q (q (q (w 0x5e41a48b5b0342 0x256c44882c91066 0x2036175885305da 0x22b2476c97d1065) (w 0xb2446388ed101a 0x13ec138480d9122 0x2032456c43304e3 0xe3a406c2bd058a)) (q (w 0x3544da84790956 0x23b6359800b002a 0x256e37786c91399 0x179e2f385e501c1) (w 0x279a544c6c90dda 0x177450149e78bbe 0x2036406887295bb 0x245e352828b122d))) (q (q (w 0x24aa56fc3a10b71 0x10bc1c64b058c46 0x2cf639f89c4871b 0x191a59fc51b1a1d) (w 0x1b3c24083990f1a 0x146c50687130cfa 0xed41fa87928733 0x16ec2e28399182e)) (q (w 0x151c0eb863d0726 0x19f424085a90846 0x3c451482b10482 0x33ec38986cf12be) (w 0x28343688d2508fa 0x40ef43998a36 0x1df41fa83b500aa 0x1ec48787f70eb6)))) (q (q (q (w 0x17142a383990c6a 0xe4c2d485bb0846 0xac424081d70482 0x19f436886cf0c7a) (w 0x28343898a2901e2 0x11f46928cfb12be 0x2c6a000cbd10a36 0xbcc44941df8e76)) (q (w 0xb2440c439985da 0xba442c4423858a 0x215a323c3990903 0xc3418b86470732) (w 0xaac24146478002 0xf9c1f242ab8d0a 0x1b3e1d085d314aa 0x3472389c4d9185d))) (q (q (w 0xb94455475b8c8e 0x418b830d118a 0x63ad8c470c8e 0x26a2323c4330cdd) (w 0x15b23adc4ad0a06 0x15a23c9c4ab0866 0x10cc25b47f78a86 0x2782487c5690ace)) (q (w 0x2b7a514c6ab0d52 0x171431e85a50bae 0x96c26945a583ae 0x208c53c4adf84ba) (w 0x208c12a8b3896e3 0x1c843928b8b908a 0xbe25d2c689173f 0x2e2c2b34bab842a))))) (q (q (q (q (w 0x129c53c8721014a 0x6c4f04b8b8d72 0x10ae07a84590856 0x2325d6c44f06c1) (w 0xeba5dbc18f0316 0x2cea5dfc3f707e6 0x2cee24f844b0d72 0x21aa5e0c4c90a7d)) (q (w 0x339a5e1c86f0bba 0x71c4394bc586d2 0x19fc16c4bc790ca 0x19ec16b42d385a6) (w 0x12c458746838d06 0x1d4c6044b0f80ca 0x2f464f78870979f 0x33823bfc77f0e51))) (q (q (w 0x13f42b44bdf86ca 0x17845874bf18a5e 0x29c28184b6961f 0x57c26b4bf58ad2) (w 0xe4571847482bf 0x3fc24f89b895c7 0x272e21b89ca980f 0xf2e1e584a10269)) (q (w 0x123c5e0850308ad 0x5435e81a70b86 0x1c840b483190356 0x176424d864b0f92) (w 0x5638186d907d2 0x29320d3c5030835 0x113420d41ab89fe 0x212a20dc4ff0db6)))) (q (q (q (w 0x1ccc53c44578d52 0x1af615e88348937 0x226a3e4c57f13cd 0x2d342a783030136) (w 0x70e0e18b929097 0x1ce4526c4330ac5 0x144c28d85030956 0x15fc15088ca969b)) (q (w 0x11e2465c6b3001a 0x232c46f89710b2a 0x1a9c2818b410976 0x165614286b30d76) (w 0x213a465c2ef1071 0x236c64d4971947a 0x177434b844d171e 0x16bc12081dc91b7))) (q (q (w 0x8ec1a04a3d8b56 0x1ccc35f423b8486 0x2e3e24f8be08d7f 0x15a211dc23b0c91) (w 0x2e4e39a8745165a 0x1052147c28f1809 0x175433b4bc18e7e 0x115e00d84569813)) (q (w 0x2b0641a83bb1581 0xeee35883bb080d 0x1c525c2c27f1709 0x2734295471585ca) (w 0x29f45dc81810612 0x11640e38977136e 0x285a3aac7550f5a 0x348403287550962)))))) (q (q (q (q (q (w 0xfdc1b283d70b12 0x2fdc3798ab50d92 0xf1c27b89a7109e 0x20f43e582c51076) (w 0x139a3aac6bd106e 0x20d23d6c6c90d96 0xf4c1bc47558eaa 0x21245bc881086f3)) (q (w 0x1af441b849f095a 0x27365bc8848934f 0x1c9c4058533073d 0x202e39985810baa) (w 0x16044798cd915f5 0x1ae4299873316fa 0x303e27d8afa981b 0x16043954c178a02))) (q (q (w 0x306e62388529833 0x20d260ec51307c1 0x23644274c1f8592 0x1dc06187b50352) (w 0x1ae426b8be30106 0x307c1d284b90a72 0x11341c586af0d7a 0x1cdc39240778dc2)) (q (w 0x2a0c57382ff1076 0x20e4061c6bd106e 0x15fc3c88279103a 0x6a63578c1f1022) (w 0x4bc41c827b0185 0x113429784d70352 0x278c24f88490dc2 0x20dc60f88110d5e)))) (q (q (q (w 0x10c442840c38d7a 0x269c39b883b1682 0x278c03b80c30bb2 0x1abc35e8c1f1022) (w 0x1441e840778716 0x12140868a2d088e 0x300c0ec81db17e6 0x172c42480ed072a)) (q (w 0x20f43e585d90d72 0x302a061c6bd106e 0x2f4424851301da 0x15fc04187b517ce) (w 0x307c40883a50742 0x6a622686bd106e 0x2fc3da82891069 0x11bc06181a90d4e))) (q (q (w 0x20443708077018e 0xe2c1b286af183e 0x2a0c41b4077889a 0x14424840c38d7a) (w 0xb7451683b10336 0x135c24e811f0726 0x38c2d282410a26 0xacc64c870f0e22)) (q (w 0x30c42486d3107a 0x66e35e8837062e 0x9e434f88971072 0xe842e989448353) (w 0x144c424849d0106 0x288c4e080c301c6 0x1b1c1d2827b062e 0x1af441b8c1f1022))))) (q (q (q (q (w 0x1bb44ec870c84f3 0x4bc47185130dde 0x20e45b486a70afe 0x162441e86c704f2) (w 0x214c0d484bd0d5e 0xd941c5844d00ee 0x66a0d4cc1f1022 0x6c177883904f6)) (q (w 0x1af441b81a910a2 0x11341b28c1f1022 0x28720cdc07710a6 0xb5c08f87a90916) (w 0x2124369844d074a 0x20dc13d83170186 0x232c60f88110d7a 0x6a60cd807710a6))) (q (q (w 0x14b444089b111c5 0xe9460d844d093e 0x20ea13cc6bd183e 0x8d441a82dd858a) (w 0x214435e88370f96 0x122c13c88388917 0x13635e8851009a 0x20ec13cc2e51069)) (q (w 0x266418b830d1072 0x175c03e8849073e 0x66c0d4884f009a 0xe9464d807710a6) (w 0x1af441b8c1f1022 0x167c03e8636809b 0x20ea03bc3a10b3a 0x1af441b827912a2)))) (q (q (q (w 0x213a0cdcc1f1022 0xa4c35341a98c42 0xa1c46f42798afe 0x1b8c35c8279106a) (w 0x20ea245c6af08f2 0x2de45a08737035a 0x35406d87b50062 0x1af441b8c1f1022)) (q (w 0x212425c88350d5e 0xe9423884790916 0x167a0d6c6af183e 0x2bec41a80090352) (w 0x6b4350844f089a 0x134357819b10a6 0x20ec39b8b788013 0x6a454b8ae70776))) (q (q (w 0x66e2c486bd106e 0xa2460182110f65 0x4c43da8077010e 0x2f42d980db0386) (w 0x1134370852f08f2 0x2a545c7884915f6 0x214400488390d9a 0x1af441b8c1f1022)) (q (w 0x21240cd804d0d5e 0x307c4088a95171e 0x2144366804d0d5e 0x20d44b880091072) (w 0x2f654b885080ef 0x2c7c0cdc2f31075 0x21245c78835017a 0x1dc42983170186))))))))) (q (q (q (q (q (q (q (q (w 0x134004883904f6 0x20dc60f88110d5e 0x25f441d40098d7a 0x13635e883705e6) (w 0xebc02985a90735 0x17346a38b07076a 0x13441a40778482 0x1364658c1f1022)) (q (w 0x30e35e8951106d 0x2a0c24181530a51 0x1d4c42487ab01da 0x162c1b28369171e) (w 0x19fc33d867d0d96 0x20f43a38a350dda 0x2044004884d0b9a 0x214435e8837183e))) (q (q (w 0x6a641a86b3009a 0x6b602880530921 0x2cb408581110466 0x70e39f856d02d6) (w 0x5e45fb8b630eb1 0x70c41d898b0612 0xff40cb80c70f46 0x2e3c4da847511fa)) (q (w 0x20f43e5844b093e 0x20dc60f8811074a 0x180c41a86b30d7a 0x21340d4884f0c12) (w 0x6a602688510012 0x214a0e1cdd51071 0xb742c282118862 0x1af441b8c1f1022)))) (q (q (q (w 0x134428884f106a 0x2f20d4c1a91092 0xb9441c40bd809a 0x6a405ec0bd05bb) (w 0x1bac30487288737 0x1dc5ba43bb969e 0x211a03bc9c11932 0x5ac3c943fd8eaa)) (q (w 0x3d44f0448b8686 0x167e1fe88508a53 0x1af441b87cb0469 0x226a026c04d10a2) (w 0x13446545a598c6 0x9c01181108b53 0x147c0aa402386ee 0x1d62074c0e91b3e))) (q (q (w 0xc2c15941558c7e 0x17a62f585e88a3f 0x21041edc4ab07b5 0x1d5442384fb0012) (w 0x17ae1f485a910a2 0x213c2c483811581 0x6044a383d68f23 0x136437786f30d92)) (q (w 0x20f43c888410012 0xfa42c485a910a2 0x1dd23c8c5eb097a 0x211c3c887b38c02) (w 0x16a442885eb0eaa 0x263418682108bd7 0x1af441b8c1f1022 0x213a108c5a910a2))))) (q (q (q (q (w 0x8442808afb0c26 0x140457d8a450bd6 0xe0435782110bd6 0x172639985c88bd7) (w 0x11cc42480c71205 0x20dc2f5817904c6 0x84425588110d7a 0x307c1e388470702)) (q (w 0x127c23a43c7867a 0x273445145eb8896 0x1b8c3998a790f23 0x213c17f830d10a6) (w 0x20441e388411316 0x1af441b8211183e 0x2042108c04d1072 0x228c5bc83c78592))) (q (q (w 0x1ed635e88370e66 0x30c40ecc1f1021 0xbfc4c583c68187 0x30c429884f0f6a) (w 0xc244ad40c3906a 0x29f44bb8947078f 0x1f2c06184f10302 0x214435e8837107a)) (q (w 0x18241e340c38b52 0x6043ba89770692 0x4d45878810878f 0x214c39988a30862) (w 0x214442782ff061a 0x1ed635e88370b52 0xf1c3da898b1039 0x20dc108884d107a)))) (q (q (q (w 0x16a442887cb0d7a 0xf1e42480c31082 0x1ccc2898aa310a5 0xd0c0b587930aca) (w 0x13c421984ab09b2 0x1ed62d48851109e 0x20d404782c90329 0x158c0ae87470eb2)) (q (w 0xc2442987330f26 0x10cc3da830d0616 0x13c427c84e50956 0x213c19e83c709b2) (w 0x8442d48851107a 0x21043e586bd106e 0x11c2061c8490186 0x6a44208a4b0956))) (q (q (w 0x214c57d80010a02 0x1a7437286e30dce 0x1af441b80c30d16 0xff4424804d1072) (w 0x167a061c5a910a2 0x303c2b141a98b52 0x1ccc29985c911e6 0xff62508433078f)) (q (w 0xd241f9809b124d 0x13c40c0854f0de6 0x20f442783a507fa 0x1d1c5fb81a90186) (w 0xff62d488510422 0x126c27885a514f9 0x167e17f830b0612 0x303429980831355)))))) (q (q (q (q (q (w 0x21042cf8977093e 0x20e437186b907fa 0x30c3e5884f009a 0x20dc2d488510352) (w 0x5bc3ac404d8d7a 0xd0c62d84f9012e 0x1b1c4dd8aaf15fa 0x1d1c0268853061a)) (q (w 0x20dc41e87cb17ee 0x8442d488510d7a 0x15b438c8564809b 0xe0c06d8476812f) (w 0xc940e140c38d66 0x20dc026883b05fe 0xfcc1eb41a98d7a 0x2a543ba854f0d92))) (q (q (w 0x20f42c4817b09e2 0x12ac257881117f2 0x13438a883a8387 0x12ac41a81c309e2) (w 0x70c17988508387 0x70e41a804d1076 0x20d402680bd1075 0x20ec39f88ac817b)) (q (w 0x213c0e180bd009a 0x214465186748423 0x14b457d87850c9e 0x2f842b18b2d06f6) (w 0x214c20e82110f26 0x1acc22583c70a16 0x20ec39f81c3106a 0x213c05e8433009a)))) (q (q (q (w 0x20ec39f8a248423 0xff64278433009a 0xff42a1898f13c5 0x158c0b5818d165a) (w 0x20ec39f86b30f26 0x21240768433009a 0x9c442786bd106e 0x1cfc0e188350422)) (q (w 0x2f4219804d1076 0xb1c40840bd909e 0x20d4026883b017a 0x134163883a817b) (w 0x14dc20e8c968387 0x13ec5578afb10a6 0xbcc42884d90a02 0x13441d873f106a))) (q (q (w 0x184c20e8b868423 0x15b4004818d165a 0x1cfc05e88410422 0x196a004c04d1076) (w 0x21242a185f516f2 0xfa432788fd0cea 0x1af441b884107be 0xe6c026883b083a)) (q (w 0x1acc0c68b2d0aae 0x2104026883b0e7e 0x228a0c6c1c31022 0x21245bc81a98352) (w 0x2abc42983c70dbe 0x140427d885115f6 0x6342b684d90a06 0x20ec39f88410012))))) (q (q (q (q (w 0x2f40e18811009a 0x2635e8837106a 0x170c429831705b9 0x13441d86bd106e) (w 0xe5415a81d70736 0x20dc4af84870556 0x144c026883b0d7a 0x122442480ed1092)) (q (w 0x2104004849f0aa2 0x20d405e81c31022 0x66a004c6bd106e 0x288c16e418d809a) (w 0x20dc5c988530337 0x846026883b0d7a 0x214c36f89a70351 0x2410884d9155e))) (q (q (w 0x214435e883701da 0x13441d873f031a 0x70c408849f1092 0x6a605e8841106a) (w 0x20ec0e1cc170735 0x2abc4294211809a 0x158c59684d90e8a 0x2410881a9014e)) (q (w 0x20ec39f818d10a2 0x20d405e8841009a 0x1b7c40187908013 0x210435e88370b92) (w 0x6a6026883b0e7e 0x20ec42980ed0335 0x66e35e8837009a 0x112c24f8a1d05b9)))) (q (q (q (w 0x20ec429819b1092 0x20dc60f8811009a 0x307c40881a90d7a 0x2421c8835017a) (w 0x20d4026883b0386 0x2642780bd1082 0x20d402682e51075 0x1b3454a8008809b)) (q (w 0x2142004c04d1072 0x2641a8009031a 0x1b4c16b8b231381 0x3a2026c27b062e) (w 0x214205ec173063e 0x24423818d0eaa 0x112c25c4009906a 0x5ce39c88c281d3))) (q (q (w 0x12720c6c6d31289 0x1b4c0fe419b9362 0x11e407484728353 0x2154000886681d3) (w 0x249400088828387 0x8460df87c883fb 0x1b6436d8a4b08f1 0x2162138c6ab0d3a)) (q (w 0x2f403b42ab8542 0x22cc23c881906ca 0x22ec547844b044a 0x1de45787db0002) (w 0x1dc05ec2bd10ed 0x1aac4618b330e72 0x1bfc42c83990556 0x1a540268cc680ef))))))) (q (q (q (q (q (q (w 0x201a112c44b0116 0xe2c11282890516 0x445d844b08f2 0x2ccc39c82bd10ee) (w 0x2792112c6ab1186 0x6a4463873d0d72 0x5cc4ee856a8353 0x164c0d488770d76)) (q (w 0x15fc5af846f08d6 0xa7440c87e90c76 0x36406a80db1326 0x1aac1cc8225018e) (w 0x216437e86f50dfe 0x166203bc077117e 0x1c1448d857d13be 0x10ea0b9c01b0d56))) (q (q (w 0x25cc0b941a99996 0x1c120b9ca150dfe 0x6c357817300ee 0x1dbc0794173942a) (w 0x896219838c81e7 0xa7622084e308bd 0x1b4c16b820316c9 0xb7624f8a1c8557)) (q (w 0x175454f80890ce1 0x2263ec85d90b02 0x1604338841d14d9 0x221218fc7d90bb2) (w 0x27b21c6c6bb0d72 0x18142e6836b16d6 0x8fc0ee439b8c1a 0xf1e10f8348847f)))) (q (q (q (w 0x15c42e6858b0b1e 0x90e1218d5e87fb 0xf821fec18107f9 0x1ec235c48502a2) (w 0x28f4021877d088e 0xe542d58241008a 0x9f422385e880f7 0x2584430865d0e9a)) (q (w 0x904552804500f6 0x1972239c3950b56 0x28f20bac1750312 0x54c185854d074e) (w 0x122625f854c8313 0x1922212cc63084a 0x2c2a271c7b90ec6 0x13041d38687033a))) (q (q (w 0x6242a5854d0986 0x6262e685710a32 0x1a1c585819d1479 0x152c2a684c1074e) (w 0x1ef43858709061a 0x114271877b0312 0x173421283d50ae2 0xf561fe83430313)) (q (w 0x6760ce827d03b9 0x16aa212c4890a9d 0x367443a4489874e 0x138e16188128983) (w 0xf542a6870b0a55 0x2c2c53f85ad074e 0x1bdc3d8818107fa 0x11453e825d04b6))))) (q (q (q (q (w 0x4da1eac5710b9a 0x16ac2f480b3016e 0xc34295854d074e 0x8740ee897f08e6) (w 0x1d643028a370366 0x67437b87b106d2 0x1dec32e818107aa 0x29f412d825d09a6)) (q (w 0x1141fe835506de 0x122205bc5710b9a 0x17342b884250312 0x2cc2f487528313) (w 0x10c09b87790162 0x10e0d9821d03ba 0x18143a987b71265 0x2c2c2d58043146e))) (q (q (w 0x54c0a5854d074e 0x62405b8cf31772 0xdbc1b483550ae2 0x96c0c085cd07fa) (w 0x1304447404394fa 0x10e02189768163 0x1d4a059c5cd16ed 0x209a05bc6050c1a)) (q (w 0x25720c4c825093e 0x20cc35c85330e66 0x624417830d0896 0xbfc40a8825104e) (w 0xe9e186880c833b 0x22444f783070161 0x1a7424d40b1874e 0x14cc4d58493125a)))) (q (q (q (w 0x219a1eac4a70d72 0xbfc05883d50592 0x2c60418deb033a 0x67623a86b310e1) (w 0x3214171820b0ce9 0x14042a98b550266 0x3fc08580c7033a 0x26ac4dc852d01c6)) (q (w 0x69c44786c1051a 0x112c24f82150b12 0x31042fe89b88267 0x263c0ce41a78d26) (w 0x26ac4dc855501c6 0x4cc39c888f0d82 0x4ce24f81a70896 0x20c0998c1312ad))) (q (q (w 0x26e42fe85ea8267 0x22ac36085030d56 0x20c24f813310ea 0xe944f783071bb2) (w 0xe9c40682ff0086 0x127c4d5413384b2 0x1ccc36b8a78833b 0x14cc0ce892d1b26)) (q (w 0x20c10a81330d72 0x4ce17f8043074a 0x1b5c4508a8b1275 0xaf443341a78dc6) (w 0x82e10a893b0862 0x329410586250975 0x1c94391852f0c9a 0x10c449d420b8e66)))))) (q (q (q (q (q (w 0xc0443388a105da 0x69c10586bb071a 0x69e17f8043042a 0x24f44f783071b05) (w 0x4cc49c8925034e 0xe941a483430162 0x379c1a440b18086 0x71c51840b18162)) (q (w 0x4ce2b8804508b2 0x24bc39c82af10c9 0x10c2c489ef125a 0x24c46d98402834f) (w 0x21520d3c043034e 0x215c0d9879716de 0x1143058a5f12da 0x17342b885ab0c7a))) (q (q (w 0x23c422420b872a 0x75c42a807b06a2 0xabe1ca85ab0c7a 0xbfc2568a910e45) (w 0xabc5bc83431026 0x162c6c681b306ca 0x1b5c4fb8601146e 0x82c43885030d56)) (q (w 0x18f40598a7f0086 0x69c1ca85710b56 0x1ccc05885cd0266 0x10c1a183a710de) (w 0x19d42178b488417 0x140c35587390e0a 0x28dc58b860110e2 0x96412e807b0366)))) (q (q (q (w 0x216c105886f0692 0x18f40598a7f0086 0x69c1ca85710b56 0x82e05885cd0266) (w 0x1b6436d81f50549 0x10bc6b883518976 0x22321c6c63d0cea 0x35c21d3c20b057a)) (q (w 0x18041d3838d0e72 0x10c19e8a37162e 0x69c2b883950b56 0x96410580b10266) (w 0x1ea0d3c5cd0692 0x69c0d9821f1b1a 0x29fc2e6834904ba 0x2c62b880b10166))) (q (q (w 0x148c36883110e21 0x244430280b70c92 0x173402285ab146e 0xd5412d83950ae2) (w 0x10a43cd87a50f3a 0xf820d3c04306d2 0x1d7c05b8abf088a 0x18141b483550eba)) (q (w 0x11140758758871b 0x3ae1ca83e1090e 0x1ef43db8523016d 0x1540758ad10476) (w 0x28dc1d98605071a 0x15c42e680450b56 0xda41aa825b072a 0x69e4e881a706de))))) (q (q (q (q (w 0x25fc02a80e70909 0xf8202ac03f0ebe 0xe543b48055157e 0x8ee01f836906aa) (w 0x111c4bf80f109a5 0xe361ca83e1090e 0x25fc159830b09a5 0xe9e342844708fe)) (q (w 0xe9c2f483cd0909 0x16ac01f823b071a 0xd5453f807b072a 0x1e7201fc5cd0ae2) (w 0x10a40a98151195a 0xfc1d98911071a 0xe541aa836900f6 0x15c42e6804514fe))) (q (q (w 0x6d40d9821f0b16 0x15c42e6825b034e 0x11ac488403f8086 0xebc6a3860d0ed2) (w 0x173402285ab0b16 0x6cc02183950ae2 0x17342b885ab0482 0x17345168a7f072a)) (q (w 0x69e6a089d1072a 0x14c1d98099021d 0x21c424088568477 0xb7622582dc874f) (w 0x16e217ac2f50011 0x92e127820d0496 0x2bca123c2470e45 0x1c941988823176e)))) (q (q (q (w 0x221d9c68b0d12 0x141c54d42e785ce 0xff630a8cf687ab 0x22214c8450e49) (w 0x3d4409426d84da 0x215a235c865088b 0xbfc19282b304f6 0xe545cc8d7488e7)) (q (w 0x293c14a87e088ff 0xc622586e30062 0x22244c01b12a5 0x2c843c244c195aa) (w 0xc5c51545198866 0x1bbc438452384f6 0x15ae27688208aab 0x21cc37685330d96))) (q (q (w 0x27bc30581a10de6 0x216c3e788710012 0x38434083e08b27 0x10c44098b0f10be) (w 0x228c39181350c7a 0x1ba4299873310ce 0x1a2428982a7042a 0x33f22cfc86f0d16)) (q (w 0x6842d2c82109da 0x2fe443045a997f2 0x16e6397860f0c0e 0x1bca2c9c6e90b25) (w 0x182c0d08c430ad6 0x16e443286af10d6 0x2dc22b5c85b0f9e 0x215c26c8733014a)))))))) (q (q (q (q (q (q (w 0x25b43798873093e 0x182c2c989ef0d6a 0x1a2c10a86e90b12 0xecc66745938ad6) (w 0x1c842538655092e 0x14cc399881314f2 0x1abc4328bc701ea 0x1a24153859310d6)) (q (w 0x21642b5868f0d16 0x217c0a383e08767 0xd041a18b0f116a 0x1fe4392813505fe) (w 0x1a2c344885b0f9e 0x349c5ca8867087e 0x15ac4378bc70e66 0x164e43280f51026))) (q (q (w 0xbfc07888b50681 0x164c289859f145e 0x21945e38b951a4e 0x219c2b5885b0f9e) (w 0x204c25680968b27 0xd0c541843902d6 0x1c9204bc2ff1046 0x19fc39980970b3e)) (q (w 0x1bb4439885709b2 0x182c4f7896d0de6 0x219c2c986af10d6 0x15ac34586890766) (w 0x217a04bc86f10b2 0x29a1d9c86b0b9a 0x34d456f456b976e 0xadc158814304fe)))) (q (q (q (w 0x2f0c437892303ae 0x16243e783410686 0x290c018427f8742 0x1c5c24785b910ca) (w 0x1f3c3ea8c191016 0x175c04b885910b6 0xbfc43783a10dc6 0x2b64439886704fe)) (q (w 0x21643e7814110ae 0x2192018c10910b6 0xda41b58861171e 0x1b2c26c858b06ca) (w 0x173437686f30cf6 0x25c42d87cf0c16 0x9fe42c8c1110ce 0x21cc01884311025))) (q (q (w 0x854374885b15b2 0x9fc4358859054e 0x12fc45a403190be 0x2abc1a18b2f0c1e) (w 0x1b1c51a8aa31376 0x1364510427f861a 0x1c945c580e305fe 0x21bc2538733092a)) (q (w 0x2cec43280f51026 0x219c35c80830a66 0x215c13f88730dc6 0x216442d8031046a) (w 0x2fe42d240318f9e 0x68442d87cf0062 0x218c33c403190b2 0x12942998725014e))))) (q (q (q (q (w 0x21bc41087330866 0x1b1436586b91386 0x21cc300860b0c1e 0x1f3c55786f30aaa) (w 0x123e0d086e910b6 0x14cc2c9c7330ac5 0x21bc1318433178e 0x167e252860b10d6)) (q (w 0x21bc2c9c4330b25 0x167c51a88730a66 0x137424784d9094a 0x219c0d08031091e) (w 0xc642c885b0f9e 0x11ae25884ab08d5 0xd0c1a4830b1169 0x5bc0be8758891f))) (q (q (w 0x30443e7885b091e 0x273a26ec8590342 0x1804305886b1386 0x2e5426188650dda) (w 0x13e426e44c389b2 0x216c2d4846b0986 0x2c3a261c8590f9e 0x1c7c40984dd826a)) (q (w 0x1d4c247873311e2 0x183c365886b10de 0x155443986010c16 0x6842618aaf0de6) (w 0x16a423e80970dd2 0x30443e7885b0062 0x2b3c1be409790b2 0x130e1ca867b0cfa)))) (q (q (q (w 0x123c048c0990121 0x1bb46e0860f0eb2 0x172c1ca84c30dde 0x21cc37187331146) (w 0xc04186830b10ae 0x21bc60881a105fe 0xc42d4809710be 0x25e3e7885b10b2)) (q (w 0x2fdc48c83d90e51 0xd0412e8c110dee 0x51c0a1895e8133 0x68404b83430132) (w 0x216c3e788590062 0x25e29b80a68063 0x24920a1c1c90011 0xd8a0a3c82701ea))) (q (q (w 0x3d441541c98b06 0x3c00b835e87b3 0xd3c054448f8032 0x704004426b84d6) (w 0x155621985ec8383 0x1aa458d8d2f0911 0x2fc14b459f8c62 0x1f3c0a088568b4b)) (q (w 0x8ac02f414190e2 0x1b9c07b808d0676 0xe0c50d8897025e 0x2edc5e381fb1496) (w 0x216432885810b6e 0x12c450b8b0f0866 0x9a42f0806512aa 0x2b64439433b8412)))))) (q (q (q (q (q (w 0x50419d86770e66 0x17842198b0f026a 0x9a442c82a710b6 0x21c4018800910de) (w 0x16044f988228283 0x2b64439880b0e66 0xcee438885b0baa 0x16a60ed853d01c1)) (q (w 0x21ac53f857106d2 0x21bc42d83650e82 0x2efc02a8abe8b73 0x842c58941071a) (w 0x27442b881d903b6 0x107c3fd886b14fe 0x16e41d88a2d075e 0x216c3e787070e66))) (q (q (w 0x172c438886f04d2 0x2efc6b94021872a 0x28d45cd834318b6 0x84439830d0d8e) (w 0x1f3c2e583951512 0x864388bf710b6 0xc400482690675 0x21ca02ac871067a)) (q (w 0x50440985850d7e 0x21bc13480550866 0x21c419e80310012 0x84004405590ce) (w 0x86438833d0062 0x10542e385711965 0x21cc6b4873310d6 0xd9407a858510ca)))) (q (q (q (w 0x10cc0a083c11026 0x8442f85e108d6 0x21bc1348055026a 0x21c419e80310012) (w 0x8d442b402190ce 0x8643887cf0042 0x159202ac5dd1a71 0x23f42f5842f0226)) (q (w 0x190410085ee8283 0x1aac28386fa8403 0xe3616188548677 0x11ac4338a3110bd) (w 0x1f3c2b4856d0a66 0x2221d8c5c710e6 0x1ce43fc852f07fa 0xff433a40898dae))) (q (q (w 0x1c84391852f10c6 0x1c9a2b2c6d70e72 0xff417c852f0662 0x159434486fb0c4e) (w 0xcf41d88bb70caa 0x2c6c43580890e0e 0xec607a88130e72 0x28c443385331715)) (q (w 0x204c1d8843310be 0x1c1c19e87cf01ea 0x2c6c43585c70dae 0xaba1d8c0890e72) (w 0x217c409837d16f2 0x2e3c23584ad10ce 0xa41b281b30ba2 0x28dc2c580090a5e))))) (q (q (q (w 0x12ec300862707fa 0x216c1d888650d56 0x21ac2e385710dae 0x22604487391636) (w 0xabe43280f509c5 0x19640468bb7012d 0x10cc1e1867500c2 0x193439686d708d6)) (q (w 0x8a40d18cd680c3 0x1c8439385ff18fa 0x21ac289857d0c32 0x18442f8a311aea) (w 0x4d421f845f06ca 0x2c0c2e4864d10ce 0x136427e850507fa 0x3d440987cf0112))) (w 0x18639686d70e0e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,69825498636343),(2,145658135095417907623300921830533836619780),(3,14794586003383372529668),(4,1409068),(7,128657491853445),(8,418848510717370376),(9,68725584338964),(10,633902378470266642171799371878),(11,128657491853459),(12,128657491853475),(13,16980599013),(16,9298122882432360783927),(17,97926090784102505085403161),(21,454903697558937605),(22,552186244958834735082623836293),(23,574470677118448055489593131141),(24,864790092890693677),(28,9003002018649834406021),(30,9445818463007228428481),(31,255046176679795873351557554192),(32,25993897577256564964868112),(33,3800484196077745479725),(34,57181517660167),(35,905319193217540233),(36,77380144844453266335596646),(37,100067035111527),(38,75565981279710531260211255),(42,1112521614951227565),(43,1188989885118226436),(45,314474552489315170598563192838),(46,1031438677367636101),(47,7674638256168789745804),(48,5172640919435476288604583787929665),(58,596755713408875751636920082534),(59,1157564206750892096),(60,8892299034559366611040),(61,141574580437447696382658252322714494828548),(62,132506789388390),(65,13423403111),(66,1144045712696524903),(69,1139543212245663925),(70,11678236816),(72,468414498118836241),(76,309504959495724688157089972230),(82,9445732885817342435424),(83,9445732883617782431840),(86,47833453600787),(88,31133566426178101128306720),(89,454917443333496837),(90,729663412841750553),(91,14499631789826468495405),(92,3209958663101958225939),(94,105565263495222),(96,117658147291287),(97,7969952822025367494789),(111,116560313385109),(112,495452590436966473),(116,604181237950558181843465830497),(117,144296839291685566582711240661426665291782),(121,118477903409939807010488338),(122,5704785945),(123,959369535638675603),(124,9003096604688644874421),(129,819742003801809042),(130,963857191877664914),(131,963870386419859607),(140,8560081975006121369749),(147,9335011857087903858753),(148,8707894651364685938852),(151,986391133604241540),(153,31435871794170939535073345),(154,14362927207),(160,2721018984309948927507156583863121144278343776),(161,15369281580),(162,69822679621663),(163,963886878691082305),(164,837769045016584217),(166,69822948196383),(170,21103746035594396545697023082532831238),(175,75566055071195379098968215),(177,9445818464106941382849),(185,1139536614101876800),(186,14462684238689358585862),(191,53332622778385),(194,436889297707253777),(196,8006571527915635900440),(197,88521357598816),(198,74357498213433237096063031),(199,88520954880096),(200,106113677860960),(201,106113677795424),(205,609133602644441523650286543000),(206,9076798001594171441248),(207,77380661380312224085975136),(208,35737819275309),(211,31133566489232894897692717),(212,5192893617573557357046250717380705),(213,9335151500017132019908),(214,180759195041038193900940091401),(220,170159296342070068353503555246717845684228),(224,125905155678252),(225,963870387896049761),(227,116556756066369),(228,124804368728166),(229,1135006622973837436),(233,8707894651364685750405),(234,131953946157188),(238,1324087980348203042),(239,1139543212245614785),(240,11208515686),(241,11745419366),(242,12282290278),(243,999917329072070758),(244,100617059360870),(245,819750800901554279),(246,50583374045209),(247,77379443782593027605930080),(248,9297978736455878959163),(250,9335106463470297022591),(254,7896161326732772384852),(256,36876222476907902646214701),(257,571991241496305699),(259,102815948365926),(260,1085496715363328102),(261,54405462366841195930689568),(264,125908377215139),(267,1148550411298848870),(268,1085498365368909926),(274,8892285521561193054304),(277,75564874330933331513000077),(282,562985691509088262),(285,3837251568588969656337),(286,69822948196399),(287,1324092928687398946),(289,468430992672546863),(291,77380661420849021798719663),(293,609136625364710829159387250790),(295,131403183644834),(303,262470491963567748312358699024),(305,1031445275377049801),(309,7674714824508743712904),(310,132504104607788),(311,9445818464105129156753),(312,9335183025764078002324),(316,75566940623002805772705955),(318,14499438109751106387972),(319,38388006756056216910536710),(320,837768495260770329),(327,75566940623002805772673187),(328,109413689352324),(333,77380661380299580239257696),(334,6107603012),(338,140754468954238),(340,3984965149814424313933),(341,21103644556690362094476323665446223876),(343,116560514940993),(361,34088820228122),(365,549471593488007187),(366,64987622018051469314842679),(371,12953542700),(375,16980074540),(378,16980123692),(394,14610105065593773359110),(396,105014904578210),(397,2535603289261916225449469965516844),(398,247617327481424532671255748614),(399,77380661420846272885882982),(400,311980235037580650697946431494),(401,311979932621640291905047756806),(413,9408979020804586643661),(418,88515048620080),(419,35738289020945),(422,140751716917332),(424,77380587570804187953889376),(425,89070240825411),(430,108312768168068),(431,109412279795844),(432,116009349562500),(433,124805442584708),(443,11953868503918762827780),(444,262473514794747230434431090692),(446,463924643527991334),(450,68725986951193),(454,12080848950),(455,1026932878649892996),(456,125358554259597),(459,179226167279687),(460,139100368142394),(461,32946955241179434201751558),(462,118210990497894),(463,14362935495),(464,15369789542),(465,15772442726),(467,98964368523322),(470,3984965149814423920645),(473,125357748813929),(476,5192901046120561239042211402498253),(477,123315045836205289259089986),(479,74357535088955371765809255),(483,490928096531488800),(485,574468561203061794159583101031),(486,3800421132487614685207),(488,163421989087109479419942584324),(489,1463728159052103746),(490,76473782561672964601389249),(491,32947139744651717296799788),(492,1026904284635766849),(493,1031444725486919776),(496,463922444504809545),(497,4706034071859358215387355275894882),(498,120407396073604),(499,1071984267951890534),(501,73753109063630655013429452),(503,77380144776890474221011040),(504,53332622811168),(510,1139543212782469300),(512,9445818464106941358256),(513,17181605972),(514,633902378027351097178099327012),(515,1099008066819752038),(518,33249297426088228964196377),(519,7932991763387238834230),(520,15287460736651202491602309000133214214),(521,130857253134438),(522,9445818463005349118048),(523,69823350923296),(524,1099010815598895206),(525,77380587534778690275287240),(526,132504104607902),(529,12147228696),(530,53332421509152),(531,1513254010118275088),(532,77380661420849020725026960),(533,139105065934913),(535,132505178579040),(536,77078318979195458072092697),(537,132505178546272),(538,2656538328690782707716),(540,132505178087520),(541,941364485729419361),(546,98966247743553),(548,14647120165776485146642),(553,9445818464107209818270),(555,9335160512713541959782),(557,1053944579265757355),(558,3837377677628765667349),(563,70126147137343280607690900),(564,8707894648615906992292),(565,977391632138371137),(569,9408708777335394328598),(573,35738087776288),(575,42540468498610611526863061596970328137),(576,139100771745856),(580,633901773675301927432419344486),(581,633898146012273251816321851454),(583,128657491853511),(584,163424709612943488351884935172),(586,999917878962077846),(589,9408965510004295057504),(591,119311441764448),(594,119311441666144),(595,119311441272928),(597,119311307448416),(598,119311307055200),(600,119310501748832),(601,977398781112287329),(602,977398781111894113),(604,977398780306587745),(605,9445872513899808071776),(608,8892375604548789895212),(609,4538362960727824130103),(611,50033483800596),(613,9076793500193768792262),(616,31133492715769044853112836),(617,1783450743219552262),(621,53332421550100),(622,8892294524359448256608),(624,1053967672365301863),(625,12282396696),(627,1783483732595408962),(637,121510733455456),(638,139103053766752),(640,121510330736736),(641,139103053717600),(642,139103053652064),(644,995415378645057633),(645,77379222417164391754752096),(646,1135028616763637857),(647,1135036313546424524),(648,9003096601389707141321),(652,348491185511912381439809358279521808752736),(654,2150175607069896720337866078683142),(655,292764215704543254),(657,69822948237354),(659,12913153249393756520478),(660,1026937271796539457),(661,12913288357382577635358),(662,122610245099616),(663,140202699612256),(664,122610244640864),(665,140202699579488),(666,122609976205408),(667,140202699120736),(670,38085258972476226149040174),(671,1004422578033639521),(672,1144036915529629793),(673,1144036915530088606),(674,1157564759124344929),(680,122610379333728),(681,122610379268192),(682,77380144776882227078439008),(683,122610378874976),(684,122610110439520),(685,141302211158112),(686,121510599204960),(687,121510598811744),(688,119311038685280),(689,9445732885817342951520),(691,9445732885817342558304),(692,9445732885816805687392),(693,77379443782596874621624416),(694,9445723876418527690848),(700,3800295016303744548899),(701,135805726679142),(704,140203907735654),(705,15235047526),(707,9076870068534930620518),(713,77077913330996215943864416),(714,42374274434308320012544056655073828960),(717,1062977070777794724),(719,77380587593333732640620646),(720,67626139820100),(721,1144045712696664167),(722,6863008549520194945173),(723,8412670130559935741997),(724,171519927288427988348719782901297181024295),(728,131406874861670),(729,9408839397670125191322),(730,9076843043636752203878),(731,131404995551334),(733,1071984267951915110),(734,132506789159014),(735,1062975420436652134),(736,1071974922304405606),(740,1148550411902967904),(743,16577388646),(744,42540468506039465743406384600403583072),(745,15638241382),(746,16175145062),(747,16577650790),(748,17114783846),(755,490951190168395849),(756,61030076661810),(757,9003002018100078084192),(765,132507192090726),(776,69827377856604),(780,1139539913710534820),(782,8191327264458348740791),(792,1139543212245418086),(793,1135039063399366701),(794,1751925545827958790),(797,1062977070777671843),(801,1153061707574919358),(803,77380144857966264442232928),(804,1648386740300103726),(805,140203773485158),(808,132507191599206),(809,7969961829224621981798),(811,1031441426146426982),(814,1765436344710070278),(815,1144046262788374702),(816,1805968741356404742),(818,68726255484973),(833,54429986807834),(859,1099008066819743846),(865,134706349072486),(871,71939535862261624540905574),(891,1841997538375368710),(893,9408979022454189818076),(905,130306959990909),(915,1153061708313116862),(916,1837526928123854914),(919,68726725288021),(920,1148557008100139191),(921,141304358903904),(923,141304358510688),(924,141304224686176),(927,141303418986592),(928,132506520682669),(929,1157564759123951713),(932,14351864145614343290884),(933,1751958535203815490),(934,14499438098204019703812),(935,141304224292990),(936,9003096605238198829158),(937,1769972933713297474),(939,15089733908562725355524),(940,262470491963644309505084358662),(941,9335151496714368737376),(944,29319845709387882234544132),(946,144294180470568530900588845141972939227140),(947,237713202851810149244262924306),(948,32039744327097051387052036),(949,14757800630218742456338),(950,1031441426146566246),(952,14227767320),(953,9335137999113988522038),(954,8389492833),(957,3252519),(959,1328620170230988866),(960,563007134804320292),(961,9224227790059651907651),(962,42540427918934616874985734405147402336),(963,2150175605558333572413412574887942),(965,3252549),(966,3252551),(967,15906611325),(969,77380144776888824685133920),(970,262473817026188621641226010630),(972,15089873537195483340806),(976,166074079925996150794854710949343190368260),(977,30238650343444),(979,30529029805961730265759748),(980,1139532766214004890),(982,1783494180170465346),(983,1053962173263970376),(985,15905824865),(989,8389492821),(990,38085258972452033805811718),(992,1053967671761666148),(993,8597119583838905966732),(994,963859390498111574),(996,1031441426146427043),(998,8892402610752518905958),(1000,1139536613565079654),(1001,68725986828313),(1006,1148557009375182950),(1007,309515538334534093508253450246),(1008,98966919331972),(1009,9076883580983482564710),(1010,954852191243370580),(1012,864780198695960640),(1013,77380144857966262831390878),(1014,69219378967641615043338372),(1015,729666712316706840),(1017,122607426191521),(1019,5192925798573748424815567262957664),(1020,9445881521099398430822),(1021,9445818459157528182957),(1023,9335151512112631939174),(1024,9445818464106740031689),(1025,140200686117008),(1030,2080894),(1031,8781695138458540515430),(1041,140200551866512),(1044,534855084482626399623435165798),(1046,2211032737889233837254991509766148),(1055,1053962173800874068),(1057,2576138394884965890809283632824326),(1058,140200551833744),(1061,1967621532168809665323795308871686),(1070,990909029164671124),(1072,2150175605558333572413412574863366),(1073,12819243169),(1076,98966986490005),(1078,633902075796053851399440171111),(1085,3984965150914137309189),(1087,9408924960013986291808),(1088,8191327264458147430550),(1091,77380661420846271743967328),(1093,8671001156069300281517),(1099,120409074065540),(1101,1807988108997664309254),(1102,16174686366),(1107,631424986016823653483358371992),(1112,549494685379813411),(1114,2535524052635556007099489067450374),(1115,1085493416425791590),(1118,8449631219985866236036),(1120,9076829499850306502758),(1126,5071211541165355067697820354396340),(1127,72846340952480183121256612),(1129,72845197015620544632070284),(1131,108314177724548),(1133,72846488526425625502113970),(1136,8191322758109136601190),(1137,8191345281055680061594),(1139,1099004216314536038),(1141,68725584339012),(1142,564567156693471053442960220256),(1143,633901773896676368766224408678),(1145,77380144785897674012991584),(1148,77078245480487477100920976),(1150,604183656060523896177241456840),(1154,2576128490155725788161253572739078),(1155,5839020054),(1156,255035597656455968619560566788),(1157,73752924587170621149184163),(1158,125909316288644),(1159,5192893612737263701714228334493792),(1161,262470491963644302907209203716),(1162,9224403478281526370406),(1163,609131789255658049714836103320),(1164,15053106174029839482925),(1165,9335106465120168443968),(1166,21763063050494030152540164),(1167,9003074085041038983270),(1168,4612149943620537434156),(1171,32039854998554296940249104),(1173,9445818464107209531494),(1177,1648386740300103743),(1179,5192925804921273150651017595068519),(1183,8389238829),(1185,563003834994483255),(1186,609136625364445089288950341687),(1188,76473450452709699896279142),(1191,1157550457016320096),(1192,69823350890521),(1194,8560081978854344818790),(1201,391858252256043033),(1202,15053106181177134825517),(1203,163424709612943488351683543044),(1204,75566940623005555088785586),(1205,125907370434662),(1206,8389492795),(1207,15905824890),(1210,864796144299327633),(1211,6510092350),(1212,12818587713),(1213,1108016365787439206),(1215,14647012050793696116740),(1216,1130524467246309524),(1217,262470492258837264976979705860),(1218,75566940623001157109244051),(1219,109963310071862),(1220,53330676506679),(1221,4362584089),(1222,53330676531225),(1224,855784546460942438),(1226,1139531116543770772),(1227,68725987065888),(1228,574464024742419781414476505113),(1229,414363603458793491),(1230,4362469401),(1231,75318694191126),(1232,8389304345),(1233,68725315903513),(1234,13423026248),(1236,9003002018649833939091),(1237,9076798002144061595846),(1238,9076798002144061595798),(1239,122604070322286),(1240,100065961246871),(1241,9076883580983482826854),(1242,73752592536779443454517410),(1243,53332622876737),(1244,9076770979996407218326),(1246,72846340857886445178503264),(1247,9335106465118758625376),(1248,69825297080375),(1250,9445818464107210014913),(1251,139104127500388),(1252,7859114700806403817619),(1253,1085478021853487244),(1256,56631627382820),(1257,5132058764535369091421189289574502),(1258,12080848960),(1259,1253440),(1260,33551713334925124348428332),(1261,53332018757652),(1264,1026937271796375576),(1265,9003002020299303198868),(1267,1031448573777617060),(1268,8412580045369423429668),(1269,8389361723),(1271,69827377799213),(1272,1108018015256371302),(1274,9445818464106941382814),(1275,9445881522748867313884),(1276,8449581680389965390002),(1277,1004408280825659536),(1278,436896998315450393),(1279,633901773896676296738548031508),(1280,1085491768299282534),(1281,604186074354943536047022768328),(1282,1085478024404041873),(1283,3984951630217771237382),(1284,8892375604549394178212),(1285,16980598910),(1286,572024229395619902),(1287,9371810715761507786807),(1288,76473782494107421224206360),(1289,9408979020804519493833),(1291,8892303531561588949088),(1292,8449626716386238865554),(1293,108312969625746),(1294,65289927305007551975219255),(1295,8560194570494498078865),(1296,563000535117389846),(1297,69822948237334),(1299,1157564206682996820),(1300,1139545404422496280),(1302,468414498119122961),(1303,51682885672982),(1304,311992325771710000214114377734),(1305,105015843971218),(1306,8523849836),(1307,59380540940324),(1308,609133602644441523640219148308),(1309,77380587593335931865243849),(1311,9445818463005349118097),(1312,9335106465120168116248),(1313,8449581680390569140357),(1315,9003096604688644874436),(1316,1139541012483932224),(1317,1053962173867958469),(1318,77380144785899873237540960),(1319,75566866754954021261688934),(1320,77380587593334282597826662),(1321,9408979020804519690448),(1322,1044961022799683717),(1323,7010587004609114587238),(1324,9003002018100078354585),(1325,73752924596188818204934349),(1326,572004985391734809),(1328,3691397127),(1329,83015275585556),(1330,73753035317191153861173381),(1331,752158319288533062),(1332,9445818463007429755073),(1333,60480052568134),(1335,454914145604149268),(1336,50583374045204),(1337,454916894383218713),(1338,486445391383535689),(1339,50583374045252),(1341,53332018855961),(1342,6510092336),(1343,463926292795432998),(1344,9335106465120100548692),(1345,391847256133091353),(1346,68726725189652),(1347,67626139820052),(1348,563008784206323785),(1349,68726255214637),(1350,2251600032976984778332598683672619),(1351,9003002018100078518420),(1353,77380144853462115059105968),(1354,8389607521),(1355,8389402683),(1356,954846692409614360),(1358,9445872512250876231885),(1360,77078356138431172374741088),(1361,69827377741886),(1363,9224471030624857383014),(1364,9297974234509478469695),(1365,75566866754954021060403378),(1366,77380144857966260683677792),(1367,8523849820),(1368,71637267491291341035053129),(1369,47834460635158),(1370,68725651447876),(1371,9334872255943540482113),(1372,1139543212648046694),(1373,131406605836410),(1374,8560284664479895593158),(1377,14832099453),(1378,563009333223923780),(1379,8560262142083443769353),(1380,9335137998565373460582),(1381,9335137994715606622310),(1382,604187585586018543077418508493),(1384,2576128491667288936085706539925510),(1385,130300517195796),(1387,864793391425880128),(1388,4686036000755170156599),(1389,77380661380311125580972207),(1390,604187585659792006923167563976),(1391,14610114067294798987270),(1392,68725986992187),(1393,604181238061297200779339432087),(1394,563007134804508717),(1395,391848905669009433),(1396,3837377677628564643910),(1397,563017030879158357),(1398,64684393799417097904922632),(1399,7933059333877948137574),(1400,14757962765303624187934),(1401,77380144785897670455730272),(1402,1144036915261628577),(1403,68725651447828),(1404,1139548708125474840),(1406,4686036000755170156606),(1407,9297974263098257735804),(1408,1053962173263904832),(1409,128657491853492),(1410,9445818464106739769446),(1412,9224362949183414984863),(1413,463926291855884326),(1414,4686036000755170156603),(1415,1085478024403689568),(1416,1053962173263822902),(1417,963857191877664917),(1418,572010484829003835),(1419,563006585048506404),(1420,9335137999113988767828),(1421,1153060609002873052),(1422,53332153114649),(1423,69823350923289),(1426,139102448681018),(1427,69825297129531),(1428,17614096549201299612075528564729053190),(1429,100063745957947),(1430,106114550341728),(1432,141304224292960),(1433,141304223744064),(1434,77379443800615123703898208),(1435,35738087579673),(1436,7084410014100092207265),(1438,8892402629997260972128),(1439,572010484828872721),(1440,141304359002208),(1441,2147688455),(1442,34636696854548),(1443,77380144857964063338397841),(1445,139104127189092),(1446,76473450380646053376155735),(1448,9445872513900143747292),(1449,122604070322238),(1450,1135035763589218428),(1451,32439284260889),(1452,16442687588),(1453,35737819144217),(1454,4949504701725016120719537022992516),(1456,34088820334614),(1457,328780366661976081),(1458,262466260354309245034119086084),(1459,391858252256043027),(1461,6174711875),(1462,1062975420436422758),(1465,819754096751288383),(1466,69826370822199),(1468,77380660758732454326886425),(1469,572010483352526873),(1470,9445881518900375281886),(1471,486447590608248900),(1472,1004359347591520278),(1473,8389304379),(1474,549493036313665555),(1476,131400163344478),(1478,8523849813),(1480,75566940623001157109194899),(1481,77077913330996215406927968),(1482,8389353557),(1483,3984965149814021595204),(1485,572024229194113079),(1486,1022435876964696212),(1487,633902378359595177780024975504),(1488,1044961022464073892),(1489,5192893615759578259755803716927584),(1490,633902378359590674180397605008),(1491,116560379936822),(1492,77380661420849021799030880),(1493,105565599989805),(1494,117112149655684),(1495,604183656060523895077528502472),(1496,100066363891861),(1497,38387305919409498479984711),(1498,128654404575399),(1499,95668317397088),(1500,53330676473887),(1501,5192928283521803768455752859795631),(1502,73752334255334215747051668),(1504,8892393603553935360096),(1505,15637839972),(1506,3837377684775188897837),(1507,139652205281345),(1508,436896996301938708),(1509,1144036915530088609),(1510,1004350551364132889),(1511,311992929976338370547667189790),(1512,1135006070667517997),(1513,9002970490153102155909),(1514,1139531116745236628),(1515,75566866790984467414089906),(1516,4058752127208035762198),(1517,4058752127208505663558),(1518,617050328923709510),(1519,941360630995689542),(1520,9003002018649968648388),(1522,819742003801809045),(1524,887268507200036962),(1525,4612172464368527310916),(1526,3837386685927331012616),(1527,68725987065881),(1528,77380661434344975260450912),(1530,5192923323297985162883746564866144),(1531,1024091),(1532,8389402715),(1533,8560320691627646886052),(1534,119988322720105807885680644),(1535,391843406298685448),(1536,391851654649405465),(1537,3800421132487614578713),(1538,75566940623002805772632227),(1539,74356870965626973914816608),(1540,9445818464105330507878),(1544,8389484589),(1545,16980508859),(1546,9445818464105330712752),(1550,1004359347591594057),(1552,9335115478367811158212),(1554,999917328065290387),(1555,8560262142083443769497),(1560,119687235224564391571881990),(1561,207996898847158477818741964804),(1562,69825498669088),(1564,8389484645),(1571,8523849825),(1573,1026937276964839561),(1574,563003283963379743),(1575,3837386693623241170979),(1581,572024229798092847),(1587,4949472510447701054496573549084804),(1590,100617395003524),(1592,1112518865903722660),(1593,4949504701725016120719537023131811),(1595,8449581680390569533588),(1596,463926292661215268),(1597,1144036915731415198),(1598,1112518866104737967),(1599,9445872513899808121045),(1600,9445872506202085826686),(1601,71335183677956398759051412),(1603,1085497816955330684),(1604,1085497817693896828),(1606,9003096604688644874404),(1609,69827176415279),(1610,486444290798067732),(1611,77380661380310577234706608),(1613,1053968221517553861),(1614,572025878663061566),(1615,54429986775078),(1617,15905841277),(1618,1053962173935091798),(1619,5192893615759615162255549243400368),(1620,7084410011900531949695),(1624,9076798001594171441305),(1626,810732054089834561),(1627,563005484933226569),(1629,73752592523266994701131924),(1631,1085497817693896837),(1635,619044377030187124733630783666),(1640,1053962173263577112),(1641,12818325536),(1649,4888650045273935947001352677826630),(1653,314473646127153998485709750338),(1656,69825498456123),(1657,69825498456095),(1658,68726255485005),(1660,6308945927),(1663,999917878961954963),(1664,3837386685926861209608),(1670,114905475416096),(1673,72846230213461798211363014),(1674,47834259251231),(1675,1085486270942593169),(1678,138550545735777),(1679,837769594772398143),(1685,8191327264457341788313),(1691,16912687228),(1695,436899744678412305),(1697,69823350890528),(1706,9003069581441411424420),(1708,70124191539250138139795478),(1709,1044931881579372553),(1710,8892393620597372223599),(1713,436895895246807060),(1714,633898146676459607517467213856),(1715,9335137999664482746544),(1716,1085493418573504685),(1717,1139510220050669633),(1719,815235099330445336),(1720,138550612820022),(1722,463922444504834121),(1725,55531042127949),(1727,125357748199527),(1732,12818325529),(1733,633901773896676366566060236932),(1734,59380608049219),(1739,83566776385560),(1740,968374536876777616),(1746,534852968530387177594783252633),(1749,1787968635558502404),(1750,77380144830940816776732848),(1754,7859128216003466666008),(1756,75869098223371226418159803),(1758,8449599696438547390597),(1763,74357940935341590908985522),(1769,41543364890752995782598201984075350168),(1770,391847256401567769),(1771,3837283095438648614929),(1777,9334737118263744389144),(1780,12282167320),(1785,1966233)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2479771 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ca044c4330ad5 0x25e041849d01c6 0xac40d881d7143d 0x2d6417f85e1080a) (w 0x9ec40182770dd2 0xc9442b873110aa 0x68e34586890e4a 0x1f3c518809710cd)) (q (w 0x217c42a85c70e0e 0x1016065882c8763 0x1a3c39881a30761 0x1aac43286890e4a) (w 0x1a2c3fc86e916b2 0x21644bc80608347 0x2d6443285c70346 0x1fe439286e90d56))) (q (q (w 0x2c0a030c68b0d12 0x164c47981a389f6 0x1c945be897908d6 0xde21d8c68b0d12) (w 0x2bdc36483f7004e 0x2e5437786f3156a 0x13a4235859286f3 0x1ad42c4837909b2)) (q (w 0x21c442d83b110ca 0x204a1bcc3a500c2 0x7bc43384b11baa 0x19e43008aeb0536) (w 0xbfc22c86b50bb6 0x2154401843704ee 0xc9442b86cd0652 0x1a24392837910b2)))) (q (q (q (w 0xa6e03088710d16 0x28dc2c580291211 0x28fc16586011026 0x23c13b82ff10b6) (w 0xca442a827b1006 0x171c2b8832510ae 0xa6c43286af10d6 0x1a24392837910b2)) (q (w 0x124a14dc68b0ff2 0x15c407088670946 0x1a3c344886b0d6a 0x13a4510885486f3) (w 0x127425380e301fa 0x2194041887105fe 0x2754010838c8763 0x1c9434783b10966))) (q (q (w 0x18404183790d5e 0x217c34487210c7a 0x8634587f90536 0x219442d80311241) (w 0x11fc165838d10e2 0x2194010849310ce 0x18f434783790d5e 0x20c03086890e42)) (q (w 0x1fe414d885f0b96 0x11cc42a40218d16 0x263442c43798652 0x12740ce80e306f2) (w 0x1ad42b880e110ce 0xbfc347868910d6 0x2de443343799026 0x21641948855012e))))) (q (q (q (q (w 0xde4357886501ea 0x217c04180211026 0x1fe431e80610536 0x1a2c34787210e4a) (w 0x140c63340218d12 0x2204bc6ab0956 0x378c1a1429b8c46 0x1bfc6b243798302)) (q (w 0x23043e443b189b2 0x112c2278bad073e 0x12ce360819c88e7 0x1ea2b2c88b0011) (w 0xdf4183804d068e 0x624176881f102e 0x11340d588130956 0x7d401481b306ca))) (q (q (w 0x189451b858b0012 0x12ec30086150c4e 0x116419e881b0e72 0x15c454c85031452) (w 0x2052014c82f0b8e 0x158c55385131736 0xa42558433136a 0x185431281f5089a)) (q (w 0xbb440b86d3067a 0x20bc39c84bb1026 0x1ee54c85031452 0x205431e81e50b75) (w 0x127c1cf804d0e1e 0xc1c2ea807b0836 0x204c17688170da6 0x185431281f5089a)))) (q (q (q (w 0xa441787390976 0x2a64281833d0b12 0x1ee39c8b508053 0x140c0148a111055) (w 0x9641a240299532 0x1ce421786750ad2 0x144c57c8503105e 0x1b14387863d0e22)) (q (w 0x1b7440b8a99060e 0x189441743458052 0xa60148af9068a 0x2621a2cde91029) (w 0x15ae0d0834302de 0x206c6f4827f1029 0x161601488310f8e 0x35a45b68a89103d))) (q (q (w 0x1794415870d0a4e 0x1d6441787b10c06 0x206c0b7817d0dee 0x16140048a990f8e) (w 0x139451a83f90c02 0xa441886c70dde 0xd0c1838d968a4f 0x2bf2293c5850a4e)) (q (w 0x16163638c5b061e 0xa4418881b0a4e 0x25943cc83488053 0x16e2c286c700b6) (w 0x149e3638a950051 0x16e630a862503e9 0x149c41883790051 0x149e3598a4e86f3)))))) (q (q (q (q (q (w 0x203a0e8c1d10011 0x9bc00445c38b7a 0x17b62828cd084df 0x1f41dcc6210771) (w 0x17f61ca8a6a8bdf 0xca419782bd05f1 0x17b627e85ec85f3 0x1c9a311c47b1031)) (q (w 0xbb4476863d1466 0x624409881f01c2 0x17443d485710956 0x1cb436b852f0ff2) (w 0x113430f882b0e06 0x18543128cd1104a 0xbb431188168313 0x5ac5f846239026))) (q (q (w 0x281c40f86230866 0x1cb419e87c71036 0x334430083791066 0x187c41586150c4a) (w 0xbb44c488168c47 0x188c32cc8130c83 0x188c32c81888c47 0x6261bc8833105e)) (q (w 0xec61a482590761 0x5451885dd1055 0x1f1c40986ad05ee 0x209c2f0881f0e0e) (w 0x140c41285ed0b92 0x114a00ac7390b8a 0xf8440f4623885e 0x188c2c0866b082a)))) (q (q (q (w 0x189419d8825087e 0x14bc29b882719a2 0x196639c85130a66 0x198c4fb86ad00c1) (w 0x1b5c00a86590e42 0x2e4c40c40618e72 0x334433681890a5e 0x1aec54e86fb102a)) (q (w 0x5439c80610d12 0x23444e8aac80c3 0x1c8c12685370cb3 0x1a3434485ff16fa) (w 0x18430a864d13ee 0x5636b8739002a 0x1ce44fb86ad1025 0x20540c4881880c3))) (q (q (w 0x1c8439386bb1006 0x1b5c39c84390cce 0x189430a8cd10a5e 0x1aec17c87248cb7) (w 0x1b5c3138189102a 0x196c5c988190e72 0x189430a8cd10a5e 0x28c4415406180c2)) (q (w 0x1a543448a030b96 0x10cc2a9881f16fa 0x1724529831f104e 0x140c2f688250c2a) (w 0x1b5c00a80610a0a 0x5639c87c70e0e 0xa440c82f31025 0x26f2014c0151066))))) (q (q (q (q (w 0x6aa030c4330b7a 0x14b42b341898d56 0xa6014882e85f3 0x2218fc36513b5) (w 0xde440c45c985ee 0x196e37b879e8bdb 0x140c355844b0a31 0xdfe1bf8d8a8a33)) (q (w 0x325a335c90b0011 0xc6412287270aa6 0xbb417b8c73041a 0xa9432685ff0d52) (w 0x164a152c57d0e72 0x150a17bc4fd0a5e 0x1e4c2b18bd50316 0x12c439c850301b2))) (q (q (w 0x2edc1f7418b8866 0x1a845e988bc8633 0x176c33c45438d5e 0xbc4004466d8866) (w 0x1a4e1808a0e85e3 0x14f235ac0d90bd5 0x1bb437785e509f2 0x12ea29ec6cd17ee)) (q (w 0x179646286d71492 0xd7235ec2c310ed 0x112c5f089a90072 0x32405c46bf8946) (w 0x24e205cc2830246 0x8d44ab46d195ce 0x1b9646188a9100a 0x1b9428185eb0da1)))) (q (q (q (w 0x20bc44680f5125a 0xb2415e82a10546 0xa8e461886f1152 0x2232368c2bd10dd) (w 0xa8c45486d11312 0xa8e43782c51186 0xbac00446d19826 0x10c46a189588dcb)) (q (w 0xa8c17582bd111a 0x230a175c6d112ae 0xa8c175843185ca 0xbac0bc843085d7) (w 0x20ba151c2a310de 0x2662151c2a31be6 0x2ea2175cc010726 0x71400444318d72))) (q (q (w 0x9a61348008838b 0x22114c2290011 0x18b400441bb8376 0x189e31380088c5b) (w 0x22314c6290011 0x85417e46178c2e 0xbee10a82fa85fb 0x22109c2150425)) (q (w 0x1b4004462f8c5e 0x8c6118800880db 0x83a106c2150419 0x854037420f842a) (w 0x18e610a863880df 0x2230dc61b0011 0x85431b422f845e 0x1ce10a80728c6f))))))) (q (q (q (q (q (q (w 0x22130c2610011 0x8b40044227844e 0x116e10a845a845b 0x2ed2127c215049d) (w 0x321c00446d1842a 0xbe01780088deb 0x2220cc4190011 0x35a400446fd97f6)) (q (w 0x1c263a080088dff 0x2238acd550011 0x8ac00447178ff6 0x1c6649580088457) (w 0x2238fc8b70011 0x81c00442098412 0x1cf64aa8008840f 0x223a0c8e70011))) (q (q (w 0x74c004474596da 0x1d1e3f5800883a7 0x92a3aacb050011 0x9ac0044215842a) (w 0x2602a80088497 0x11fa02ac3d9117d 0x2b9c47b426b8ae2 0x2d43f743d990fa)) (q (w 0x1d7e00b800f08ff 0x205202ac0551251 0x1d8e43b888301ea 0x1dbe37282f11125) (w 0x110e22180cb08c1 0x27da3bcc4fd1601 0x18ae354862b0a0a 0x1d7a3bec5dd1919)))) (q (q (q (w 0x3d447a475f8032 0x189c25d4791903e 0x3d449747978dae 0xcec3af479d9062) (w 0x147a19dc7071902 0xdc3f640f181e2 0xa6c26085971906 0x23cc5e5856c8983)) (q (w 0xe41c783dd085e 0x147e37b8918871f 0x27c21c7c38f08e1 0x20c36144718b9e) (w 0x159c3448b2d1356 0x127c27d852d11fa 0x10bc6d645978e7e 0x39c064810a8f3f))) (q (q (w 0x15a429684b68f4b 0x70433547b58ada 0x19ae0a88bce8383 0x1d1a3e4c2690829) (w 0x7242c347cb885e 0x1f662258aee8fab 0x35406d80b51b69 0xa6c3a840b581b2)) (q (w 0x1fb61cf8a008fd7 0x12123f7cb410975 0x12fc4ec466b8cd6 0x28d4363870f1546) (w 0x201635c86a68ff7 0x162c0da81b31865 0x61c1d848078b1a 0x202e1448c048763))))) (q (q (q (q (w 0x2d1a407cb310975 0x64c57948118bc2 0x24ec6ea88aa8327 0x2954239481d9062) (w 0x7941d085cf122a 0x2ef2239c96b0ba6 0xe0450c80d3089e 0x13f417c48218d5e)) (q (w 0x15b463d80a685f3 0x15bc2b88a009067 0x20de443880c906b 0x147a41cc39b140d) (w 0x1bc40ff81250242 0x48636682d505ae 0xf041e4837f1895 0x2cc202858e83ff))) (q (q (w 0xb561b58a0713fe 0x7061c083db0381 0xdfe22584a118ed 0xd245fb893f1169) (w 0x162a202c56b0616 0x13e40da867b1306 0x182c33287810dda 0x201a28fcbf71822)) (q (w 0x5ac03087a50ae2 0x1bc426c84f90f26 0x185415140618c16 0x215401888708b1f) (w 0x2a7412387f28ccb 0x1894282867507de 0xe6c53a47818e72 0x27dc15284d9126a)))) (q (q (q (w 0x1fd438384590c2a 0x1a242e487f90862 0xa9636b87390e42 0xe6e27e85051949) (w 0x1b5c5a88ab10df5 0xe6c15288668feb 0x1fe439086890fea 0xa9639c86d70862)) (q (w 0x1ce429b855308a5 0x93432c47f58c2a 0x1a3434485ff0e46 0x14dc30a87f50df6) (w 0x188a126c7390dae 0x10c41268ca50c4a 0x14bc29b87390dae 0x188e0a388ba849b))) (q (q (w 0x1e0433a84b1083a 0x14dc2978ca50c4a 0x10cc39c86d70862 0x22ec25881468cb3) (w 0xe6c32c8b930b26 0x10cc39c86d70862 0x196622c84331426 0x196447b824d0549)) (q (w 0x93639c86d70862 0x2eaa152ca6f117d 0xb7c11386598592 0x218c0cf85ff17ea) (w 0x10c439087270d2a 0x1ce430a8675074a 0x1a245dd47f58dae 0x10e437d808d0d1a)))))) (q (q (q (q (q (w 0x185436b87390aa6 0x1ce429b84530a6e 0x22ca41dc6150c9a 0x543b180f516f2) (w 0x100c12686bb0ff2 0x18543f7883b0e42 0x20f632687390dae 0x29c40638bdd0239)) (q (w 0x1a244fb84d90b96 0xe5420f833902ca 0x29c219883d134a 0x93463e86bb1672) (w 0x1a542ff82df0806 0x18543f787270e42 0x1ce441d87f90c9a 0xdac0d3411d8dae))) (q (q (w 0x4740c98802834f 0x193439c883b0e4e 0x64e3c888b2823b 0x67c3fa85e1134a) (w 0x4742ae8a530cea 0x20ec390868913ee 0x1ce432686150fde 0x18ac3bc411d8dae)) (q (w 0x47436b873900f6 0x13f42828b0080f7 0x12c416a88b2833f 0x189c54184bd0052) (w 0x2a7433a88bb1602 0x218c34486b90e3a 0x171c0cf8569173e 0x9ec03d88bf0ae2)))) (q (q (q (w 0x22bc3ed889310ee 0x1b5c39c87f9023a 0xb56422882305fe 0x1f0433084bd15e1) (w 0xf84078833f04ba 0x22243fe88a504f6 0x934313843f034e 0x1c7454e86750466)) (q (w 0x5ac5cf88631672 0x4743838b510ad2 0x2694422882305fe 0xb5407a80290962) (w 0x3c636b87390ff2 0x1f044e381cd16b9 0xd8c3f086ad0266 0x6400780170b96))) (q (q (w 0x3c427e85050736 0xa425884a7134a 0x47422c82d501ea 0x3c636b87390ff2) (w 0x12b42b4815b0329 0x1ce407884030a06 0x11342ca8baa81e3 0x1b5c4ba84030956)) (q (w 0xb5617087a88467 0x189c3af82330806 0x1ce43fc811d0c4a 0x100a16fc0f10dae) (w 0x47439c82df0676 0x63c540856885bf 0x47439c82df095a 0xbb458142df81e2))))) (q (q (q (q (w 0xcee3548adc85c3 0x1aec13587c1138e 0x172c1b182e112ea 0xe6c00c800f002e) (w 0x26942b48bf10a0a 0xa425884a7031e 0x47416f845901ea 0x3c436b87390ff2)) (q (w 0xb8615e885885bf 0x144484459592ea 0x12942d688b3055a 0x3b412688bb0c7a) (w 0xcbc3b1810b0222 0xbfc22c80cf0b2a 0x171c2b888af011e 0x1ce43fc807b117e))) (q (q (w 0x8ca028c0150dae 0x22e43cb85e505aa 0x15a40b5818f00a2 0x1ba407882df033e) (w 0x1b5c39c87f9023a 0x22cc04f83e280a3 0x16cc0ab80e1011a 0x171c58086010cc6)) (q (w 0x15a454e89f70ae2 0x1ec0cf88bf1176 0x1ce43fc8135023a 0x18f434b86890dae) (w 0x23b4098407b8caa 0x100c166809f85da 0x543af80f50b66 0x157c5db8b51153a)))) (q (q (q (w 0x195435d8697023a 0x1ce4392872700f6 0x1fc36b80510936 0x2c0c03985c880ff) (w 0x3c3af827500be 0x1fc2b48bf10a0a 0x1c94393807b023a 0x1b5c028849b0e72)) (q (w 0x22c2b887c080bf 0x12c44d28b0301c2 0x2fc4282839b0ebe 0x1ce43fc811d0ad2) (w 0x135c3af407f8dae 0x157c5db8157153a 0x1ec02f808d00fe 0x190c34b863d0caa))) (q (q (w 0x14424d87250e4e 0x14608e86d70e72 0x17e0b0809f1755 0x113433387271046) (w 0x243c3f787970f52 0x15745a884390ac2 0x4743af87390dae 0x1d7c4538051085e)) (q (w 0x20c2ae842f023a 0x1ce43fc80510866 0x229c45d407b8dae 0x2c04459857101c2) (w 0x10bc08e807b117e 0x2d443fc84330106 0x1ce436b80510aba 0x135c3af85e480f7)))))))) (q (q (q (q (q (q (q (w 0x1a5c411879700be 0x10c43908727121e 0x474374807b0c7a 0x2d4421c842f0ac2) (w 0x1ce436b80510aba 0x1ee35d842880bf 0x1c9c344866713ed 0x1f0203fc6d70e4a)) (q (w 0xd9c48940f1834e 0x3bc0ec820506da 0xacc15882d3075e 0x3c425e85b3023e) (w 0x22fc13d85cb072a 0x22243fe88dd114a 0x934300862714ea 0x1a2434b871d13ee))) (q (q (w 0x1b5c5a887f9023a 0x1f02077c2ff0e72 0x58426b8ca50bfa 0x195437d808d0d1e) (w 0x3bc390863d0cce 0x269403f88230806 0x1ec02f84ad094e 0x10e4219855d16a2)) (q (w 0x1fe4028841f085e 0x14608e86d70e72 0x1ab42898d7510bd 0x14425885510df6) (w 0x1ce436b87ef0806 0x1bec356853310ce 0x17e55080510aa2 0x17c25b846b10b1)))) (q (q (q (w 0x14cc3f786fb0d5a 0x17e36b80510aa2 0x1ebc58c80f1042d 0xd8c1af84b1095a) (w 0x3c00b8ca50ebe 0x18943138a490032 0x14bc2a88b5100be 0x1b5c39c80510a66)) (q (w 0xd7c10b4051823a 0x64007801706c6 0x1b5c39c87f90a5e 0x2e7a02fc625023a) (w 0x1ee03d882301de 0x1fc49488fb083e 0x164c2b18567014a 0x1f0429784fd0ba2))) (q (q (w 0x14408e86d70e72 0x2c3a077c6250c3e 0x3c00b875f06be 0x47417b81618032) (w 0x29d44d28028834f 0x1ce420d840301ea 0x49c53a87e4842f 0x6400780170f5e)) (q (w 0x14408e81a7042e 0x3bc312861f0c02 0x1ec03f405f80be 0x29445c88b3083e) (w 0x17442c985630ace 0x17c0cf8b010a5e 0x47436b87390c4a 0x2e9437d405f80a2))))) (q (q (q (q (w 0x13f403dc567014a 0x14436b87390a5e 0x1ce403d40ef80be 0x1ee02f80510dae) (w 0x9ac3348c210f81 0x2edc3d780a70b96 0x124c32a839b0112 0x2c043af80510e42)) (q (w 0xd7c1b1835d06c2 0x20fc0078019002e 0x474077805f0fde 0x1ec36b87390ff2) (w 0xd8c04580f0824f 0x172400c800f002e 0x1eba078c83f1606 0x1ae41cd80f102c2))) (q (q (w 0x1ce43fc807b024e 0x1b5c02f87ef1602 0x114a078c11d01de 0x17c29b87390e36) (w 0x19d2093c0f10aa6 0x30720b0c655048e 0x20fc2998ca5087e 0x5846d287af0fde)) (q (w 0x1ce436b805f024e 0xd7c07885370aa6 0x5c00c800f06ba 0x3bc0288b010ebe) (w 0x49e02f8aa1023a 0x36920cfc05f1541 0x67a0d3c43302c2 0x1a240d387af1aea)))) (q (q (q (w 0x14dc65281270df6 0xd7c07885130a66 0x5c3af883f06ba 0x1ce45808019001e) (w 0x17c3f78051023a 0x51a077c0ef0dae 0x28c445d40f181c2 0x1c1c07887db1172)) (q (w 0x171402a81930ae2 0x23433c81351a2e 0x14cc31e8581176e 0x1e040b0815d0fe6) (w 0x10bc54e83ef00f6 0x1fbc07785050c56 0x1b5c39c805100be 0x17e1338ada80a3))) (q (q (w 0x2e4c2b68533096d 0x1a2429b88f880f7 0x1b5c39c86fb00fe 0x3be02884391006) (w 0x1cc43d78b791621 0x3bc2a984fd0736 0x10cc40187dd0936 0x47439c842f0872)) (q (w 0x2c0a077c6d700a2 0x2fc4179811d0a0a 0x1ce4028805f165a 0x2f02078c01501de) (w 0x2e4c03d8537083a 0x3bc02f8b2d01e2 0x1b5c3f78739002a 0x5602882cb00a2)))))) (q (q (q (q (q (w 0x21fc03f405f8e06 0x17c02887391726 0x17c29783fc80bf 0x56028801505e6) (w 0x1c12028c2f307f9 0xaaa02fc6910d3e 0xc5c13d8523040a 0xafc3e7885b10aa)) (q (w 0xb2c014802b00f7 0x215c139841510be 0x2c6c17a82e910d6 0x1ce458183ed0a0a) (w 0xbcc0288015101a 0x1fe06784c680a3 0x3be2b986050b19 0x2942078c2730829))) (q (q (w 0xcea08ec4330b7a 0x49e30a83df0afa 0x1b64179880f10c9 0x15c434341618c2a) (w 0x9ec21f812710d6 0xe9c43380f10da6 0xbcc19e86e902c2 0x185436c880f0e72)) (q (w 0xbcc42a8015101a 0x21920b0c0510586 0x20b4503419f85e6 0x6d43438b850882) (w 0x148a0d3c57118f2 0x85e63c8a750436 0x1ba41d3812710d6 0x2154179833d10be)))) (q (q (q (w 0x67e17982c1033e 0x234469802d00e5 0x29c20e86750c9e 0x129c0cf84330a16) (w 0x54406873902c2 0x185436c880f07be 0xb60c8805105ea 0x2ae208ec7390239)) (q (w 0x1ea016c051005a 0x33c537802b09ea 0x100c42b885f10d6 0x3c400a880d05e6) (w 0x3c4093880f0e72 0xba417a802d0052 0x14430a86d9101e 0x14a4494402d8e72))) (q (q (w 0x85c35e4051917e 0xe6415280cf0052 0x1ab42e4870509b2 0x100c29488b310b2) (w 0x185436c835100a2 0x54406873907be 0xfbc08a849880f7 0x652078c8bb094e)) (q (w 0x57408ac89d126e 0x26fc39c83ef0ac6 0x10bc3128015101a 0xefc0ac811482c3) (w 0x1c1434e886d0ab2 0x5440689bf0d5a 0x9ec0d341158e72 0x168c12982b910ee))))) (q (q (q (q (w 0x123444e8675010a 0x58408a85690a6a 0x2a7421788bb01e2 0x17243ed88af00be) (w 0x1c1434e83990da6 0x5440689bf0d5a 0x582078c6250e72 0x3c423e82c9096e)) (q (w 0x14a402888b310b2 0x1ec0fa808308b2 0x3c60168015101a 0xe3c25681950fed) (w 0x1aac01680150e72 0x296424f8160822b 0x2140408087022a 0x21b44df81f70cea))) (q (q (w 0x12ec34e86ab085e 0x189439c80f10806 0x54406807b03ea 0x44c5714161805a) (w 0x127c2f589b907de 0x20404381148227 0x2eac1348675010a 0x58408986dd085e)) (q (w 0x100c35584bb0d3a 0x26fc54e862501e2 0x54406807b03ea 0x1ee39c8083005a) (w 0x21e406852910b1 0x1894078c5e110d9 0x2034016873903ea 0x44e03d8433002a)))) (q (q (q (w 0x45600a808710c9 0x44c1ef861506a2 0x20b2089c02d0e72 0x171c4f4858b036a) (w 0x5863ed88af0ae2 0x99444e85350111 0x137439c84b1082a 0xe4c2d5419f8052)) (q (w 0x1784337863d03fe 0x22ec25287390866 0x1c1426c819f03da 0x15c42e386ad0db2) (w 0x1ce41a6852900a2 0x29240788015101a 0x2034016834d0a52 0x1ce403d8433002a))) (q (q (w 0x146457a40f18226 0x1e4c25587850ac6 0x44c35680f10a06 0x5439c807b0866) (w 0x1df40f9866c80f7 0x187c28189bf024e 0x1ce403d8b1b0d52 0x1ee00a880d005a)) (q (w 0x140c4df811d1405 0x187c1d0807d0a0a 0x203439c8b1b0d52 0x3c603d802d002a) (w 0xf9c089c5d7073d 0x21c176820d12f6 0x2b243388245044e 0x1ec08e84030bf6))))))) (q (q (q (q (q (q (w 0xb407880150e72 0x21a08ec07b0baa 0x100c01680f1002a 0x1a4c5b040878e72) (w 0x49e15e887701da 0xaf42ea894510ed 0xb400a880d00f6 0xb41768893153a)) (q (w 0x1ab438286c50d36 0x1ce41a685290e72 0x4740fa89bf010e 0x54406802d01e2) (w 0x3c62ea8678810f 0x41a08ec4ad0631 0x41e0ac8bb10bd6 0xd44217807b01e1))) (q (q (w 0x203401685b9010e 0x2032078c739002a 0x1754337419f9712 0x1ec2b48513033e) (w 0x1b142818351085e 0x16e439c80870976 0x67e00a880d005a 0x218c44e81591321)) (q (w 0x140c39c805f00f6 0x203401685b9010e 0x566078819f002a 0x260413080d91755) (w 0x1b7428184ad176e 0x16e439c80870976 0x3c400a880d005a 0x27ec2b141a7833e)))) (q (q (q (w 0x8b4019806e83e7 0x6ba019c46f0816 0x2eac22d81bd03c2 0x27241c4835d04d2) (w 0x6540ab803308f2 0x28c1ef805f0d56 0x5640d3810703e6 0x1b74078819f0146)) (q (w 0x12ec217869b0d3a 0x21c28186ab06a2 0x1ce4016807b0b72 0x2162016c015101a) (w 0x49c45d403393c2 0x2f1c42c406f8732 0x2c6c4f089d680f7 0x1ce427e8015101a))) (q (q (w 0xe3a043c029005a 0x113425686b50316 0x2c6c00a8029010e 0x1ab439c802d09fa) (w 0x20340a4806e810f 0x1be04382ed002a 0x1294051c9ff1165 0xd340528529019e)) (q (w 0x55c04f819500a2 0x28a04fc1090d5a 0x1441a68529019e 0x27c17c849f094a) (w 0x114426b86ad07ba 0x14627e852d0db6 0x127461281010261 0x144037409f8d82))))) (q (q (q (q (w 0xb427e8b1b010e 0x14600a880d0e72 0x652037c49f00f5 0x1bc043c567014a) (w 0x1c143138bab025a 0x135c02880150e72 0x13f429686db08a2 0x1ea037c109005a)) (q (w 0x5403786ab00a2 0x3f4253849680df 0x1144360806f0052 0xca037c02d0a5a) (w 0x158c219807b8836 0x1ce401684fd1636 0x28e0288015101a 0x1ee4068b1b00f5))) (q (q (w 0x278a019c0331019 0x20cc01986ab022e 0x13f458d807b0866 0x1bc02880150e72) (w 0xb405185310052 0x13f458d81148067 0x1ee0288739005a 0xb8c17f834310b1)) (q (w 0x21a40ca8081041e 0x5ac29884d51756 0x10cc3c988d70ac6 0x6ac4f180390c4e) (w 0x1aac22683510836 0xf74019810900f6 0x2c6c02886db07d2 0xce39c802d09fa)))) (q (q (q (w 0x28e42f820b10d5 0x2c04b40a582f2 0x2e2568b13020a 0x12ac1cf86a31401) (w 0xa204bc06f0066 0x3c601984ad1b12 0x30400585310f51 0x2e256844d07ba)) (q (w 0x2c04b80f11321 0x13f458d806f0066 0x144052802d0e72 0x189c25584fd1636) (w 0xb439c83dd06a2 0x216401984ad0052 0x14442c400b80a2 0xcc29488648067))) (q (q (w 0x5440680510016 0x1ce401684fd1636 0x12b4245841a8017 0xb427e8b1b00f6) (w 0x14442a830d0e72 0xcc00a880d0016 0x1bc4c5802880df 0x2c0198855061a)) (q (w 0x2e00a880d00a2 0xa0c2c582050f29 0x47c16b868305b2 0x80c38885130f52) (w 0x2152019c6d3097a 0x219c52e8051857e 0x203401482e910ae 0x1be00582f3002a)))))) (q (q (q (q (q (w 0xf7424f851911f9 0x1ce401684fd1636 0x106a037c06f0d56 0x2c6c0378555095a) (w 0x2c39c802d09fa 0x281c302872880df 0x32c45887571af6 0x10fc1b5846301a2)) (q (w 0x215c433885f0da6 0x216c3e7886b0806 0x12f440682e900f7 0x6442aa82f9002a) (w 0x2c17a82f300de 0x1ce401684fd1636 0x2034240807a812f 0xbd419e8b1b097a))) (q (q (w 0x25c253855500de 0x13f400582f3002a 0x219204bc02d0e72 0xbcc43340a5819e) (w 0x2f342b440f18016 0x2154076810b02d6 0x25c01480a501e2 0x1ce427e82f300de)) (q (w 0x21940058433005a 0x3c600582f300de 0x3c407ec2bf0015 0x3c42968b3481e3) (w 0xb427e87390866 0x1ce41a787b481e3 0x3c404b806f0016 0x26c2080c02d09fa)))) (q (q (q (w 0x217a04fc49d013e 0xecc432886b15d2 0xbcc0378b1b020b 0x27c1c98101083e) (w 0x1c14344800b05d2 0x13f436d84d70e72 0x25c016852d08a2 0x29d442f409f81e2)) (q (w 0x412083c86b0806 0x41c2eb849d0726 0x27c30080fd1362 0x114426b8101083e) (w 0xbcc0378b1b0a5a 0x1b6c39c84fd0016 0x25e0788097005a 0xbd458d84bd00f5))) (q (q (w 0x1ce427e800b05e6 0x5440680f1005a 0x95a00ac09700de 0x1944338402d8426) (w 0x2c174801480df 0x563ce88c48017 0x1ee357850114b5 0x371a04bc00b1201)) (q (w 0x4447409f851a 0x32244ab40f19276 0xf2c1e240fd938e 0x129429680a68203) (w 0x41e32d8426820b 0x45632882510b75 0x113425684fb08e9 0x47e0d4866e822f))))) (q (q (q (q (w 0x25fc102828305b5 0x2032093c4d30eb2 0x107c563412d8a66 0x144c071854d021e) (w 0x16f40f3839d0ca6 0x1ea098c4a10896 0x291c2478acd0d42 0xe0421985db1a26)) (q (w 0x1ee35783db0956 0x20320a4c28d1321 0x1b9443241578e66 0x27842c487fa82b3) (w 0x1b4c377830711a2 0x226c1a0416b913e 0xd0c2c2818302e2 0x227c18388d10fe2))) (q (q (w 0x289c497416b82d6 0xb241bc41718806 0xc1c0b8898d10ca 0x62e00582a282e3) (w 0x5c649781711649 0xac464f83ad04f9 0xc3413f87fa833f 0x1fc45d386c70dde)) (q (w 0x5c4432858911a2 0x5c40ac816a834f 0x5c40d385a682b3 0x1f4c399415982b2) (w 0xa8c2018159101a 0xa8c396840282d7 0x564406816b125e 0x5ae2ea82a282b3)))) (q (q (q (w 0x8c20acc1590ee1 0x8dc0ba41718096 0x21520baca610562 0x1d4c0ba80f509c6) (w 0xd541fb83430682 0x1cbc55a867f0d92 0x5d627486ef17f2 0x1e1c3cc8d3f0ded)) (q (w 0xabc42a8bb90612 0xfdc39481750f9e 0x2dac5fc872f156a 0x56427486ef0d92) (w 0x219c21e880482eb 0xa8a0d3ca7708be 0x1cb433c41a98c4a 0x9641518b4b1786))) (q (q (w 0x21c42c48bc70692 0x6042a7841f02ea 0x21c20d5c15909d6 0x69a0f9c17505de) (w 0x190c213869906e2 0x1cb43cd80210e4a 0xbfc0a982a30c6a 0x25dc41c825d04b6)) (q (w 0x21ac40681f314fa 0x153c28981ab13c2 0x3d42758181136e 0x21c421587cf10b6) (w 0xe32010c15902ea 0x60407a881308f6 0x860ac802110ae 0x5d635783df1599))))))))) (q (q (q (q (q (q (q (q (w 0x69e067817b0279 0x4e409e806916c9 0x3d4010802880d3 0x186c3af413982b2) (w 0x13ec3af41ab8c5e 0x7de297880c83e7 0x10620ffc97f15bd 0x14043af420b8d5e)) (q (w 0x84e2a18820841f 0x22e210bc18b1189 0x71c0ac421b82b2 0x89e2948158838f) (w 0x1ffa116c6151591 0x1aac3ad42338d52 0x2614d8008846f 0x2822122c6b314b1))) (q (q (w 0x162407e42478bb6 0x9363578db881fb 0x1c5a12bc275147d 0x177407c426184d2) (w 0x12603e804881f3 0x2042132c2731781 0x1aac1ea426b84ea 0x9f6358880a84eb)) (q (w 0x26120e0c6af0381 0x1aa4244427f8dce 0xa9635488ee8507 0x245a156c6c70e1d) (w 0x1a9446d42af8d32 0x22625880888567 0x802160c3a10bdd 0xd544c142018aee)))) (q (q (q (w 0x69e27581a685a7 0x2e201fc25d007d 0x1abc26040b981ce 0xb562b8887a81cf) (w 0x50216cc3b10015 0x241c3b24141895a 0xe001800485b7 0x26b2002ccf901d5)) (q (w 0x1b8c40640eb8942 0xbde35d880c85bf 0x203217cc6b91019 0x1b8440643198dbe) (w 0xd362ec880c8677 0x20321a8c72d1019 0xcbc40643558e6a 0xd7e2c0880c865f))) (q (q (w 0x20321b0c64d1019 0xca440643638caa 0xc96192880c8653 0x20321b6c5391019) (w 0xcd44064337866e 0xcae195880c866b 0x2032196c32d1019 0xcc440643338666)) (q (w 0xe26325880c8663 0x20321c7c7371019 0x1c9c406439b8a6e 0xeb6391880c874f) (w 0x20321d7c7251019 0x1cac40643b18e42 0xf2e383865e877f 0x1502042c7070109))))) (q (q (q (q (w 0x1c1c3a143d58e0e 0xf9e383854487c7 0xfb631e80e11175 0x7dc44e8a931495) (w 0x1e4c2f0856302ba 0x17f41af43ef8866 0xd8c1d643f78c7a 0x10a630b8746884f)) (q (w 0x22ea215c89d1829 0x9ec25284319506 0x56c43b8893014e 0x56e17f83370666) (w 0xe9a19bc39b0119 0x124c45d44418c7a 0x118e0b383d488b7 0x2f541ea446f8932))) (q (q (w 0x1f640f3882902ce 0xcbc1d643d58896 0x11d627d89e2865f 0x2202240c5bd0c8d) (w 0x127c17c812d01d6 0x28d443844898896 0x16242cc86011696 0x5640df86af0afe)) (q (w 0xc34207448b81ea 0x384156870d10ce 0x238a207c8710d8e 0x19c41f184fb0ab6) (w 0x15bc207863d0ce6 0x217c041835d025e 0x1bfc1c5859904f2 0x1c2414d800904d2)))) (q (q (q (w 0x1134373833d0546 0x1bf435787151606 0x1fac437440f8286 0xbbc0a186af081e) (w 0x9740aa8842881f 0x33cc0c083f104b6 0x144c151800b14fa 0x55625e812f0f52)) (q (w 0x16241c58b4b0b35 0x204c2458155039e 0xc3442a8bc30586 0x21bc005802112ee) (w 0x5562c4885b0f9e 0x70a04fc5cf013d 0x113444b809f149e 0x8cc31889490076))) (q (q (w 0x1b741d2886f0016 0x5541d086a907ba 0x556005886e8077 0x2fa2245c30d12ee) (w 0x31c32e8479016e 0x2644071810b030a 0x263417f8311061e 0x127c2518813030e)) (q (w 0x12e2246c85b0f9e 0x27c2b7848d0586 0x215414681550086 0x21ac24583b3175e) (w 0x12f41ee885f0076 0xee27f844d0d56 0x215c226804d00a1 0x13627f86db05d2)))))) (q (q (q (q (q (w 0x2dfa04fc5bd168d 0xf7632e8759016e 0x217a245c5d514d1 0x20e417a449985e6) (w 0x2dac17987cf10d6 0x1264141800b09d6 0x47a141c73b0806 0x187c03e82a50bf6)) (q (w 0xa96005801b0b3e 0x18f424ccb7500a1 0x126e2ea82730ce2 0x13bc035836907f5) (w 0xff424d406b8c1a 0xba41798857009a 0x122a026c2830e76 0x118c0f342839a1a))) (q (q (w 0x1a242da41e78fb2 0x366447043fb8d1a 0xf0462583c888c7 0xafc0e1800a8937) (w 0x1cec14144b785e6 0x2c0bd870309b2 0x132c55e85088507 0xbcc14188128977)) (q (w 0x175c1ce84bb0952 0x13425b800b0b7a 0x12a616588128507 0x13fc2838ab90031) (w 0x2d342a344bb8506 0x12ec106822d194a 0x141c26c82f505d2 0x13414184ff03ce)))) (q (q (q (w 0x1ba106c41f0016 0x834245406f84ce 0x16f439d870300de 0x1cec245420d809a) (w 0x14ec2318dd284cf 0x23425a85d708a2 0xd3c1c889ca8507 0x175c4664391940a)) (q (w 0xe4416584b50506 0xba42de800b0936 0x17ec10681df05e6 0x1c0437c86250ca2) (w 0xa0e02682bf04ce 0xafc141839d0385 0xa0e179804d0016 0x2fc06e800d052d))) (q (q (w 0x11341658cbb0d4e 0x17ec247857b0b62 0x12841ea40bf857e 0x13415f800b096e) (w 0xa5c2578c26852f 0xba402685bd017e 0x1be4312820d05e6 0x2fe14182670e02)) (q (w 0x5c1f584af01b9 0x1aac38286db04e2 0x37e16580de84cf 0xf9438281e107f5) (w 0x10b43338b030db6 0xbcc10685fb017e 0x9c639d804d0b7a 0x115426b81670189))))) (q (q (q (q (w 0x9c400b812b0db6 0x17ec179826701be 0x13421b808d085a 0x2fc333805f0ca2) (w 0x57a062c20d0e76 0xafc0e140df82ce 0xbcc005849d02bf 0x1c1434780df0d12)) (q (w 0x3c36d86670e76 0x23421685fb018a 0x194402680bf086e 0x14ec0af4167841a) (w 0x2c062800f02ce 0x23421685fb05e6 0x2fc328804d086e 0x37c15c81c2818b))) (q (q (w 0x1b6c382868f1612 0xe74247857b0b6e 0x199c046805f018a 0x194405f8437085a) (w 0x134005873b0bf6 0x238205fc20d05e6 0xef40c440c58a76 0x31425b415f876e)) (q (w 0x114425b40c5809a 0x37a062c0c502cf 0x1b6c10680c502ce 0x1f34193802c818b) (w 0x17040e1402d83d2 0x234016800b03c6 0xfa4062841d013e 0xbd4174804d0e76)))) (q (q (q (w 0x1f12016c0bf05e6 0x5c00c80010bae 0x1c043b988cd001e 0x31600586f90c2a) (w 0x59e1d182150459 0x3c24780170fa9 0x16f42e787cd02ce 0x59c06289c482cf)) (q (w 0xbcc05f8a3b005a 0x1342de82e905ea 0xd2c1d6402d8e76 0xd3439d8a0b06be) (w 0x123c2c3402d805a 0x1a6c19d8319009b 0xca41d740bf869a 0xbdc1d840c585ee))) (q (q (w 0xcec18c87c082cf 0x7a63af8b0083c7 0x59a106c363074d 0xd34026416782ae) (w 0x1360ab80bf106e 0xeb42a9816913e9 0x8562ea834d0762 0x1784219873f02c5)) (q (w 0xcb4195808c82c7 0x99e11a8d96845b 0xeba138c78f0029 0x13ec138428399a6) (w 0x17c4204800b03d2 0x58c138c2c50592 0xa161428aaa852f 0x1cfc2ab820d1659))))))) (q (q (q (q (q (q (w 0xae617c83ae841b 0x852193c2f7065d 0xbe40ce432f82ae 0x111c5b3419d825a) (w 0x1ee43bd897f03ba 0x6641208649036a 0x29fc1ca80e1146e 0x20c2b8819d1276)) (q (w 0x20244748901042a 0x7760ab86010016 0xe541b4866b07c1 0x17c43c781dc873b) (w 0x102431c85e30bea 0x1bcc4a641dd8016 0x2c30084d903ba 0xe741af821483bb))) (q (q (w 0x19f436486cb0b16 0x173437886c50cf6 0x1ebc0ce83530f8a 0x123c0078019002e) (w 0x77430b86f50f82 0x55c204860109b2 0xbe41d841dd89f6 0xdac5cb4353825a)) (q (w 0x24044a6892f0b9a 0x180426c8bea873b 0xe8c1b584028747 0x18040ee839d02ae) (w 0x1eba1d1c00b09b2 0x217a1dbc33b0632 0x22621dec3a304e2 0x21f442f89430dca)))) (q (q (q (w 0x132441b81670ae2 0x18041ce86390f5e 0x23dc47a84d9087e 0x10241db83bd06a6) (w 0x2c0ee83a302ae 0x2c0ee84090a1e 0xd7c05f82148747 0x10241d185c51afe)) (q (w 0x1eb437543a382ae 0xf3415881d912fe 0xe9c0b382ff1112 0xe542898485015a) (w 0x9c1b3832f1aea 0x24d4538843f14ee 0x55c30084d906a6 0x18041ce88dd0ffa))) (q (q (w 0x24a447d800b09b2 0x10241d181e303ba 0x2b4138886a815b 0x68c20140ad8746) (w 0x9c43c788708347 0x13ec49741dd8016 0x2b4005878f01fa 0xf342f48bce8563)) (q (w 0x134455980e102a2 0x9c06583e106ce 0x29c421f8a77072a 0x23a4480888f1276) (w 0x59c1a986f31012 0x12f426484cd106e 0x55c30084d90016 0x2d52065c2b103ba))))) (q (q (q (q (w 0x1024065800b0f1e 0x40a056c0ad0c26 0xe9c0b281e90652 0xbe4249849d094e) (w 0x32e00b848f025a 0x2841d3822d03d1 0xf041e285510962 0x6400b867706ba)) (q (w 0x184c2ed8cbf091e 0x2b421981570812 0x9b425881e88143 0x123c21986770782) (w 0x6400b800f06ba 0x55c20486390bc2 0x3e00580a1015a 0x5e596832b0419))) (q (q (w 0x5200cc5e10159 0x29c25580a18de6 0x10ac1cd83a710c6 0x2c3c005843302ae) (w 0x19dc30084d9026a 0x854056843302ae 0xe9a081c5f502ae 0x9dc20e822d0736)) (q (w 0x3c00c86770206 0x3e056843302ae 0x51a00cc1630159 0x219a081c135161e) (w 0x40e08188bb052e 0x12c4053811b0785 0x29dc1b280a10866 0x4d408180190436)))) (q (q (q (w 0x132426684fb106e 0x180426c800b001e 0x32a007c0ad02ae 0xd4c34e833b0632) (w 0x3e0ab8409001e 0x9c42f884091605 0x7b44094019801e 0x41420184d910ce)) (q (w 0x9c42198859002e 0x64264808909f6 0x55c0078363015a 0x5c3c7879c802f) (w 0x6426484fb0112 0x55c056800f06c6 0x3d40ac400f8016 0x21c200cc379002f))) (q (q (w 0x71c4628089858a 0x184427d800f0016 0x286007860109b2 0x1f8a053c713001d) (w 0x2b62ea82190226 0x36405a82af035d 0x127c2258477050a 0x1c2c1a041038d66)) (q (w 0xfc3b483e101c2 0x40c43841058ae2 0xd941b481051276 0xb542c581b10366) (w 0x2b40418571146e 0x24042e685e31012 0x259c2f640ad8016 0xa1406380d9111e)))))) (q (q (q (q (q (w 0xd9424f844b08ee 0x162c49d83a90c8a 0x15c453f8b0b0b5a 0x36635985cd11d2) (w 0xd1c12d81450cb9 0xc340cf83410686 0x21c40d980d88207 0x223c2388a3705aa)) (q (w 0x231405681d70206 0x24042e688e91012 0x13641ce80890016 0x253437a800f0c02) (w 0x17cc2f885f501fa 0x2840538b550bee 0x58a056c00b0812 0x2840538b550be2))) (q (q (w 0x2b6056800b0812 0x366053800b1a6d 0x4ec09e80af12fd 0xc4412e821d09a6) (w 0xd240d981b5061e 0x223a081ca370686 0x5e408184711a86 0x2b446280d90bda)) (q (w 0x3f45aa86f5129a 0x284053880911d2 0x2c3008409001e 0xb2441840a189b2) (w 0x2b6554834302f2 0x274451b860d0045 0x42c0cb81ac8047 0x36606380b50222)))) (q (q (q (w 0x2cfc12d8311020d 0x62a082ca7d12ee 0x2b615e80ad156e 0x32d2089c9770315) (w 0x414177411b815a 0x219c28d854d07e2 0x162a082c7cf030e 0x171c2b889d1078e)) (q (w 0xd9408580e30fb2 0x12845478be1018e 0x26c3068904828b 0x29f44bb81030bc6) (w 0x153c0f381f5186a 0x51426c850709fe 0xbbc0c386ab067a 0x1f3c42d83a5020a))) (q (q (w 0x41620b88568207 0xde40c3886b0206 0x55411380ad0236 0x52442a4103815a) (w 0xe208dc2ff061a 0x15bc0e48507091a 0x264452781f501fe 0x1b7401d828d08e2)) (q (w 0xbfc186885710aa 0xcf4021897719e2 0x60461a844b0d56 0x215a0a2c85f0016) (w 0x2c0a282ef19e2 0x210c2ea8d5c828b 0x10c53e8cf304b2 0x15341f882ef083e))))) (q (q (q (q (w 0x1f3c42d818102fe 0x146c58a88570016 0x2c42f814510ce 0x215c1838032828b) (w 0x180431385b90076 0x1f3c42f886f028a 0xcf408183b310d6 0x2b443880ad044e)) (q (w 0xd7c1aa83ac8067 0x161c1a9839e815b 0x22ac18088c48207 0xd7c1d64145903a) (w 0xd7c3d380e0828f 0x55c0e983ad10d6 0x1e94437853d116a 0x219c0bc8bf7133a))) (q (q (w 0x1a8c235849f10be 0x1f3c42d869f0d32 0x2cdc18182ff003a 0xfe4300898b060e) (w 0x1bbc26c803912da 0x1a4443888570d9a 0xcf407a821b0d4a 0x764388857152e)) (q (w 0x226a0a4c7d310e1 0xd8c1cd808d011e 0xd240ab83ad075e 0x1a7c34c817910de) (w 0xcf433282ff0f9e 0xc340a4830916b6 0x744c5828d10aa 0xa5414987e0803b)))) (q (q (q (w 0x5463e782348293 0x215c0a88c6d10a9 0x76438801d0292 0xb320acc39714d5) (w 0x59619e8109051a 0x59e0b2833d1755 0x2c7c0bfc36103d1 0x17c16c850709fe)) (q (w 0xcf407a821b0212 0x59c313816510ae 0x2c7c1a8405f803a 0x59442b801d00be) (w 0x222200ec29910de 0x22aa02fc94d046a 0x4b41d7416583e2 0x65e050863282cf))) (q (q (w 0xc4c18a8bfd0821 0x2d9436a82d6833f 0x108403541ad9226 0x6be1458afe80d7) (w 0xe4c31e8a6b06bd 0x55c096819d074e 0x1b9415e81648393 0x7c48e834883a7)) (q (w 0x3b40c3810b021e 0x11e20eec2f91276 0xd941ef83e90a1a 0x253435389d109c2) (w 0x6f40e6844f01aa 0x6f635981b10396 0x6d4248891d021d 0x2b7c3c580230366)))))))) (q (q (q (q (q (q (w 0xd240e5c0f504ba 0x93c1df41e7830e 0x143426784c905c6 0x177c05a84671742) (w 0x6f40f3894d0422 0xc2416f86e503ba 0x223c0b2830d0616 0x1e7400e8871057a)) (q (w 0xbfc47488091062 0xe6c69541bd9202 0x29940d741dd894e 0x2b20d7c6b10d46) (w 0xd341af822d017e 0x283458782a283cf 0xeea0f6c47d026a 0x2b4437b86090552))) (q (q (w 0x62a0f8c5250a42 0x328c59e420d941a 0x9a414d8ce2842b 0x85442c80990e12) (w 0x8563e7885b0bba 0x93e39f8ac30acd 0x12b41a188590322 0x28b4048836b10ca)) (q (w 0x854435857103e2 0x18fc32285130a4a 0x327415687110c7a 0x7b442f85cb072a) (w 0xa8c43887cf10b6 0x3b42434091841a 0x204a0f6c8551026 0xe5442a84ad081a)))) (q (q (q (w 0x7dc43380c50ace 0x68c581819d0676 0xd7c1b08b2d0106 0xe9422c863d06c6) (w 0xb9c24c8856818b 0x217c31e873f018a 0x172c10540c58866 0x10cc42f80c50766)) (q (w 0xcec15c8866818b 0x23458180e10736 0x79c1b183610ae2 0x83631e873f045a) (w 0x215c0628b8310c9 0x83451a860b05ce 0x21c4334843910d6 0x316005843310be))) (q (q (w 0xe545ec80ed00a1 0x215a028c85f0b96 0x215409588e316ea 0x247c35b896b1436) (w 0x31404686af080e 0x113421c86690cce 0x2cb40d18b030ad2 0x204c02886510bf6)) (q (w 0x1cfc25584ad073e 0x31643384590c7a 0x17ec59681a30acd 0x21c2095c73f0ca2) (w 0x142106c00b049e 0x193c40981a3149a 0x4ac1068b2d0322 0x116431e873f018a))))) (q (q (q (q (w 0x21c436389af10ce 0x2532062c63d0016 0xaf402f412b8b92 0x1ba43fe86e5114a) (w 0x11ec452405f8256 0x1f4c4a6818105da 0xb2441582bd1112 0x140c561894c8257)) (q (w 0xd8419341918256 0x252c4a78889114a 0x78c37784050d9a 0x1ff441581790322) (w 0x253426c805f11ba 0x13ec28087c10a06 0x22d2095c2c90256 0x13e4272898b0622))) (q (q (w 0x23743fe899d155e 0x20aa0c8c03300be 0x125a0c8c1910592 0xbe4225817914c6) (w 0x160c0418a388347 0x1f4c4a68a0b0d4e 0x2d40d1849f0942 0x5e400e86b3018e)) (q (w 0xbe422582c91056 0xd4414141a38322 0x1f4c4a68a0b1296 0x4ac35981a30bd6) (w 0xbe4164882b02f2 0xd4438241a38322 0x2534505894b138e 0x68c096836d0fa6)))) (q (q (q (w 0x20ac0c8812b0d66 0xaf4444412b8592 0xbb44528ae70323 0x4ac49a82c91056) (w 0x253420281908257 0x17c46e87fd0256 0x17e164882b02f2 0xcf402f82c900a9)) (q (w 0x17e289844080ab 0x4ae17f848717b2 0x19dc200843903cd 0x3b415a419186be) (w 0x15416288be8347 0x78e36d8c7e80ab 0xeba02ac05510d5 0x7642bc420d864a))) (q (q (w 0x6461c78190842b 0x2f62127c2730baa 0x3b454183951266 0xa0e1f78a1684e3) (w 0xa163e48065014e 0x79a146c0a70ac5 0xd542de809f0802 0xb7c1988426813f)) (q (w 0x954199808c852b 0xa5e19d883684ab 0x6da154c2df064d 0x942ba874b0eee) (w 0x32542c8858b16fe 0x20c2012c36b0b9a 0x154c21440298052 0x7a20dbc3610736)))))) (q (q (q (w 0xd4a137c42904de 0x21a157c31906c2 0x7a419d84fb01be 0x112c24f88f3055e) (w 0x102a043c12d0912 0xd840f48a4b0c52 0x6540fb809d04de 0x2763c9843302ba)) (q (w 0x158a06fc2df02c9 0x57600786f503ee 0x1bd406580fb0f95 0xd4c34e833b092e) (w 0xabc253812d05f2 0x2c0c280811c8197 0xd3441b8209052a 0x13e467a40fb85be))) (w 0x7dc107809c823b 0x23cc0f98562841f 0x7ce2558433041e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,69825498636343),(1,17780534069264881301672475809391337476),(2,17614360265098335764491118244803059728),(3,14794586003383372529668),(4,135805861142572),(5,16980516960),(7,1085497817156272224),(8,418848510717370376),(9,68725584338964),(10,1135023667216056444),(11,14227611673),(12,116558434132033),(13,16980599013),(14,12013019161),(16,116560312934465),(17,6571755757759710328253223100743705),(18,267425577183384189787259289644),(20,83571205996568),(21,454903697558937605),(22,139104395731046),(23,574470677118448055489123098668),(24,864790092890693677),(25,125352849408065),(28,9003002018649834406021),(29,5131991911843759048199642653663277),(30,9445818463007228428481),(31,31133566489232894696235053),(32,25993897577256564964868112),(33,3800484196077745479725),(34,57181517660167),(35,905319193217540233),(36,9445818462457472614502),(37,100067035111527),(38,4888650044669473167813821923639392),(40,60453412234652323601375257),(42,1867876),(43,1188989885118226436),(45,38388006895668355785924614),(46,1031438677367636101),(47,1153025966668111967),(48,12856981839177201748465145415296619427229293262616296991956998),(52,17614137114020506693974371236686495750),(53,454916893846347821),(54,112709673787436),(55,77380144848956863546777702),(57,112159649464365),(58,596755713408875751636920082534),(59,1157564206750892096),(60,8892299034559366611040),(61,1085493418573504608),(62,132506789388390),(63,50033483800601),(65,13423403111),(66,1076488965479981159),(67,633898145827805806135182606432),(68,16913014908),(69,1139543212245663925),(70,11678236816),(72,54407307158369097782845502),(75,1085477469681352776),(76,309504959495724688157089972230),(78,348489191243936106791491247430348833554476),(79,72846562187290133308358758),(80,132507057758304),(81,68916151226367908916863008),(82,116560312344597),(83,1085497817156264032),(86,75566940609472214338617446),(88,31133566426178101128306720),(89,454917443333496837),(90,959366237305086017),(91,14499631789826468495405),(92,47832715436051),(94,105565263495222),(95,9261337509270549151846),(96,117658147291287),(97,7969952822025367494789),(98,4888652514504221565141189393375328),(101,5192893617572782237965149251829804),(108,35394366872839843106924868279921279001),(111,76171587720971049937412159),(112,495452590436966473),(115,596757225082672621383140450348),(116,604181237950558181843465830497),(117,9076798001594171465878),(119,481942341511651364),(120,9298122883533953269857),(121,118477903409939807010488338),(122,5704785945),(123,959369535638675603),(124,1099010816002007221),(125,42540184453250768644649964791980097580),(126,130307497607292),(128,70125556787483128968052839),(129,42540367076656659825509152104693678176),(130,837768495260770336),(131,24483552076579908591157254),(137,16979075134),(138,8892375587506024210534),(139,9002997513396912554080),(140,8560081975006121369749),(141,56523923570460219295670335),(142,8389435469),(143,633898146676459638310974324833),(144,2535529001373250998610378042245126),(147,1360467971391464294561896375284919268213309444),(148,8707894651364685938852),(149,633863385114819247494014689302),(150,122609975935072),(151,986391133604241540),(152,596752086557575833826491629593),(153,31435871794170939535073345),(154,14362927207),(156,1139527266038120513),(160,332155637733148062439801547676107001749600),(161,15369281580),(162,76170222706978578932662327),(163,77380476935391134193008742),(164,102816418259076),(166,69822948196383),(168,810716656765984823),(170,16980017248),(171,141303418437728),(172,12027772588649265938504),(173,348486034023162925492795563587565005570073),(174,5192893617270587924247618882633772),(175,9335038906727443013831),(176,4624864789741232945426479289049106),(177,1085498365570457696),(178,9297996782744185086015),(179,77380476935376840541847648),(181,1908838),(184,584362711161498060632718368812),(185,1139536614101876800),(186,8892375604550803562701),(191,72846599157345522780668030),(194,436889297707253777),(196,1139531116745236676),(197,2072672),(198,74357498213433237096063031),(199,88520954880096),(200,72846340790323102570299488),(201,954873085051469896),(203,9298226491620458233901),(205,609133602644441523650286543000),(206,968391031161602144),(207,1025924124146143057424831310495900866030125060),(208,35737819275309),(209,391843407506751513),(211,53332018405388),(212,16980484301),(213,8744788135109963817004),(214,17613812570706838555742885950705942532),(215,76170886956406666973044860),(219,633898146565720621021011902508),(220,170159296342070068353503555246717845684228),(221,11074297900),(222,623967723556233468830531723327),(224,8449568162991462678572),(225,963870387896049761),(226,12148056108),(227,14228119617),(228,72845713691104285574340704),(229,9409543075962502455093184150505746830264012840966),(232,125906229436460),(233,9297974232856251588652),(234,131953946157188),(238,7932991751842769649760),(239,1139543212245614785),(240,11208515686),(241,1153060608667246805),(242,12282290278),(243,72846340839872045528367206),(244,1053962173263904920),(245,819750800901554279),(246,6715425574332396134470),(247,77379443782593027605930080),(248,11602063208964359515170906937417545549282594127878),(249,348489191467025277643999946374424954413100),(250,9335106463470297022591),(251,122610244370528),(254,7896161326732772384852),(255,1338799980857118997800977933844484),(256,4501492001575671291949),(257,571991241496305699),(259,102815276777516),(260,1085496715362746412),(261,1085493418572693548),(262,77380476935380689034371198),(264,125908377215139),(265,125908377215129),(266,3800295021801772449827),(267,105561438552128),(268,1085498365368909926),(269,14228652116),(274,8892285521561193054304),(275,125358553686081),(276,11476967468),(277,75564874330933330237825068),(278,106115691053182),(279,15905955884),(280,8707655929794820931628),(281,1139543212245155942),(282,562985691509088262),(283,1139527813981954144),(285,3837251568588969656337),(286,69822948196399),(287,1324092928687398946),(289,468430992672546863),(290,990910129817165977),(291,1085493418036633764),(293,7674714809115245346860),(294,9261296970277639069883),(295,1085473621524922464),(298,1076465326852538494),(299,1153054011597332625),(303,262470491963567748312358699024),(304,1153054011127627820),(305,1031445275377049801),(306,1085497266058829920),(307,45943793124138551328571398),(308,16174686252),(309,1153054011731550353),(310,132504104607788),(312,60814736653244685496054321486259175449),(314,9335178533709322756289),(316,75566940623002805772705955),(318,9224480048271284674723),(319,9076897086833690108051),(320,837768495260770329),(321,42540184512681865496795869196527321184),(322,42540184460686267672952992628355104812),(326,633898146639503090972946833504),(327,75566940623002805772673187),(328,109413689352324),(330,9445840983751325507710),(331,9445818453654466510944),(333,132507057823788),(334,6107603012),(337,240),(338,9445872508951535878246),(340,1153052359041409150),(341,21103644556690362094476323665446223876),(342,69827377872958),(343,9445818462456532418656),(345,8892393618948440613051),(352,77380255551942604891988070),(361,32039855012065095822385156),(362,486445941273698309),(365,17614035701973696881776974019111731204),(366,64987622018051469314842679),(367,16845856894),(368,12886401088),(371,12953542700),(373,70122383470058209267867673),(375,16980074540),(376,12953493548),(378,16980123692),(379,16577388670),(380,16577650814),(381,138551351525421),(382,138550948823085),(396,16846250110),(397,2535603289261916225449469965516844),(398,247617327481424532671255748614),(399,108308405592084),(400,311980235037580650697946431494),(401,311979932621640291905047756806),(402,106115691405438),(406,106115691176062),(408,105015911243902),(410,105015642808446),(411,1004398384079945824),(413,16846119038),(418,10200989720),(422,16576921702),(424,141304224686206),(425,9445858996502446194784),(426,141303418986622),(430,108312768168068),(431,132507191197798),(432,132507192090750),(433,132507191599230),(438,122610245099646),(443,11953868503918762827780),(446,463924643527991334),(447,1031442526463664276),(450,68725986951193),(452,131407411134566),(454,12080848950),(455,141300197212256),(456,72846193301952654541856913),(460,139100368142394),(461,122606217838688),(463,14362935495),(464,15369789542),(467,1153052361390276734),(470,9445859000902036734078),(471,9445859000900962992254),(472,9445859000902036996222),(476,633899053481513820926045339853),(479,9224480053219892379774),(485,1080995317913337983),(488,163421989087109479419942584324),(489,1463728159052103746),(491,32947139744651717296799788),(492,64684910866706863630016537),(493,1031444725486919776),(494,141574247968162237132455074069538412822534),(496,463922444504809545),(497,1157563655585259617),(498,120407396073604),(499,1157563658806485089),(501,73753109063630655013429452),(502,72241213793185400758018112),(504,53332622811168),(507,8892407073114956685385),(510,1139543212782469300),(512,9445818464106941358256),(513,17181605972),(514,37781367125939106739388422),(515,1099008066819752038),(519,574473397090744632568602697772),(521,130857253134438),(522,9445818463005349118048),(524,1099010815598313516),(525,77380587534778690275287240),(529,12147228696),(530,53332421509152),(533,9445818464105330712734),(535,132505178579040),(536,64684615187371430018170905),(537,132505178546272),(538,2656538328690782707716),(540,132505178087520),(541,941364485729419361),(545,6174711827),(546,98966247743553),(548,14647120165776485146642),(553,9445818464107209818270),(555,9335160512713541959782),(557,609133602681335011798376169536),(558,3837377677628765667349),(563,70126147137343280607690900),(564,8707894648615906992292),(567,4990024949650259334720143267717217),(569,1126025815219691622),(570,9002997515050206527584),(575,729666712316706881),(576,77380144857966262361047136),(583,128657491853511),(584,163424709612943488351884935172),(586,999917878962077846),(591,119311441764448),(594,119311441666144),(595,119311441272928),(596,12953485336),(597,119311307448416),(598,119311307055200),(600,119310501748832),(601,8191322759758202986592),(604,977398780306587745),(609,4538362960727824130103),(613,9076793500193768792262),(621,53332421550100),(627,1783483732595408962),(637,121510733455456),(640,121510330736736),(641,139103053717600),(646,1135028616763637857),(648,9003096601389707141321),(654,2150175607069896720337866078683142),(655,37782769240634239981469741),(657,69822948237354),(659,75566202622626670157643878),(661,12913288357382577635358),(662,122610245099616),(670,4649142517555553329198),(671,1004422578033639521),(689,9445732885817342951520),(690,8671001156069300281388),(691,9445732885817342558304),(692,9445732885816805687392),(693,37781367125942955701280774),(694,9445723876418527690848),(706,572025876582506543),(707,9076870068534930620518),(711,16980484331),(715,4888625281334588388808168222236768),(717,1062977070777794724),(720,67626139820100),(722,6863008549520194945173),(724,171519927288427988348719782901297181024295),(735,1062975420436652134),(736,1071974922304405606),(737,8892402624498562048102),(740,16980025388),(745,15638241382),(746,16175145062),(747,16577650790),(755,490951190168395849),(757,9003002018100078084192),(758,105563317854232),(776,69827377856604),(779,132507057872940),(780,1139539913710534820),(782,8191327264458348740791),(785,963886881375977558),(787,139104396091436),(788,132507057627180),(790,139104127590444),(791,130307497500716),(794,1751925545827958790),(795,9298240007368015970349),(797,1062977070777671843),(800,76471236496580452194639896),(804,1648386740300103726),(811,1031441426146426982),(812,105565599768621),(814,1765436344710070278),(818,1135012671428919341),(859,1099008066819743846),(862,105563384447030),(863,9003002018100078198937),(865,134706349072486),(871,71939535862261624540905574),(872,128654337433645),(882,12550840364),(890,1085497816954929196),(891,1841997538375368710),(894,8560320691627646812204),(895,1085493418573504556),(900,132506520682540),(906,9003069581441411350572),(908,9445818464107208949804),(911,1085493416425209900),(919,68726725288021),(926,8560081973354974461996),(927,141303418986592),(928,1099004216313954348),(930,1062975420435841068),(931,77380144857966262831267884),(932,14351864145614343290884),(934,14499438098204019703812),(935,141304224292990),(936,9003096605238198829158),(937,1769972933713297474),(938,9445818464106739187756),(940,262470491963644309505084358662),(943,1053962173263577153),(944,29319845709387882234544132),(945,954868686333870134),(947,237713202851810149244262924306),(948,32039744327097051387052036),(949,14757800630218742456338),(950,1031441426146566246),(951,99510097756204),(954,8389492833),(958,1099010816002007204),(959,1328620170230988866),(961,9224227790059651907651),(965,3252549),(966,3252551),(968,954873082366459969),(969,77380144776888824685133920),(970,262473817026188621641226010630),(974,1135023664531472449),(975,77380144830940816575168608),(976,166074079925996150794854710949343190368260),(977,30238650343444),(978,47830903496723),(980,1139532766214004890),(983,1053962173263970376),(985,15905824865),(989,8389492821),(990,38085258972452033805811718),(993,8597119583838905966732),(996,9445818463005348462636),(1000,1139536613565079654),(1001,68725986828313),(1007,309515538334534093508253450246),(1008,98966919331972),(1012,864780198695960640),(1014,8892348574704957055078),(1024,9445818464106740031689),(1027,17946687563788653775548177312645267462),(1050,1085476374129188963),(1051,77380476912861037133086816),(1052,30528771529025054149287942),(1055,1053962173800874068),(1057,2576138394884965890809283632824326),(1061,1967621532168809665323795308871686),(1070,990909029164671124),(1072,2150175605558333572413412574863366),(1088,8191327264458147430550),(1101,1807988108997664309254),(1102,16174686366),(1114,2535524052635556007099489067450374),(1127,72846340952480183121256612),(1141,68725584339012),(1154,2576128490155725788161253572739078),(1158,125909316288644),(1165,9335106465120168443968),(1171,32039854998554296940249104),(1185,563003834994483255),(1192,69823350890521),(1201,391858252256043033),(1204,75566940623005555088785586),(1206,8389492795),(1207,15905824890),(1210,864796144299327633),(1211,6510092350),(1213,1108016365787439206),(1219,109963310071862),(1221,4362584089),(1226,1139531116543770772),(1227,68725987065888),(1229,414363603458793491),(1230,4362469401),(1231,75318694191126),(1232,8389304345),(1233,68725315903513),(1241,9076883580983482826854),(1243,53332622876737),(1244,9076770979996407218326),(1248,69825297080375),(1253,1085478021853487244),(1256,56631627382820),(1257,5132058764535369091421189289574502),(1258,12080848960),(1259,1253440),(1261,53332018757652),(1265,9003002020299303198868),(1267,1031448573777617060),(1269,8389361723),(1271,69827377799213),(1276,8449581680389965390002),(1278,436896998315450393),(1280,1085491768299282534),(1285,16980598910),(1291,8892303531561588949088),(1293,108312969625746),(1294,65289927305007551975219255),(1297,69822948237334),(1303,51682885672982),(1306,8523849836),(1307,59380540940324),(1312,9335106465120168116248),(1313,8449581680390569140357),(1316,1139541012483932224),(1319,75566866754954021261688934),(1322,1044961022799683717),(1323,7010587004609114587238),(1326,572004985391734809),(1331,752158319288533062),(1333,60480052568134),(1335,454914145604149268),(1336,50583374045204),(1337,454916894383218713),(1339,50583374045252),(1341,53332018855961),(1342,6510092336),(1343,463926292795432998),(1345,391847256133091353),(1346,68726725189652),(1347,67626139820052),(1349,68726255214637),(1350,2251600032976984778332598683672619),(1351,9003002018100078518420),(1354,8389607521),(1355,8389402683),(1361,69827377741886),(1367,8523849820),(1370,68725651447876),(1373,131406605836410),(1377,14832099453),(1378,563009333223923780),(1381,9335137994715606622310),(1384,2576128491667288936085706539925510),(1385,130300517195796),(1387,864793391425880128),(1388,4686036000755170156599),(1391,14610114067294798987270),(1392,68725986992187),(1394,563007134804508717),(1397,563017030879158357),(1398,64684393799417097904922632),(1401,77380144785897670455730272),(1408,1053962173263904832),(1409,128657491853492),(1414,4686036000755170156603),(1415,1085478024403689568),(1419,563006585048506404),(1421,1153060609002873052),(1422,53332153114649),(1423,69823350923289),(1427,69825297129531),(1428,17614096549201299612075528564729053190),(1429,100063745957947),(1430,106114550341728),(1433,141304223744064),(1438,8892402629997260972128),(1441,2147688455),(1442,34636696854548),(1445,139104127189092),(1449,122604070322238),(1451,32439284260889),(1453,35737819144217),(1457,328780366661976081),(1458,262466260354309245034119086084),(1465,819754096751288383),(1466,69826370822199),(1469,572010483352526873),(1472,1004359347591520278),(1473,8389304379),(1478,8523849813),(1480,75566940623001157109194899),(1483,3984965149814021595204),(1485,572024229194113079),(1486,1022435876964696212),(1488,1044961022464073892),(1489,5192893615759578259755803716927584),(1493,105565599989805),(1495,604183656060523895077528502472),(1497,38387305919409498479984711),(1499,95668317397088),(1500,53330676473887),(1505,15637839972),(1506,3837377684775188897837),(1508,436896996301938708),(1512,1135006070667517997),(1515,75566866790984467414089906),(1516,4058752127208035762198),(1517,4058752127208505663558),(1519,941360630995689542),(1522,819742003801809045),(1526,3837386685927331012616),(1527,68725987065881),(1531,1024091),(1532,8389402715),(1535,391843406298685448),(1536,391851654649405465),(1537,3800421132487614578713),(1539,74356870965626973914816608),(1540,9445818464105330507878),(1544,8389484589),(1552,9335115478367811158212),(1560,119687235224564391571881990),(1561,207996898847158477818741964804),(1562,69825498669088),(1564,8389484645),(1571,8523849825),(1574,563003283963379743),(1575,3837386693623241170979),(1581,572024229798092847),(1592,1112518865903722660),(1596,463926292661215268),(1600,9445872506202085826686),(1604,1085497817693896828),(1609,69827176415279),(1613,1053968221517553861),(1617,15905841277),(1618,1053962173935091798),(1619,5192893615759615162255549243400368),(1620,7084410011900531949695),(1624,9076798001594171441305),(1627,563005484933226569),(1635,619044377030187124733630783666),(1641,12818325536),(1653,314473646127153998485709750338),(1657,69825498456095),(1663,999917878961954963),(1664,3837386685926861209608),(1674,47834259251231),(1675,1085486270942593169),(1678,138550545735777),(1679,837769594772398143),(1691,16912687228),(1695,436899744678412305),(1708,70124191539250138139795478),(1709,1044931881579372553),(1713,436895895246807060),(1715,9335137999664482746544),(1717,1139510220050669633),(1719,815235099330445336),(1720,138550612820022),(1734,59380608049219),(1749,1787968635558502404),(1758,8449599696438547390597),(1770,391847256401567769),(1771,3837283095438648614929),(1780,12282167320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2479771 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x83e19d83190ebd 0xc143018bf70eb1 0x1b3408e83430dda 0x942798ac484df) (w 0x1c62012c36b11d6 0x55c15142b186be 0x1d4c0cc80f2856b 0x1a14068845d0372)) (q (w 0xa7422186030c12 0x1af4012845f08ca 0x29dc45787db0212 0x962e684f706d6) (w 0x9440c80cf08c9 0x22ea012c4f706d6 0x7dc5388563094a 0x18a440c8b01019e))) (q (q (w 0x1f2416480a70c2e 0x230c01288b30866 0x216410d84f700aa 0x2e0410c4025856a) (w 0x68c17f81d7074e 0x3b43b7827b1506 0xe941cf88bb07ee 0x29c04e856281a3)) (q (w 0x22cc25584330f92 0x21c15e887701a2 0xb2440c88c302ae 0x85c42c802500aa) (w 0x26cc2008b00804b 0x29e1a685d506be 0xb7c1a98255075d 0x19ba068c12d05f2)))) (q (q (q (w 0x3ce0cb8b0106c2 0x231430580cf1509 0x944eb88190436 0x29a0dcc18b00aa) (w 0x7dc243889d072a 0x862053c5130736 0x300415b839503ae 0xfdc05383a705fe)) (q (w 0x22ec07688b3073e 0x140427d80f2814f 0xa0c12b4025804a 0x158c1cd819500c6) (w 0x178421980250f26 0x230c04380a70956 0x275c43b881900aa 0xb8415a818b0372))) (q (q (w 0x217c3008414804b 0xa8c1348cb70de6 0x1bd2031c2c909ee 0xfdc0998719052e) (w 0x1052053c9010b9a 0x9a4258843302ba 0x24ec15180a701e7 0x1f22031c21b00c6)) (q (w 0x1bcc15187910c02 0x3d401484f7196e 0x18e15a80630436 0x29e219828d0829) (w 0x2262099c18f15e5 0x32dc43e87e7046a 0x29c09980d109ee 0x4b410d82a304d2))))) (q (q (q (q (w 0x18c15a82c3094e 0x23404181dc82bb 0x32c099836306be 0x129c09682a301e6) (w 0x94031815d056a 0x5bc3ef40cb80aa 0x15c42d681db0686 0x18f41af82ff0b8e)) (q (w 0x3441a983af011e 0x8d40ab881705be 0x4b417c88150546 0x3d401487c71036) (w 0xaf4222408f8436 0x15403180cb011e 0x3022031c0250436 0xb24332408f86be))) (q (q (w 0x1eea065c0630586 0x18c07a80290c16 0x9406580550436 0x185c3e440638316) (w 0x10044b440cb83e6 0xd341af85d51366 0x12b414240d1906e 0x30e45fb85a881e7)) (q (w 0x20c0ce886706fa 0x217c07d811d0ae2 0xa8c11a80f310ae 0x154031885b0f9e) (w 0x199443882b5004a 0x3ce164838d054e 0x3cc41887c704cd 0x5bc59440fb804a)))) (q (q (q (w 0x15ac27286c902fa 0x1bcc08e86ed080a 0x3ec30587c71036 0x3cc4188055004a) (w 0x219a079c0f3068a 0x55c043805317fe 0x42442f82a31136 0x2bb207dc1791686)) (q (w 0x226c0ab808700a6 0x3ec37288990546 0xd245a183090602 0x4240bc898b16b6) (w 0x7cc0db809c81f7 0xa8c1348157014e 0x27608480fb0956 0x23243c180e101a1))) (q (q (w 0x10143de86c50cf6 0x2d0c60886ed05fe 0x96c12e898b16b6 0x741cf834904b2) (w 0x3ee151815702f2 0x10ac0cb839b0ac5 0x10cc0ab835f0902 0x171c6c6851e8267)) (q (w 0x3ec1d284ab0266 0x1acc1518157010e 0x116404e860b0062 0x3cc084805500c6) (w 0x1b940a24031804a 0x21c41518157010e 0x1b940b2409d8212 0x274031415d854e)))))) (q (q (q (q (q (w 0x34204ec0f30062 0xfe0ab8259007e 0xeb41d38b810699 0xb7c01f833f05fe) (w 0x24041cf83f7028a 0xa8c0ab801d0212 0xf2201fc93b01da 0x10cc0998135133e)) (q (w 0x3b401f84ab0bc2 0xa8c0ab80871276 0x21c4359809d02f2 0x42402a80630062) (w 0x2802018c02501e6 0x215c34d853d01c2 0xfdc41a82a9075a 0xbdc42d885f073e))) (q (q (w 0x21c06588670546 0xbfc11c82a302ae 0x42442a898b0692 0x2fb4158403f82f2) (w 0x9bc30080530136 0x21f443a85cd12da 0x8e45a18879110a 0x1b940bc83491316)) (q (w 0x55c04380cb057a 0xfe084803f0546 0x219c191867d1a29 0x21c4c58a8b0dda) (w 0x96c12e82a302ae 0x182c08487cf133a 0x2c447b409d807e 0x54c0a780d10906)))) (q (q (q (w 0x1bb419186c50cfa 0x96c12e898b1686 0xe7c1a4896d04b2 0x55c3058179003a) (w 0x147c15e88788163 0xe9425581330b8e 0x27435984590162 0xfc1518157010e)) (q (w 0x18c02a80250062 0x21c2012c0f30212 0x62c01880251ae2 0xc616f820c804b) (w 0xfe2e285c70321 0x92031c36302c5 0x18442f409d8696 0x120c20183950cfa))) (q (q (w 0x219c0768a2f03da 0x1f3c1c78513025a 0x29a030c81310aa 0x268c42f84030956) (w 0xbe45358867072a 0x1841d383af0c7a 0xb7c127803f1026 0x9cc17282cb05ce)) (q (w 0xfdc3d7403f871e 0x7e4125806d194a 0x2840db87470cf2 0x9cc1c7856d1a2e) (w 0x7dc1cd824f026a 0x8bc3e140618872 0x219a036c7470cee 0x2c602a885f07ee))))) (q (q (q (q (w 0x1b405884ab0721 0x154046843900c2 0x4d41628273071e 0x1861cd8025049e) (w 0x217c433839503d9 0xb2c289806100c6 0x186012824f058a 0x1054219800f0ad1)) (q (w 0xb1403083a70162 0x3e0128273071e 0x217c20184f714dd 0x124c2528813014a) (w 0x1a7431e8a6b0726 0x4b40e483af074e 0xb14127800f05f2 0x941c780550596))) (q (q (w 0xbf2007c025069e 0x27400782c5007e 0xafc02a80250546 0xbe40b3400f804a) (w 0x18612782a2807f 0x62c00780890049 0x23402380a8801f 0x11e1a68146804b)) (q (w 0x26dc2a78153020d 0x20e45cb811306e2 0x60453e825b04ba 0x1b942788ad680db) (w 0x2a6462809d90b2 0x3a058c6e51125 0x1cbc10d40a98152 0x3460a9825e8197)))) (q (q (q (w 0x2ee45fc8d3f04bd 0xd244bb823909e2 0xb241c640f38302 0x1dd4304860301e6) (w 0x41c0798344820f 0x3ce3ba86030c12 0x152083c2091605 0x3ce054800f01e6)) (q (w 0x3ce0798d371061 0x2a407987d3001d 0x61c0ae83428267 0x4cc4388d7110e2) (w 0x2a600780a901e6 0x2eba029c0530eb1 0x172442c40f38972 0x1ea20a2c0a90267))) (q (q (w 0x3cc17c836d0336 0x3ce355800f0106 0x265442e8bd708f1 0x11442541478d56) (w 0x215c26c83430692 0x171c35582ef0e0a 0xac42b881810042 0xa8c2e4862706a2)) (q (w 0x1540548a0b028a 0xb0c33240a9801e 0x53e3e98812828b 0x12842e1807508ed) (w 0x2b9203ac6b30896 0x1b2c36484ed05a6 0x2c5c37686f3036a 0xd0a0aec5c70c16))))))) (q (q (q (q (q (q (w 0x9c09e4167837a 0x88405b837709be 0x60451b89d10c1a 0xf3c32440278086) (w 0x162c0eb83770b5a 0x6c40da821f03f6 0x1bdc3c587bf004e 0x96412e8adf0cba)) (q (w 0x1942f083090616 0x171c05183430692 0x2a40c080430ae2 0x3c010845900aa) (w 0xe3442d87cf0546 0x9c6698046804f 0xd44505800f0302 0x2d6c0e540278546))) (q (q (w 0x1804403418f84b6 0x23406483f104ae 0x4fc5a28153052a 0x63c42a832305ee) (w 0x10c2b885c70146 0xb3c08982ff008e 0x26745d5825b04ba 0x9c40987cf10b6)) (q (w 0x2a40c082a306a2 0x3c010845900aa 0x53c43840279416 0x2a40078027028a) (w 0xeac248810e804f 0x180403640a38366 0x107c02386790b8e 0xd242a782ff04b2)))) (q (q (q (w 0x13ac40d87c70686 0xd44505818101ea 0x52c05781fe80db 0x4ec09e80451b1a) (w 0x28dc0d981b5043a 0x171c2b881810686 0x31c0a58136815f 0x18543c481470c6a)) (q (w 0x1c141bb83650c4a 0x136427780450b16 0x87412d825d015e 0x28dc1a48343036a) (w 0x2be0c085710b8e 0x10ac08a815f0a7d 0x2d40b4808d00ea 0x11c4bd83b104d6))) (q (q (w 0x282c2f0834d06be 0x141c0bf40c986a2 0x9640f187050ce2 0x32405783490c02) (w 0xd44164806d0436 0xe940c08a0b0d5a 0x9a036c2a30bc2 0x32c00a40c98592)) (q (w 0xe940b340cb88b2 0xe940c0815d01eb 0x37c1df41158196 0x152c17f8513057a) (w 0x37e1a6818112ee 0x3346d541378eea 0x3b45e48adf021e 0x25dc15e888f0616))))) (q (q (q (q (w 0x20c449d899d04ba 0x1d409b84f11012 0xd341af897b016a 0x604065821b022a) (w 0x1532065c5e1074a 0x96c12e851d124e 0x24ec06f899d09be 0xd7c4bd80b500ea)) (q (w 0x20c43ce80f5069a 0x182c302880911d2 0x1b406480cb0c1a 0x2a40c082a30bc2) (w 0xe940078055004e 0x1d6305877480db 0x10c3c88459015d 0x11c17f8112815f))) (q (q (w 0x32e15183511416 0x8c26c878b1861 0x180422c821f0e0a 0x1e4440f83490686) (w 0x32c02180af0fce 0x60450586ad06a2 0x3c02a80270152 0x2be15180c900da)) (q (w 0x32e48087d3103d 0xf74077836f0145 0x152c2a684df10c2 0xb7c18583bf0a26) (w 0x20c415e8165111e 0x36343ba82ff1012 0x96c12e806b12ee 0xd342e6818114fa)))) (q (q (q (w 0x54c3ac40a38086 0x25dc20f854d084a 0x96412d825d0ce6 0x181440488e914fa) (w 0x28c300860d0c16 0x32c02185d506be 0x15415180c9015e 0x3c01380a90302)) (q (w 0x10e42c802780da 0x10a036c0751189 0x2542a440438592 0x1d743d580570a56) (w 0x6cc0ec800280af 0x1a1402b874d0ea6 0x1e8c221846109b6 0x21dc1b883750222))) (q (q (w 0x22bc15e8b1d13b6 0x1f6c42c85c702f6 0x206400780cf09d6 0x15405483a50086) (w 0x5a444e4003804e 0x17e41d683b10ce2 0x2a3c353891b0e06 0x282c2f082f90896)) (q (w 0x183461940a386a2 0x131416881610446 0x1f6c02a813b0a92 0xddc0b040af82f6) (w 0x1e2405784df09de 0x1d240338093012a 0x90c06681d9086a 0x2f240d187a5021e)))))) (q (q (q (q (q (w 0x22bc3ed80ed1baa 0x2d5c13d857102f6 0x28a04ac0550b8e 0x22ec35682a10532) (w 0x86c1cc8877012a 0x3c42c82a30006 0x2a41d280431032 0x9c42c82bd004e)) (q (w 0x3c02a80a900da 0x9ec2184003804e 0x94443b88930b82 0x5a404683350662) (w 0x11c13583b105fe 0xd7c1a68a0b06a2 0x2064001806d0546 0x9c054800f0086))) (q (q (w 0xa241ae400380aa 0xeb417f81ac811b 0x246c2fc899b0bc6 0xa6423c86a709b2) (w 0x282c45787db0542 0x112c17c83990d5a 0xe641a8802b04f6 0xda41b28a370366)) (q (w 0x2f42e685710b16 0x25642c88190546 0x1e543b4851507c1 0x1f6c51b858b0366) (w 0x17342b888bb178a 0x2924382891b0bc6 0x22ec25c841b0172 0x1ab4015817b012a)))) (q (q (q (w 0x2064539821b0732 0x231415183511416 0x10c42c800f00ea 0x15405480031166) (w 0xaf44ba4095804e 0xec40b484530876 0xd8417682f9075a 0x282c38285071236)) (q (w 0x29cc10d88590d5a 0x25430080431032 0x22cc03a88c506a2 0x15400780a90006) (w 0xb6a051c2a3004e 0x9040768c4f030a 0xaf40708a7f10ee 0xe542b885cd0fb6))) (q (q (w 0x183430280a31176 0x2064007802b012a 0xc459804310b2 0x10e01380550152) (w 0x20415e82ed0671 0x227404784010876 0xd4402383b102d2 0xd7c2ea834d1416)) (q (w 0x2164021806d0546 0x9c00180550152 0x9e1658003801e 0x2c0a021c07510e1) (w 0x804093404786c2 0x1fc0348a8700ce 0x13ac0d380cf06e2 0x78c023406982f6))))) (q (q (q (q (w 0x2f2443340478ce2 0x51c0c480c70942 0x11c381861507fa 0x67a036ca0b0bc2) (w 0x2d940d6813b00ce 0x2c0c26c85e31336 0x216c3e781e30e0a 0x3ca033c6ab04f6)) (q (w 0x19c38183fd089a 0x1d3c036885f00d6 0x9d41b2827302f6 0x21545ab806910ca) (w 0x162c51b81b3036a 0x216c40985c70ae2 0x15400780270f9e 0x215a034c0031416))) (q (q (w 0xc034806d85d2 0xdd405b805680d3 0x33c4ed807f0222 0x5ec2758a7313fa) (w 0x19c0d9821480af 0x11c2f0885f0056 0x2d5c02b886504ea 0x5ec42d8a0b0e9e)) (q (w 0x1b4306860104e6 0xc409885500d2 0xafc007802700aa 0x15402182a30006) (w 0xb140014027801e 0xa8a013c0270057 0x9cc04f4057805a 0x21ba033c35f1202)))) (q (q (q (w 0x10c0138003005a 0x9e015800f00aa 0xae01382f50005 0x21c2021c0670545) (w 0xbc4001402b8056 0xae013802b00cf 0x9c1738a9710ad 0xe015800f0006)) (q (w 0xa007c2e710ad 0xeba001c02700ce 0x9e17c833b06da 0x18f42a38bb314d5) (w 0x178433c8671083e 0x1804306885f09d6 0x1cec51b8c7901de 0x15401685c70016))) (q (q (w 0xa015c2730006 0xa033c60b146a 0xcc4ea4069988e 0x18341e9406d8006) (w 0x28dc077802b0046 0x21c401685c710b6 0x154001803310b2 0x13ac06787608047)) (q (w 0x3943d0402b82f6 0x215c3698a2304f6 0x6cc0da802b05d2 0x30d42b8885b0f9e) (w 0xb4036881302f6 0xcc42c886f10e2 0xae001800100aa 0x215c18b827b0555)))))))) (q (q (q (q (q (q (q (w 0x8c30680b305d2 0x1f3c0158a3701de 0x5ec61a857110b6 0xb42e3806d1026) (w 0xcc42c886f10e2 0x2162011c0550006 0x21540018033057e 0xc02a89ef0046)) (q (w 0x21bc0058bd08047 0x8e00180550046 0xae00185ed0592 0x1b6067817b1ac5) (w 0xb1c011402b8056 0xbcc41840758056 0x311c015802300ea 0x2a32015c06d0006))) (q (q (w 0x148c5ba8517047a 0x108a03ac9c104f6 0x1fe01180030066 0x5842738373000d) (w 0x39410284490ed6 0x288c29186870406 0xe64369827b062e 0x15c43ed88af0006)) (q (w 0x5ec61a800100aa 0x1d41cc40078006 0x1c09888b300d6 0x8c02a80011176) (w 0xac10d807f02f6 0xc01988c5115e 0x8c0018033017a 0xa8c0348023058a)))) (q (q (q (w 0x85c1628022800f 0x19c00380030066 0xb7445d400780aa 0x1b42f6402394ba) (w 0x19e17888708057 0x132c035c46f0925 0x2c003806680eb 0x14042178ba280ff)) (q (w 0x1fc10b408f8e7e 0x1fe15180030066 0x23c42b8597020d 0x1c001849f05ba) (w 0x2974007408f8baa 0x1c001808f10ce 0x1c16e800e811f 0x1c2c600400f8006))) (q (q (w 0xe540288095890e 0x23c007886701da 0xbc442a800310be 0xbc440982bf000e) (w 0x29a007c2a3000e 0x3c25581631576 0x9a4001807f0d8e 0x3e151873f000e)) (q (w 0x1c4409181250ecd 0x23e343814d05ae 0x1fa2007c2cb001d 0x41442c409f816a) (w 0x241404d8dd68147 0xd0c08e8bf70692 0x1542e38571008a 0x30e40f840a78006))))) (q (q (q (q (w 0x216c0c18c5b164e 0x219c42b80a310b2 0x171c2b880030d8e 0x17b402282bd00aa) (w 0x1542e380030ae2 0x18fc0bc80a68147 0x216c42f839501c2 0xc2b8886710b2)) (q (w 0x28e05186e500aa 0x3fc67f811b16a5 0x215c1838858814f 0x2fdc02940a98006) (w 0x1140bc811d021e 0x217c18885c70ae2 0x17b402a885910b6 0x324c31f82bd0006))) (q (q (w 0x38c289870d1546 0x127c36089b90c3a 0x28c00180830d8e 0x11600185ed000e) (w 0x2b0c01780a70fc1 0x216c5868857040e 0xc363800710b2 0x1754134849f03ca)) (q (w 0x432017c007057a 0x2abc0fd804f0022 0x38c06082e30452 0xab417f80a914ae) (w 0x86434d86a30c7a 0x794017839f1402 0x9a402285d5057a 0x17b403f80070546)))) (q (q (q (w 0x224a008c003001e 0x262a011c8770046 0x252011c0231a3e 0x21dc1ca80e101da) (w 0x2152017c8b31176 0xc2f6885912a2 0x8e3728022808b 0xc2f68007008a)) (q (w 0x562008c00f0022 0x139c339878d0c7a 0x2fdc61c811d0c02 0x216c0018055146a) (w 0x10cc1d2800704d2 0xaf403c847d0bc2 0x14843bf823e808b 0xab42d6870d0332))) (q (q (w 0x180c30486730c7a 0xd944e8858b0c02 0x15c42e381350782 0x14e00186c700aa) (w 0x43a04ac00f05c1 0xc4444d80e30126 0x262c4ce85850236 0x215c3e7800702f2)) (q (w 0x14c42d8003161a 0x25415e886710b6 0x9a403f82a7008a 0xc00785ed000e) (w 0x442f084ab0866 0x9ec04740458546 0x216405886c7062e 0x11f4003845910ee)))))) (q (q (q (q (q (w 0xc02a80790ae2 0x12fc1fa82d280a7 0x1804375858b05aa 0xab431e863f0ce6) (w 0x1b1c42a8b9b061a 0xc02a85c70ae2 0x262c3728d1e811f 0x14c047c08f0127)) (q (w 0x1c134845900f2 0x10cc1d280030bda 0x1b9442c40538bc2 0x22ec43b8a5d1126) (w 0x23a03cc0070006 0x23e0018459000e 0x219c42a830d05d5 0x1e404780930bda))) (q (q (w 0x10cc2f0804500a6 0x9a42f68011074a 0xc00780070546 0x116161801180fe) (w 0x44029c2c910b1 0x1a240a04079801e 0x112c2568cb11102 0x144c5b98aa2811f)) (q (w 0xc0418ac3011e 0xe3442d8ad8811f 0x23e04780938006 0xe34433830d0121) (w 0x23c04980030d8e 0xa8c03f80790592 0x7ea03cc0450022 0x171c4e881b114ce)))) (q (q (q (w 0x8ac012408f8ae2 0x4bc3618bb71952 0x2c0c27d89e30dce 0x215c104814901ee) (w 0x10cc1c687cf046a 0x1cf41ae80d306f6 0x11402982c9011e 0x3c587839306ca)) (q (w 0x178402a807f0006 0x285c1c1800704d2 0x1e415184ad00ca 0x25c47f400f8022) (w 0x965c6821a8023 0x89c10b8003001e 0x21c2022c00f0006 0x14e022800705ea))) (q (q (w 0x1c1738b8310ad 0x21c2029c053008a 0xbc402940558316 0xbc2029c045000e) (w 0x3c4328045000e 0x116034800f80a6 0x1c02280671189 0x14e00382f5008b)) (q (w 0x14c02280070265 0xc6238032800f 0x1624001c007001e 0x3e1058002800f) (w 0x127c0e680c51679 0x1bc2898b2d0ace 0x30443008ceb0ea2 0x136427c84e5146a))))) (q (q (q (q (w 0x1b1c623873f0dde 0xe842e981750d5e 0xce00182a3001e 0x64433b841f0709) (w 0xd7c1aa81e704ee 0xe842e981750066 0x293a019c0030546 0xe84357849f049a)) (q (w 0xb7c52740458006 0xc1d086af050e 0xd3413f81aa80a7 0x103c3a282070fc2) (w 0xe8435785d314aa 0x54433288570006 0x196084885910aa 0x1abc0e6896f080d))) (q (q (w 0xcc03280030d8e 0xd7c1c4863680cf 0x101c2ce8587070e 0xe8435785d3039a) (w 0x132034c003069a 0x1f40ba835f1366 0x1be001834d0742 0x11345c8827d06b9)) (q (w 0x1bf438a81e90676 0x1abc2e98a550e82 0xc0e8834d0742 0xbea03ec10900f3) (w 0x1db4034839f00a6 0x194033807d0006 0x1c7c4ab40338066 0x254446240538006)))) (q (q (q (w 0x83c2934065911e 0x167432b839f070e 0x1abc2e981cd00d2 0x194033c0030742) (w 0x224462801d00a6 0xce084803310e2 0x14e19d83191605 0xc357841910dd)) (q (w 0x204c165866500cb 0x1f616280698066 0x23203cc5ed00f1 0x734033859d0516) (w 0xe8435785d314aa 0x17b440c80790006 0xcc034807d0592 0xc35780e88067))) (q (q (w 0x1a615f803280cf 0x21bc022807b0fd9 0x2c3402d88571586 0x204c00e87cf0742) (w 0x116001806510b2 0x21bc001835f0825 0x21c403482c3008a 0x1abc00140458066)) (q (w 0x1a62ef800280cb 0xa03cc3810005 0x1ac4001407d8d52 0x2260e6800280ff) (w 0xa046c61f0005 0xa6c001408f8bba 0x24e2be80028123 0xa04ac57f0005))))))) (q (q (q (q (q (q (w 0x166400140978b36 0x29e1c580028147 0xa054c3870005 0x188400140af8c5e) (w 0x2ce2ed80028163 0xa05bc1cf0005 0x167400140b9837e 0x3063098002817b)) (q (w 0x2d2a062c1290005 0x1c1eb40c9800e 0x33628880028197 0xa06fcb1b0005) (w 0x174001408b8116 0x396638800280bb 0xa074cc890005 0x326c00140ef84c6))) (q (q (w 0x3d6234800281e7 0xa07bca430005 0x18ec00140ff8c32 0x41e6b38002820b) (w 0xa084cdbd0005 0x1bfc001411193f2 0x46e3848002822b 0xa08ec8010005)) (q (w 0x9840014123998e 0x49e003831a824b 0xa094c7510005 0x195c00141319842) (w 0x4de003831c8267 0xa09dc6b70005 0x101c001413d8742 0x5061198002827f)))) (q (q (q (w 0xa0a3c7d10005 0x119c00141499742 0x1e0038bc28297 0xa07cc0f90005) (w 0x233c00140498092 0x5463678002829b 0xa0acc9e70005 0x104c001415d87b6)) (q (w 0x5863aa800282bf 0xa0b1c3b90005 0x5cc001401b8036 0x5a6159800282cf) (w 0xa0b9c5bf0005 0x844001417f88ae 0x61613c80028307 0xa0c4c28f0005))) (q (q (w 0x1bf4001418f8aca 0x65616080028323 0xa004c0090005 0x50c00141978c5a) (w 0x66613e80028287 0xa0cdc1c10005 0x1e7c001419f86fe 0x39e07380028347)) (q (w 0xa0d3c2130005 0x1df400141ab88e6 0xf601e8002835b 0xa0d8cacb0005) (w 0x1ec00140fd81fa 0x5d60ba800280f7 0xa0d9c2470005 0x77c00141b5881e))))) (q (q (q (q (w 0x6be0d78002836f 0xa0dcc90d0005 0x35404f4003854a 0x7a405780c4813f) (w 0x36c04f40af81e6 0xcc15e8044813f 0x3e00782a28067 0x4fa022c6e70309)) (q (w 0x3160328a350c02 0xe7a06dc07b0545 0x55c037804d055e 0xa8c09e817506be) (w 0xa8a037c16b01b6 0x1ba4019408f811e 0xc9405688e482eb 0xb7c353801d115e))) (q (q (w 0x23542eb844b188e 0x4f44a18963112a 0xd6c1ac835700ca 0x6160ba88791036) (w 0x316062808910b5 0x1be0c2806f02ea 0x50601981410545 0x293c00e805710b1)) (q (w 0x4f400d806510ce 0x22442a80010112 0x5d402b85ec82eb 0xfaa0a0c0330282) (w 0x57425581470b1e 0x51e281806502e6 0x50601981410315 0x161c07e836d073d)))) (q (q (q (w 0x65405f811f0762 0x255c1aa835f0baa 0x169208fc34d027a 0xdc0d2829f03aa) (w 0x3f4226899502fe 0x1e40b981b10266 0xe1a8800281fb 0xd3403780fd0546)) (q (w 0x4ce0a0803301fb 0x74457802d11c9 0x4f400088d5149e 0x1bc474801b00ca) (w 0x62c099881b10f2 0x3f4099806f11d2 0x6037813311d2 0xcc016c01b0355))) (q (q (w 0x224094406f8002 0x1bc06288e881fb 0xa8a016c001005a 0x4037c15f06be) (w 0xb2442d4001805a 0x2016c0330002 0xb2c00040338586 0x11407b83e4818b)) (q (w 0x116032844d04fe 0xb7c19280ad0545 0x175c4e9806a815b 0x3dc000813d0946) (w 0x128c2eb844b008a 0x462022c001027a 0x215a035c3cb0492 0x3a07bc855143a)))))) (q (q (q (q (q (w 0x11400080c50cb2 0x7d2022c1c3005a 0x11208cc1a90b1e 0x2eaa022c0010592) (w 0x293c12286bf0526 0x3c00d8065027a 0x3e000802d0a06 0x5440f080b900d5)) (q (w 0x1941f4847507ca 0x1ae0b58001095a 0x4fc09d8a1b0261 0x4f40b5806b0232) (w 0x424005823700ca 0xe7c0008503095a 0xb40228147001e 0x69c000400f818a))) (q (q (w 0x114001886e808b 0x4164802d001e 0x3f415140018066 0x3e68e800380fe) (w 0xb637382870d4d 0x25b441f889f08a2 0x100c1f380b10182 0x409e86c715d6)) (q (w 0x18042eb8d1d00fe 0xb44554033801e 0x1754074818d08a2 0xa8c2eb807f027a) (w 0x34740078033111e 0x18443008002801f 0x40fe80f109d2 0x2312007cd1d001e)))) (q (q (q (w 0x15c007402d838e 0x8601088588067 0xa8a019c0010066 0xcc022c13d0116) (w 0x4432400f801e 0x2b8405688568067 0x3c019834d10e2 0x1ae4fe81368067)) (q (w 0x227a019c0570065 0x47a02bc96d0e5e 0xb9402b8043074a 0x1fc00180010c02) (w 0x2baa007c033001e 0xd9430084e90b42 0x3a021c0bd0146 0x82007c03305e6))) (q (q (w 0x52019c00f0002 0x410d813d0086 0x3c0b580890592 0xca007c03300fe) (w 0x2162007c00f008a 0x55c0b04033888a 0x40a021c2a306be 0xd3409e835f02ae)) (q (w 0x55c0b180be808b 0x114345813d06be 0x45c68864808b 0x3c030405790e2) (w 0x184332804280c3 0x1052021c057001e 0x15e39f82731946 0x10cc08e80490099))))) (q (q (q (q (w 0xd7c2ea8157008a 0x328c0014045827a 0xb1401640038086 0xe02180010006) (w 0x3c00180450545 0xafc001c00f0316 0x86c5c688c4801f 0xb60008019001e)) (q (w 0xb0c016806f0005 0x4e442c402d8006 0xb0c000800f005a 0x600182bd0006) (w 0x1a6c351809312d1 0x332007c6950007 0x992016c69b0d16 0x329c28640438122))) (q (q (w 0xcb45f280ea808b 0xd54022802706da 0x3bc1398c4705f2 0xa8c034819f0942) (w 0x219409b8854808b 0x11442d87cf1026 0x562022c2bf08fa 0x67c06a81b90112)) (q (w 0x114250844b0186 0x22543eb806a8093 0x13654b889f10ea 0x1344128b83102d) (w 0xaec024804505ca 0x4dc4974045808a 0x12425081108093 0x1a415d81af111e)))) (q (q (q (w 0x21c4474880908fa 0x402022c0451062 0x215420f80ed133e 0x1e40bd838510ce) (w 0x180404b40498002 0xafc0248812809b 0x219a024c069008a 0x204c27880a514e2)) (q (w 0x21c4022804910ca 0x36c022c2cb058a 0x24b402280568093 0x126557804909ee) (w 0x124c247802d0545 0x9c01f869d0632 0x4b417c81ef045a 0xb6022838f094a))) (q (q (w 0x1cc2b489cb066d 0x99402e8b2d0162 0x10cc021838f00c6 0x11413280a1008a) (w 0x4151802d026a 0xb616288710092 0x9d409881e3001d 0x6c03e873b011a)) (q (w 0xb403482a3001f 0xdc148404380f2 0xc24786a701fe 0x128427f850700ea) (w 0x112c077819f0d82 0xde03c801b00fa 0x10c409806d10c9 0x2945e488548087))))))))) (q (q (q (q (q (q (q (w 0x10c179802c808b 0xb6165802d0316 0x6dc007846d01ed 0xb4151808f05d2) (w 0x347443281c30896 0x6ec051400f857e 0x107c01e4043812a 0x32439d84a914f6)) (q (w 0x3e0078d1d0546 0x2fbc42b85130061 0x21bc4098355152e 0x130c541404990e2) (w 0xbe454a88670cfe 0x217c40988550092 0x3c000802d10e2 0x25a024c2cb057e))) (q (q (w 0x9c433405781e6 0xd840238b03008a 0xf4338834b07fe 0x1d3c046808f04e6) (w 0x204c02481b7001e 0x3e16582bf0546 0x1252013c0b90299 0x180405d8b3d1576)) (q (w 0x17ac51a803901ba 0x2194032849f0896 0xb2c37784d909ee 0x23c00588710d8e) (w 0x401680830546 0x1c201ec00f10ce 0x94c0f58231001a 0x13c0fd82bf0096)))) (q (q (q (w 0xd9420f8439076a 0x4940a186710346 0x24439f808f0236 0x2d8a006c00104da) (w 0x1c2c028404582ee 0x21541ca8c0103da 0x4016885f1026 0xf6165803d057e)) (q (w 0x482006c00f0019 0x13dc022885704f6 0x2194052803105fe 0x67409682f9007e) (w 0x1f3c42d838f0106 0xc6000802d10be 0x7b45ec82ff00bd 0x219c1ca80ed1802))) (q (q (w 0xafc42a800d0062 0x23c13981a300a6 0xb442f88130b96 0xa8c007803d071e) (w 0xb2c00780550002 0x24ec0058938801b 0xb65ed8000801f 0xc82006c2c50019)) (q (w 0x121c11d81db02a6 0xc60768c031802 0xe546ea80ed0255 0xb3201ec0010b96) (w 0x340b3403f801a 0x10ec04080848093 0x45405481ad0ce2 0x49408d814304d2))))) (q (q (q (q (w 0x404780650122 0x13e00688588097 0x13c42d87cf00b5 0x3437483e30096) (w 0x34046ad837c8097 0xd742b78c0710ce 0x10c1b280a70146 0x46c004814304d2)) (q (w 0x172c04180650122 0x4047807b10be 0x11fc0dc802680a3 0x127c60380390a5a) (w 0x194360844b0966 0x4047807b0106 0x9745688004804f 0x183c0138867133a))) (q (q (w 0x216c3e78c110dda 0x1440278ac318b6 0x1ec42f86c7007e 0x3400085ed0096) (w 0x9e0da8280800b 0x31c05580410215 0x141c05b80670fc2 0xec0918003012e)) (q (w 0x215c12d825d0622 0x1a9c58f899d0226 0xdc360844b0312 0x6c03282a708fa) (w 0x17b4013801d030e 0x18f40834003801a 0xd2412c825d1086 0x15341f8841f19e6)))) (q (q (q (w 0x9c00188670a36 0x61c046803f011e 0x2c02787cf10b6 0x342f6800510e2) (w 0x16019821a8007 0x37a001c00d0006 0x1fc07c891b00ee 0x311c00188c5001a)) (q (w 0x2dec4474027801a 0x3646b84033857a 0x9c6b58032806f 0x3400185ed188e) (w 0xaf42f5802e804f 0x414051809f0ade 0x2abc51a84d90c02 0x4006808900fe))) (q (q (w 0x1ec00185ed011e 0x34013800b118a 0xc15e8022805f 0x342f6802700f6) (w 0xc4443c88b48047 0x262c1a48b43061a 0x3cc25e82bd02f2 0x28d4300860f012e)) (q (w 0x22401785ed0046 0xc03f80f9011e 0x25444474023801a 0x8c15e800d0bda) (w 0xbc013800b0006 0xc015821a8007 0x9410b4023801a 0x3400180190046)))))) (q (q (q (q (q (w 0x3404e40038546 0x2ccc2e480468033 0x64446182690122 0x8e0068143011e) (w 0x55c0ce83ed0ce1 0x15bc01188c50032 0x45405180831166 0x23c048800300ca)) (q (w 0x446182690286 0x13dc10b4019801a 0x86c06789db08ca 0x206408d83650032) (w 0x116a00cc00d1186 0x172c26b827108da 0x20c459812f10ee 0x29c07987b7057a))) (q (q (w 0x3940b4875300f2 0x183c2898105012e 0x1b243798bef0c02 0x224449867f0d8a) (w 0x2a5c54a8bf901f2 0x230c457804f09e2 0x4006808f00ca 0x9602488c48047)) (q (w 0x6440c800d0046 0xc2011c00d0006 0xe542e587db007a 0x21da013c00d0002) (w 0x67445d802705c2 0x55c03d80831166 0x230c40c80030046 0x25a011c001001a)))) (q (q (q (w 0x23c0278089063e 0x2684462808d019e 0x230c40c80230436 0x56c1d74027801a) (w 0x55c20a80e5113a 0x2b4c00684330166 0x6cc0f4833b03ee 0x13c03f80f90112)) (q (w 0x206410d80cf0006 0x90432e402b801a 0xea40b685ab0b5e 0x1274071810d0216) (w 0x181c21e86810ea6 0x119400984610c1e 0x2a1417c812d008a 0x20c2e58a710c46))) (q (q (w 0x33c27b802b0326 0x8c10d8027042e 0x1f6c45780030032 0x3400088c31032) (w 0x27c5ce80ae8027 0x574255819b031e 0x6600681c500f2 0xb32011c4ab0221)) (q (w 0x492013c00d00a2 0x4a015c11b17be 0x1a404b402f829e 0x2407a81228063) (w 0x37c64081430236 0x65c001886f06a2 0x4c00d8813003a 0x6e03c80308013))))) (q (q (q (q (w 0x26017800910e1 0x26004802710dd 0x11a013c35101bd 0xc61a880270a0e) (w 0x96443780c9011e 0x204c0098003133a 0xbe017803390e2 0xe5431e85130059)) (q (w 0x219c10783ad075e 0x21c0d182ff0b96 0x1ec0ab898b10be 0x96417b886f011e) (w 0xbc001899d0cca 0xcc00980090dd2 0x14409800d0002 0x74c1a14005801a))) (q (q (w 0x142e487d30302 0x6f44bb40098026 0x6c05a814b0e06 0x14044818300d2) (w 0x41d280130fa6 0x66409784d6805b 0x278c25c82f906da 0x19c05380f3089a)) (q (w 0xc16f800500fe 0x3b43688d58805f 0x12f4267852b05c6 0x13640a4850d0a96) (w 0xb7c37b87b1005e 0xc6b882fb16b6 0x14044801d0302 0x4c4bb82ff1012)))) (q (q (q (w 0x96c12e8037001a 0x23a44808a7d04b2 0x3e4047802d0302 0xa8c002807f0fa6) (w 0x15a004c0130012 0x241a8808d1902 0xa8c044808f01f2 0x26002807f0006)) (q (w 0x17244188a971add 0x6a016c009000a 0x6e00280890f66 0x9742108c4d0eb1) (w 0x153c4bb86c904b6 0x207c54a8bf90692 0x206c0c084f10036 0x4c01680090f8e))) (q (q (w 0x3e452080268037 0x1403f8003105e 0x26004801b1062 0x22ac44781651ba9) (w 0x9e1ec88988037 0x21d41ca84c3024d 0x172c5fb88951142 0x179c065402d8002)) (q (w 0x8d44b684f9110a 0xb436689eb1656 0x67415e86e5004e 0x2fdc0bc8b430106) (w 0xc00280191316 0x9e00080130012 0x4c15e86e50035 0xc041819d1276))))))) (q (q (q (q (q (w 0x17240048019004e 0x261a00dc001000a 0x4c00288c9080a 0x19ec0708884804f) (w 0x18f430086ed01f6 0x7dc1d783a701ca 0x3e40d1820f03d2 0x1fc04482bd011e)) (q (w 0xbfc1a48259000a 0x55c04380271316 0xa8c03d8b430006 0x2400981790036) (w 0xf4200dc00d0002 0x76c18587a5003e 0x43c085823b03b2 0x223c0768c031802))) (q (q (w 0x172c1ca880911d2 0xa8c008800f0016 0x67415e800102f2 0x1400180230106) (w 0x4c00d801d0012 0x55c015400f8002 0x6744138395105e 0x6440f80030106)) (q (w 0x207c2e58001000a 0x2400780050032 0x13e437740118002 0x5f404c87590986) (w 0x304420281a102de 0x209c1a2800117ee 0x1ec041881f033a 0x206c0018011105e)))) (q (q (q (w 0x3c00480290f8e 0x132001c0010026 0x2ad4379808f06ca 0x86c002808909ee) (w 0x1d8a004c00d0006 0xa400a8de90c82 0x4c00b80050012 0x342001c00d0006)) (q (w 0x8e43ba899707e6 0xd242a786c90136 0x6045fc8a9512ee 0xa002c04f09e2) (w 0x14004c00d028a 0xb2400140058dd2 0xa002c005001f 0x140124011871a))) (q (q (w 0x144384013801a 0x25dc1868030800b 0x440478a7d04b2 0x21bc002808d0026) (w 0x6b40794005801e 0x12b403280e70286 0x23c0048003000a 0x144378065022e)) (q (w 0x4600281550006 0x1c3f080910085 0x35c032886f0012 0x554001801101a6) (w 0x84002c00f000a 0x5c40fd4007801a 0x40a18059006a 0x71c42c40018006))))) (q (q (w 0x4112812502ae 0x23c134811b000e 0x3400282a30122 0x1e010800a8003) (w 0x199400082c30005 0x1c00182c3001a 0x3c002800d0546 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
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
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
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
  intro h14 h26 h28 h44 h56 h58 h59 h60 h64 h84 h92 h94
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479771 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3929,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1027,(R u101 Z1934 101),Z2753⟩,⟨⟨(R u71 Z321 71),Z4040,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1253 57),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z2926 57)⟩,⟨⟨Z538,Z4112,Z538,Z538⟩,Z1554,Z2366,(R u94 Z3202 94)⟩,⟨(R u14 Z774 14),Z1752,(R u121 Z2525 121),Z3545⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3949,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1092,Z2022,Z2791⟩,⟨⟨(R u71 Z366 71),Z4057,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u94 (R u92 Z1326 92) 94),Z2251,(R u121 Z2942 121)⟩,⟨⟨(R u14 Z602 14),Z4130,(R u14 Z602 14),(R u14 Z602 14)⟩,Z1577,Z2394,Z3258⟩,⟨(R Z833 u145 145),Z1814,Z2593,Z3699⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4005,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u7 Z1148 7),(R u57 Z2070 57),Z2819⟩,⟨⟨(R u65 Z424 65),Z4074,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u92 Z1426 92),(R u37 Z2281 37),(R u121 Z3041 121)⟩,⟨⟨(R u7 Z707 7),Z4148,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2432,(R Z3311 u124 124)⟩,⟨Z897,Z1865,Z2645,Z3854⟩⟩,⟨⟨⟨Z185,(R Z4023 u26 26),Z185,Z185⟩,Z1212,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2858⟩,⟨⟨(R Z492 u78 78),Z4093,(R Z492 u78 78),(R Z492 u78 78)⟩,(R u94 Z1476 94),Z2335,(R u121 Z3143 121)⟩,⟨(R u71 Z745 71),(R u101 (R u65 Z1703 65) 101),Z2479,Z3359⟩,⟨(R u84 Z947 84),(R u101 Z1895 101),(R u84 Z2692 84),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3935,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1058,(R u101 Z1939 101),Z2770⟩,⟨⟨(R u71 Z331 71),Z4044,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u121 Z1270 121),Z2201,(R u121 Z2930 121)⟩,⟨⟨Z546,Z4116,Z546,Z546⟩,Z1558,(R Z2377 u78 78),Z3226⟩,⟨Z778,Z1756,Z2541,Z3632⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3953,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u94 Z1107 94),(R Z2035 u56 56),Z2795⟩,⟨⟨Z386,(R Z4061 u56 56),Z386,Z386⟩,Z1352,Z2258,(R u121 Z2977 121)⟩,⟨⟨Z637,Z4134,Z637,Z637⟩,Z1586,Z2406,Z3262⟩,⟨(R u65 Z851 65),Z1822,Z2613,Z3750⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4009,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1165 71),Z2086,(R Z2830 u56 56)⟩,⟨⟨(R u14 Z441 14),Z4079,(R u14 Z441 14),(R u14 Z441 14)⟩,(R u92 (R u84 Z1434 84) 92),(R u101 Z2304 101),(R u57 Z3110 57)⟩,⟨⟨(R u7 Z716 7),Z4153,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2457 u44 44) u176 176),Z3317⟩,⟨(R u84 Z903 84),Z1869,Z2650,Z3896⟩⟩,⟨⟨⟨(R u14 Z264 14),(R Z4027 u26 26),(R u14 Z264 14),(R u14 Z264 14)⟩,(R u84 Z1221 84),Z2148,Z2891⟩,⟨⟨Z499,Z4099,Z499,Z499⟩,(R u94 Z1530 94),Z2341,Z3158⟩,⟨(R u71 Z751 71),Z1724,Z2485,Z3386⟩,⟨Z961,(R u101 Z1901 101),(R u37 Z2712 37),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3941,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1073 u69 69),(R u37 (R u7 Z1971 7) 37),(R Z2776 u56 56)⟩,⟨⟨(R u7 Z339 7),Z4049,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u121 Z1277 121),Z2214,(R u121 Z2934 121)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4120,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,Z1563,(R Z2381 u78 78),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z803,Z1763,(R (R Z2567 u58 58) u178 178),Z3661⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3958,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1125,Z2053,Z2799⟩,⟨⟨(R u1 Z395 1),Z4066,(R u1 Z395 1),(R u1 Z395 1)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2267,(R u121 Z2981 121)⟩,⟨⟨(R (R Z646 u69 69) u78 78),Z4139,(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,Z1594,Z2412,Z3294⟩,⟨Z864,(R (R Z1842 u44 44) u164 164),Z2632,Z3757⟩⟩,⟨⟨⟨Z156,Z4015,Z156,Z156⟩,(R u71 Z1172 71),(R u121 Z2102 121),Z2837⟩,⟨⟨(R u14 Z458 14),Z4085,(R u14 Z458 14),(R u14 Z458 14)⟩,Z1461,(R u101 Z2313 101),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z723 7),(R Z4158 u56 56),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u94 Z1647 94),Z2462,Z3322⟩,⟨Z908,(R u37 Z1879 37),Z2676,(R Z3904 u26 26)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),(R Z4032 u26 26),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,(R u84 Z1225 84),Z2164,Z2907⟩,⟨⟨Z512,Z4103,Z512,Z512⟩,(R u94 Z1537 94),(R u14 Z2345 14),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z764,Z1729,(R u57 Z2490 57),Z3425⟩,⟨(R u92 (R u84 Z1005 84) 92),(R u37 Z1907 37),(R u101 Z2729 101),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3945,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1080,(R u101 (R u71 Z1997 71) 101),Z2784⟩,⟨⟨(R u7 Z343 7),Z4053,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u94 (R u92 Z1315 92) 94),Z2220,(R u121 Z2938 121)⟩,⟨⟨(R u92 Z586 92),(R Z4124 u56 56),(R u92 Z586 92),(R u92 Z586 92)⟩,Z1568,Z2386,Z3247⟩,⟨(R u1 Z814 1),Z1788,Z2589,Z3670⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4001,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1137 7),Z2057,Z2804⟩,⟨⟨(R Z410 u137 137),Z4070,(R Z410 u137 137),(R Z410 u137 137)⟩,Z1393,(R Z2274 u124 124),(R u121 Z3037 121)⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u142 142),(R Z4143 u56 56),(R (R (R u14 Z675 14) u30 30) u142 142),(R (R (R u14 Z675 14) u30 30) u142 142)⟩,Z1600,Z2420,Z3304⟩,⟨(R Z887 u20 20),Z1846,Z2641,Z3821⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4019 u26 26),(R u84 Z181 84),(R u84 Z181 84)⟩,Z1182,Z2117,Z2847⟩,⟨⟨Z482,Z4089,Z482,Z482⟩,(R (R Z1471 u30 30) u157 157),Z2329,(R u121 Z3136 121)⟩,⟨⟨(R u71 Z736 71),(R Z4164 u56 56),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u37 (R u1 Z1677 1) 37),Z2468,Z3328⟩,⟨Z932,(R u101 Z1889 101),(R u84 Z2683 84),Z3908⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4036,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1235,Z2168,Z2911⟩,⟨⟨Z523,Z4107,Z523,Z523⟩,(R u94 (R Z1547 u78 78) 94),(R u14 Z2349 14),(R u94 Z3193 94)⟩,⟨(R u14 Z770 14),Z1735,(R u57 Z2503 57),Z3500⟩,⟨(R u92 (R u84 Z1016 84) 92),(R u37 Z1913 37),(R u101 Z2738 101),Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3930,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1028,(R u101 Z1936 101),Z2758⟩,⟨⟨(R u71 Z327 71),Z4041,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u57 Z1254 57),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z2927 57)⟩,⟨⟨Z540,Z4113,Z540,Z540⟩,Z1555,Z2367,(R u94 Z3204 94)⟩,⟨Z775,Z1753,(R u121 Z2529 121),Z3551⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3950,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1100 u30 30) u150 150),Z2026,Z2792⟩,⟨⟨(R u71 Z368 71),Z4058,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u94 (R u92 Z1327 92) 94),Z2253,(R u121 Z2943 121)⟩,⟨⟨(R u14 Z605 14),Z4131,(R u14 Z605 14),(R u14 Z605 14)⟩,Z1579,Z2395,Z3259⟩,⟨(R u65 Z843 65),Z1817,Z2594,Z3701⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4006,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1149 7),(R u57 Z2074 57),Z2821⟩,⟨⟨(R u65 Z430 65),(R Z4075 u56 56),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u92 (R u84 Z1428 84) 92),(R u37 Z2284 37),(R Z3050 u124 124)⟩,⟨⟨(R u7 Z710 7),(R Z4149 u56 56),(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2434,(R Z3313 u124 124)⟩,⟨Z899,Z1866,Z2646,Z3866⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4024 u26 26),(R u84 Z186 84),(R u84 Z186 84)⟩,(R u84 Z1213 84),(R (R (R Z2141 u44 44) u58 58) u170 170),Z2886⟩,⟨⟨Z493,Z4094,Z493,Z493⟩,Z1499,(R u14 Z2336 14),(R u121 Z3144 121)⟩,⟨(R u71 Z746 71),(R u101 (R u65 Z1704 65) 101),Z2482,Z3382⟩,⟨(R u84 Z950 84),(R u101 Z1896 101),Z2700,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3936,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1067,Z1957,Z2771⟩,⟨⟨(R u71 Z332 71),Z4045,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u121 Z1271 121),Z2202,(R u121 Z2931 121)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4117,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1559,(R Z2378 u78 78),Z3231⟩,⟨Z791,Z1758,(R (R Z2562 u58 58) u178 178),Z3635⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3954,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u94 Z1110 94),Z2048,Z2796⟩,⟨⟨Z387,Z4063,Z387,Z387⟩,Z1353,Z2260,(R u121 Z2978 121)⟩,⟨⟨Z638,Z4135,Z638,Z638⟩,Z1588,Z2408,Z3263⟩,⟨(R u65 Z854 65),Z1831,(R (R Z2615 u59 59) u179 179),Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4010,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1167 71),(R u121 Z2093 121),Z2833⟩,⟨⟨(R u14 Z447 14),Z4080,(R u14 Z447 14),(R u14 Z447 14)⟩,(R u92 (R u84 Z1437 84) 92),(R u101 Z2307 101),(R u57 Z3111 57)⟩,⟨⟨(R u7 Z719 7),(R Z4154 u56 56),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u94 (R u92 Z1633 92) 94),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3318⟩,⟨(R u84 Z904 84),Z1870,(R u60 Z2655 60),Z3901⟩⟩,⟨⟨⟨(R u14 Z267 14),(R Z4028 u26 26),(R u14 Z267 14),(R u14 Z267 14)⟩,Z1222,Z2152,Z2892⟩,⟨⟨Z500,Z4100,Z500,Z500⟩,(R u94 Z1531 94),(R u14 Z2342 14),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z758,Z1726,Z2486,Z3388⟩,⟨Z969,(R u101 (R Z1904 u69 69) 101),(R u37 Z2714 37),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3942 u26 26),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1074 u69 69),(R u37 (R u7 Z1973 7) 37),Z2780⟩,⟨⟨(R u7 Z340 7),Z4050,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 Z1279 121),Z2217,(R u121 Z2935 121)⟩,⟨⟨Z573,Z4121,Z573,Z573⟩,Z1564,Z2382,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z804,Z1765,Z2570,Z3663⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3959,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1129,Z2054,Z2801⟩,⟨⟨(R u1 Z396 1),Z4067,(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2270 u124 124),(R u121 Z2982 121)⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z4140,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,Z1595,Z2414,Z3298⟩,⟨Z871,(R (R Z1843 u44 44) u164 164),Z2636,Z3810⟩⟩,⟨⟨⟨Z159,Z4016,Z159,Z159⟩,(R u71 Z1174 71),(R u121 Z2106 121),Z2839⟩,⟨⟨Z470,Z4086,Z470,Z470⟩,(R (R Z1468 u30 30) u157 157),(R u101 Z2316 101),(R u57 Z3118 57)⟩,⟨⟨(R u7 Z725 7),Z4160,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1659,Z2463,Z3323⟩,⟨Z909,(R u37 Z1880 37),(R u84 Z2677 84),Z3905⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),(R Z4033 u26 26),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u84 Z1226 84),Z2165,Z2908⟩,⟨⟨Z515,Z4104,Z515,Z515⟩,(R u94 Z1539 94),Z2346,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z765,Z1731,(R u57 Z2493 57),Z3427⟩,⟨(R u92 (R u84 Z1007 84) 92),(R u37 Z1908 37),(R u101 Z2732 101),Z3922⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3946,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1083,(R u101 (R u71 Z1999 71) 101),Z2786⟩,⟨⟨(R u7 Z344 7),Z4054,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u92 Z1317 92),Z2221,(R u121 Z2939 121)⟩,⟨⟨(R u92 Z589 92),(R Z4125 u56 56),(R u92 Z589 92),(R u92 Z589 92)⟩,Z1569,Z2388,Z3254⟩,⟨(R u1 Z823 1),Z1791,Z2590,Z3689⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4002,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1139 7),Z2059,Z2805⟩,⟨⟨(R u65 Z415 65),Z4071,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u92 Z1421 92),(R Z2275 u124 124),(R u121 Z3038 121)⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u142 142),Z4145,(R (R (R u14 Z676 14) u30 30) u142 142),(R (R (R u14 Z676 14) u30 30) u142 142)⟩,Z1604,Z2421,Z3305⟩,⟨(R u84 Z891 84),Z1848,Z2642,Z3823⟩⟩,⟨⟨⟨Z182,(R Z4020 u26 26),Z182,Z182⟩,Z1184,Z2122,Z2850⟩,⟨⟨Z486,Z4090,Z486,Z486⟩,(R (R Z1472 u30 30) u157 157),Z2330,(R u121 Z3137 121)⟩,⟨⟨(R u71 Z739 71),Z4167,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u37 (R u1 Z1678 1) 37),Z2469,Z3351⟩,⟨Z935,(R u101 Z1890 101),Z2685,Z3909⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4037,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1248 57),Z2169,(R u57 Z2923 57)⟩,⟨⟨Z526,Z4108,Z526,Z526⟩,(R u94 (R Z1550 u78 78) 94),Z2356,(R u94 Z3194 94)⟩,⟨(R u14 Z771 14),Z1749,(R u121 Z2516 121),Z3501⟩,⟨(R u84 Z1019 84),(R Z1931 u166 166),(R u101 Z2742 101),Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z3931 u56 56),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1032,(R u101 Z1937 101),Z2760⟩,⟨⟨(R u71 Z328 71),Z4042,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 Z1265 121),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z2928 57)⟩,⟨⟨Z541,Z4114,Z541,Z541⟩,Z1556,Z2369,Z3205⟩,⟨Z776,Z1754,(R u121 Z2532 121),Z3610⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3951,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1101 u30 30) u150 150),Z2029,Z2793⟩,⟨⟨(R u71 Z369 71),Z4059,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u94 Z1331 94),Z2254,(R u121 Z2944 121)⟩,⟨⟨(R u14 Z609 14),Z4132,(R u14 Z609 14),(R u14 Z609 14)⟩,Z1583,Z2401,Z3260⟩,⟨(R u65 Z845 65),Z1818,Z2601,Z3703⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4007,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1158 71),(R u57 Z2076 57),Z2824⟩,⟨⟨Z436,Z4077,Z436,Z436⟩,(R u92 (R u84 Z1431 84) 92),(R u37 Z2291 37),Z3105⟩,⟨⟨(R u7 Z713 7),Z4151,(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R (R Z1630 u30 30) u64 64) u160 160),Z2435,(R Z3315 u124 124)⟩,⟨(R u84 Z901 84),Z1867,Z2647,Z3868⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4025 u26 26),(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z1215 84),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2887⟩,⟨⟨Z496,(R Z4095 u56 56),Z496,Z496⟩,(R u94 Z1527 94),(R u14 Z2339 14),(R u121 Z3149 121)⟩,⟨(R u71 Z748 71),Z1712,Z2483,Z3384⟩,⟨(R u84 Z952 84),(R u101 Z1898 101),(R u37 Z2703 37),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3937,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1070 u69 69),Z1958,Z2772⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4046 u56 56),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u121 Z1274 121),Z2203,(R u121 Z2932 121)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4118,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1560,(R Z2379 u78 78),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z794,Z1760,(R (R Z2563 u58 58) u178 178),Z3645⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3955,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u94 Z1116 94),Z2049,Z2797⟩,⟨⟨(R u1 Z389 1),Z4064,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1355,Z2262,(R u121 Z2979 121)⟩,⟨⟨Z641,(R Z4136 u56 56),Z641,Z641⟩,Z1589,Z2409,Z3292⟩,⟨(R u65 Z856 65),Z1837,(R (R Z2616 u59 59) u179 179),Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4011,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1169 71),(R u121 Z2096 121),Z2834⟩,⟨⟨(R u14 Z451 14),Z4082,(R u14 Z451 14),(R u14 Z451 14)⟩,(R (R u92 Z1443 92) u124 124),(R u101 Z2310 101),(R u57 Z3112 57)⟩,⟨⟨(R u7 Z720 7),Z4156,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u94 Z1634 94),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3319⟩,⟨(R u84 Z905 84),(R u37 Z1873 37),(R u60 Z2661 60),Z3902⟩⟩,⟨⟨⟨Z289,(R Z4029 u26 26),Z289,Z289⟩,Z1223,Z2154,Z2897⟩,⟨⟨Z503,Z4101,Z503,Z503⟩,(R u94 Z1533 94),Z2343,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u14 Z759 14),Z1727,Z2487,Z3390⟩,⟨(R u92 (R u84 Z1001 84) 92),Z1905,(R u37 Z2716 37),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3943,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1076,(R u37 (R u7 Z1974 7) 37),Z2781⟩,⟨⟨(R u7 Z341 7),Z4051,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 Z1280 121),Z2218,(R u121 Z2936 121)⟩,⟨⟨(R u92 Z578 92),Z4122,(R u92 Z578 92),(R u92 Z578 92)⟩,Z1565,Z2383,Z3239⟩,⟨(R Z805 u78 78),Z1773,Z2573,Z3665⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3999 u26 26),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1132 7),Z2055,Z2802⟩,⟨⟨(R u1 Z398 1),Z4068,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2272 u124 124),(R Z2998 u124 124)⟩,⟨⟨(R u14 Z665 14),Z4141,(R u14 Z665 14),(R u14 Z665 14)⟩,Z1597,Z2415,Z3299⟩,⟨Z883,(R (R Z1844 u44 44) u164 164),Z2637,Z3818⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4017 u26 26),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u71 Z1175 71),(R u121 Z2109 121),Z2841⟩,⟨⟨Z476,Z4087,Z476,Z476⟩,(R (R Z1469 u30 30) u157 157),(R u101 Z2317 101),(R u57 Z3124 57)⟩,⟨⟨(R Z728 u143 143),Z4161,(R Z728 u143 143),(R Z728 u143 143)⟩,(R u37 (R u1 Z1666 1) 37),Z2464,Z3324⟩,⟨Z910,(R u37 Z1885 37),Z2679,Z3906⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4034,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u84 Z1227 84),Z2166,Z2909⟩,⟨⟨Z519,Z4105,Z519,Z519⟩,(R u94 Z1541 94),(R u14 Z2347 14),(R u94 Z3188 94)⟩,⟨Z768,Z1732,(R u57 Z2497 57),Z3443⟩,⟨(R u92 (R u84 Z1011 84) 92),(R u37 Z1910 37),(R u101 Z2734 101),Z3923⟩⟩⟩,⟨⟨⟨⟨Z35,Z3947,Z35,Z35⟩,Z1088,(R u101 (R u71 Z2000 71) 101),Z2788⟩,⟨⟨(R u71 Z362 71),Z4055,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u94 Z1320 94),Z2222,(R u121 Z2940 121)⟩,⟨⟨Z594,Z4128,Z594,Z594⟩,Z1571,Z2389,Z3255⟩,⟨(R u1 Z825 1),Z1799,Z2591,Z3690⟩⟩,⟨⟨⟨Z88,Z4003,Z88,Z88⟩,(R u7 Z1145 7),Z2064,Z2806⟩,⟨⟨(R u65 Z418 65),Z4072,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u92 (R u84 Z1422 84) 92),Z2276,(R u121 Z3039 121)⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u142 142),Z4146,(R (R (R u14 Z678 14) u30 30) u142 142),(R (R (R u14 Z678 14) u30 30) u142 142)⟩,Z1606,Z2427,Z3306⟩,⟨(R u84 Z892 84),Z1849,Z2643,Z3824⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4021 u26 26),(R u84 Z183 84),(R u84 Z183 84)⟩,Z1196,Z2126,Z2855⟩,⟨⟨(R Z487 u78 78),Z4091,(R Z487 u78 78),(R Z487 u78 78)⟩,(R Z1473 u157 157),Z2332,(R u121 Z3138 121)⟩,⟨(R u71 Z740 71),(R u101 (R u65 Z1692 65) 101),Z2472,Z3352⟩,⟨(R Z938 u20 20),(R u101 Z1891 101),(R u84 Z2686 84),Z3910⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4038,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u57 Z1250 57),Z2170,(R u57 Z2924 57)⟩,⟨⟨Z529,Z4109,Z529,Z529⟩,(R u94 (R Z1551 u78 78) 94),Z2358,(R u94 Z3199 94)⟩,⟨(R u14 Z772 14),Z1750,(R u121 Z2519 121),Z3505⟩,⟨Z1023,(R u101 Z1932 101),(R u101 Z2745 101),Z3927⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3932 u56 56),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1054,(R u101 Z1938 101),Z2762⟩,⟨⟨(R u71 Z330 71),Z4043,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 Z1268 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z544,Z4115,Z544,Z544⟩,Z1557,Z2372,Z3211⟩,⟨Z777,Z1755,Z2537,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3952,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u94 Z1104 94),(R Z2034 u56 56),Z2794⟩,⟨⟨(R u71 Z370 71),Z4060,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1341,Z2256,(R u121 Z2945 121)⟩,⟨⟨(R Z625 u5 5),Z4133,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1584,Z2404,Z3261⟩,⟨(R u65 Z849 65),Z1819,Z2607,Z3706⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4008,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1163 71),(R u57 Z2080 57),(R Z2829 u56 56)⟩,⟨⟨Z440,Z4078,Z440,Z440⟩,(R u92 Z1432 92),(R Z2299 u173 173),(R u57 Z3106 57)⟩,⟨⟨(R u7 Z714 7),Z4152,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3316 u124 124)⟩,⟨(R u84 Z902 84),Z1868,(R u60 Z2649 60),Z3895⟩⟩,⟨⟨⟨(R u14 Z261 14),(R Z4026 u26 26),(R u14 Z261 14),(R u14 Z261 14)⟩,Z1217,Z2145,Z2888⟩,⟨⟨Z497,(R Z4096 u56 56),Z497,Z497⟩,(R u94 Z1528 94),Z2340,(R u121 Z3150 121)⟩,⟨(R u71 Z749 71),Z1723,Z2484,Z3385⟩,⟨Z958,(R u101 Z1899 101),(R u37 Z2706 37),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3938,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1072 u69 69),(R u37 (R u7 Z1962 7) 37),Z2773⟩,⟨⟨Z334,Z4048,Z334,Z334⟩,(R u121 Z1276 121),Z2207,(R u121 Z2933 121)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4119,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1562,(R Z2380 u78 78),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z802,Z1761,(R (R Z2565 u58 58) u178 178),Z3651⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3956 u56 56),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u94 Z1122 94),Z2051,Z2798⟩,⟨⟨(R u1 Z392 1),Z4065,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1358,Z2264,(R u121 Z2980 121)⟩,⟨⟨Z644,Z4138,Z644,Z644⟩,Z1592,Z2411,Z3293⟩,⟨Z859,(R (R Z1839 u44 44) u164 164),(R (R Z2618 u59 59) u179 179),Z3756⟩⟩,⟨⟨⟨Z141,(R Z4013 u56 56),Z141,Z141⟩,(R u71 Z1171 71),(R u121 Z2100 121),Z2836⟩,⟨⟨(R u14 Z453 14),Z4083,(R u14 Z453 14),(R u14 Z453 14)⟩,Z1447,(R u101 Z2311 101),(R u57 Z3116 57)⟩,⟨⟨(R u7 Z722 7),Z4157,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u94 (R u92 Z1644 92) 94),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3321⟩,⟨(R u84 Z906 84),(R u37 Z1876 37),Z2674,(R Z3903 u26 26)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u78 78),(R (R Z4030 u26 26) u56 56),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,Z1224,Z2158,Z2906⟩,⟨⟨Z509,Z4102,Z509,Z509⟩,(R u94 Z1535 94),(R u14 Z2344 14),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u14 Z761 14),Z1728,Z2488,Z3424⟩,⟨(R u84 Z1002 84),(R u37 Z1906 37),(R Z2722 u181 181),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3944,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1077,(R u101 (R u71 Z1988 71) 101),Z2783⟩,⟨⟨(R u7 Z342 7),Z4052,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1282,Z2219,(R u121 Z2937 121)⟩,⟨⟨(R u92 Z584 92),Z4123,(R u92 Z584 92),(R u92 Z584 92)⟩,Z1566,Z2385,Z3245⟩,⟨Z811,Z1787,Z2588,Z3666⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4000,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1135 7),Z2056,Z2803⟩,⟨⟨(R u1 Z405 1),Z4069,(R u1 Z405 1),(R u1 Z405 1)⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R Z2273 u124 124),(R u121 Z3036 121)⟩,⟨⟨(R (R (R u14 Z673 14) u30 30) u142 142),Z4142,(R (R (R u14 Z673 14) u30 30) u142 142),(R (R (R u14 Z673 14) u30 30) u142 142)⟩,Z1598,Z2418,Z3300⟩,⟨(R (R Z885 u20 20) u26 26),Z1845,Z2639,Z3820⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4018 u26 26),(R Z164 u20 20),(R Z164 u20 20)⟩,Z1177,Z2112,Z2843⟩,⟨⟨Z481,Z4088,Z481,Z481⟩,(R (R Z1470 u30 30) u157 157),Z2325,(R u121 Z3132 121)⟩,⟨⟨(R u71 Z733 71),(R Z4163 u56 56),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u37 (R u1 Z1672 1) 37),Z2465,Z3327⟩,⟨Z917,(R u37 (R Z1888 u5 5) 37),(R u84 Z2680 84),Z3907⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4035,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1228,Z2167,Z2910⟩,⟨⟨Z520,Z4106,Z520,Z520⟩,(R u94 Z1544 94),(R u14 Z2348 14),Z3192⟩,⟨(R u14 Z769 14),Z1734,(R u57 Z2499 57),Z3488⟩,⟨(R u92 (R u84 Z1014 84) 92),(R u37 Z1911 37),(R u101 Z2736 101),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3948,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1089,Z2011,Z2790⟩,⟨⟨(R u71 Z365 71),Z4056,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1322,Z2250,(R u121 Z2941 121)⟩,⟨⟨Z599,Z4129,Z599,Z599⟩,Z1572,Z2392,Z3257⟩,⟨(R u1 Z827 1),Z1813,Z2592,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4004,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u7 Z1146 7),(R u57 Z2067 57),Z2817⟩,⟨⟨(R u65 Z421 65),Z4073,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u92 (R u84 Z1425 84) 92),(R u37 Z2278 37),(R u121 Z3040 121)⟩,⟨⟨Z705,Z4147,Z705,Z705⟩,(R (R (R Z1627 u28 28) u30 30) u160 160),Z2430,Z3310⟩,⟨(R u84 Z894 84),Z1852,Z2644,Z3825⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4022 u26 26),(R u84 Z184 84),(R u84 Z184 84)⟩,(R (R Z1205 u20 20) u56 56),(R (R (R Z2138 u44 44) u58 58) u170 170),Z2856⟩,⟨⟨(R Z489 u78 78),Z4092,(R Z489 u78 78),(R Z489 u78 78)⟩,(R u94 Z1475 94),(R u14 Z2333 14),(R u121 Z3142 121)⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1698 65) 101),Z2474,Z3353⟩,⟨(R Z940 u20 20),(R u101 Z1892 101),(R u84 Z2689 84),Z3911⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4039,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1251 57),Z2183,(R u57 Z2925 57)⟩,⟨⟨Z535,(R Z4110 u56 56),Z535,Z535⟩,Z1553,Z2361,(R u94 Z3200 94)⟩,⟨(R u14 Z773 14),Z1751,(R u121 Z2523 121),Z3506⟩,⟨Z1025,(R u101 Z1933 101),Z2748,Z3928⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
