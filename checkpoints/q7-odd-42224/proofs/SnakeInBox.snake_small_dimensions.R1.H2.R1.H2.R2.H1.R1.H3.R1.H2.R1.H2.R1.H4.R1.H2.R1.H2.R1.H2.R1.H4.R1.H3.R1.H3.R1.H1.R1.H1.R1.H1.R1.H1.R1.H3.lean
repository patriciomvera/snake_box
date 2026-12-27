import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2478341 : Store4 := (node (node (node (node (node (node (lf 1161964990027055108) (lf 3375473) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 16040452267) (lf 14698586323) (lf 13577312605488510795824)) (node (node (lf 1745045) (lf 13892812828) (lf 1745045) (lf 1745045)) (lf 105016045559979) (lf 139103322218709) (lf 8523833403)) (node (node (lf 4228112407) (lf 131954281152576) (lf 4228112407) (lf 4228112407)) (lf 140200551833775) (lf 13134568226422339960868) (lf 141303956119745)) (node (node (lf 15503646887) (lf 126459138850916) (lf 15503646887) (lf 15503646887)) (lf 128106595131529) (lf 15772442795) (lf 3211577))) (node (node (node (lf 13490135177) (lf 3416479) (lf 13490135177) (lf 13490135177)) (lf 12953460911) (lf 1108007568553951430) (lf 9445818464106941382832)) (node (node (lf 14429905047) (lf 13892943916) (lf 14429905047) (lf 14429905047)) (lf 68723839311901) (lf 69825364451415) (lf 14020088513050138345532)) (node (node (lf 18143888220177) (lf 116561655005256) (lf 18143888220177) (lf 18143888220177)) (lf 11806208975238779568176) (lf 108203214782563847118569510) (lf 3424517)) (node (lf 32438747504683) (lf 1679437) (lf 68726792233005) (lf 3178821))) (node (node (node (lf 1433759) (lf 1695751) (lf 1433759) (lf 1433759)) (lf 12684927125) (lf 6241869907) (lf 1859795)) (node (node (lf 87971199090824) (lf 116560447045686) (lf 87971199090824) (lf 87971199090824)) (lf 9298023808194401632412) (lf 6510338081) (lf 14093884494345342271550)) (node (node (lf 106113677893777) (lf 15302516836) (lf 106113677893777) (lf 106113677893777)) (lf 581699) (lf 62129454227529) (lf 3490065)) (node (lf 24741897609229) (lf 778319) (lf 9298240007368015970476) (lf 3227987))) (node (node (node (lf 14027202705) (lf 10201194520) (lf 14027202705) (lf 14027202705)) (lf 93696104703966975552176150) (lf 68725987057749) (lf 16577781975)) (node (node (lf 85837127663780156267462668) (lf 123157785346106) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 69823216672799) (lf 1153045214430625952) (lf 141304359002337)) (node (node (lf 87650737709102135901454371) (lf 16644735060) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 125908377247941) (lf 136905372803273) (lf 3211559)) (node (lf 1433647) (lf 123709085556937) (lf 132507192058031) (lf 3391845)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3482023) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 8781505959783715651750) (lf 1794259) (lf 141303419363565)) (node (node (lf 14295474325) (lf 125354795368476) (lf 14295474325) (lf 14295474325)) (lf 1126004373065261210) (lf 139103322218653) (lf 16980599019)) (node (node (lf 12819112095) (lf 13422362691) (lf 12819112095) (lf 12819112095)) (lf 9371810785588751548574) (lf 130307766132901) (lf 9482761497348356702400)) (node (node (lf 15637733541) (lf 139653278580836) (lf 15637733541) (lf 15637733541)) (lf 1044945627757707400) (lf 62129722712109) (lf 3391803))) (node (node (node (lf 24740152582149) (lf 3539325) (lf 24740152582149) (lf 24740152582149)) (lf 11879686289) (lf 1108007568553853078) (lf 974899)) (node (node (lf 1677910037) (lf 125355869110316) (lf 1677910037) (lf 1677910037)) (lf 139101174472891) (lf 140202833862875) (lf 141304224522429)) (node (node (lf 53330676293661) (lf 126457259802696) (lf 53330676293661) (lf 53330676293661)) (lf 11806208974138999439392) (lf 131407143297191) (lf 3178761)) (node (lf 10994736874783114616866) (lf 100344827939109294114897932) (lf 139104127639781) (lf 3260743))) (node (node (node (lf 1187857) (lf 15301640199) (lf 1187857) (lf 1187857)) (lf 1343636) (lf 14967087323) (lf 8523800663)) (node (node (lf 1270064574955225115) (lf 126456051843126) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 69823350956091) (lf 141302345490653) (lf 141304358756543)) (node (node (lf 123705863905425) (lf 16107823216) (lf 123705863905425) (lf 123705863905425)) (lf 55530505183301) (lf 136905372803303) (lf 3522841)) (node (lf 59926672416805) (lf 1827023) (lf 62129856929895) (lf 3490133))) (node (node (node (lf 1728661) (lf 123155503644696) (lf 1728661) (lf 1728661)) (lf 104465886920854) (lf 68725718556749) (lf 140754200477928)) (node (node (lf 121508719763613) (lf 16644522042) (lf 121508719763613) (lf 121508719763613)) (lf 106115691405487) (lf 6778806307) (lf 141304358969537)) (node (node (lf 1315075282931302404) (lf 125358687682646) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 1630279) (lf 9150666052579048063176) (lf 3195179)) (node (lf 7449485359) (lf 132506252353737) (lf 140203773452463) (lf 3359079)))) (node (node (node (node (lf 581639) (lf 3424627) (lf 581639) (lf 581639)) (lf 62126769446959) (lf 121510330671253) (lf 132507057856721)) (node (node (lf 10256777031044749778950) (lf 138548935098396) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 35738222026797) (lf 139103053652125) (lf 17114816731)) (node (node (lf 12819095703) (lf 15033172035) (lf 12819095703) (lf 12819095703)) (lf 35738356260921) (lf 1062977070778040484) (lf 3227907)) (node (node (lf 15637815461) (lf 139653412798566) (lf 15637815461) (lf 15637815461)) (lf 12175328519692063703106) (lf 62129722662989) (lf 3350935))) (node (node (node (lf 9887797121270329483268) (lf 3441023) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 12953460881) (lf 5839167513) (lf 811091)) (node (node (lf 2214797321) (lf 138550008840236) (lf 2214797321) (lf 2214797321)) (lf 139100906021037) (lf 140202699612375) (lf 1153060609606779068)) (node (node (lf 87046200935750735069642768) (lf 139651399532616) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 141300197728417) (lf 8781695141208057757862) (lf 3195149)) (node (lf 102266259734699) (lf 14832738501) (lf 139104396091597) (lf 3244363))) (node (node (node (lf 5436219409) (lf 17046683655) (lf 5436219409) (lf 5436219409)) (lf 34638441930791) (lf 16846151899) (lf 7986667575)) (node (node (lf 120409073885339) (lf 139650191573046) (lf 120409073885339) (lf 120409073885339)) (lf 69823350956079) (lf 123709890896033) (lf 9445881521099734106334)) (node (node (lf 8264866511433774596240) (lf 16913129596) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 46734412128261) (lf 16712016103) (lf 3375389)) (node (lf 90673421238059478307651596) (lf 62127843418185) (lf 69826572574767) (lf 3244383))) (node (node (node (lf 1220629) (lf 16644243480) (lf 1220629) (lf 1220629)) (lf 35737953558553) (lf 105180088500219139439820828) (lf 17181909224)) (node (node (lf 8117414155484147122316) (lf 109964048269376) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 106115691372703) (lf 15772475619) (lf 141304224751857)) (node (node (lf 15369347237) (lf 138552827412566) (lf 15369347237) (lf 15369347237)) (lf 117661570236615) (lf 7449960491) (lf 3457325)) (node (lf 7449468967) (lf 8265082710607389065360) (lf 1974385) (lf 3539303)))) (node (node (node (node (lf 40133852274697) (lf 3187075) (lf 40133852274697) (lf 40133852274697)) (lf 62126769446929) (lf 990909030104334484) (lf 9445818464107210014928)) (node (node (lf 100615985504407) (lf 105564659515436) (lf 100615985504407) (lf 100615985504407)) (lf 68723570860077) (lf 1826911) (lf 2072701)) (node (node (lf 18144022470681) (lf 2031683) (lf 18144022470681) (lf 18144022470681)) (lf 35738356162593) (lf 61029942616103) (lf 3293443)) (node (node (lf 127554490237064) (lf 16913465468) (lf 127554490237064) (lf 127554490237064)) (lf 1794255) (lf 62129722466349) (lf 3473729))) (node (node (node (lf 9961593105864873607174) (lf 11543085063) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8855301943827497320592) (lf 6510256201) (lf 2023651)) (node (node (lf 720660063086346376) (lf 12214362166) (lf 720660063086346376) (lf 720660063086346376)) (lf 139101174472861) (lf 9371950412022486253726) (lf 14093884496544902529118)) (node (node (lf 123705863954585) (lf 14362992726) (lf 123705863954585) (lf 123705863954585)) (lf 9445602264933595480224) (lf 1908841) (lf 3260687)) (node (lf 1417261) (lf 15906480269) (lf 139104127590573) (lf 3457357))) (node (node (node (lf 11879456905) (lf 102264782405656) (lf 11879456905) (lf 11879456905)) (lf 34638307581975) (lf 68725987057755) (lf 16712130743)) (node (node (lf 1286173) (lf 12482895930) (lf 1286173) (lf 1286173)) (lf 69823216705591) (lf 1013431976714698912) (lf 9445881518900173848766)) (node (node (lf 2885984291) (lf 123159530176596) (lf 2885984291) (lf 2885984291)) (lf 97926681079912863791333380) (lf 16175145189) (lf 3178785)) (node (lf 6936768500368374268044) (lf 62127843385361) (lf 110621361574202983892762670) (lf 3342687))) (node (node (node (lf 46731190509573) (lf 100066027552796) (lf 46731190509573) (lf 46731190509573)) (lf 94905178124558541550665770) (lf 139103053766869) (lf 8389615707)) (node (node (lf 6375612447) (lf 117660629778496) (lf 6375612447) (lf 6375612447)) (lf 105015911309487) (lf 13134568226422340206660) (lf 141304224686273)) (node (node (lf 10846928735012479320070) (lf 131956428636256) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 44535120453701) (lf 16846266603) (lf 3408183)) (node (lf 12819243183) (lf 5839167571) (lf 62129722499121) (lf 3260783))))) (node (node (node (node (node (lf 4630585349) (lf 3408241) (lf 4630585349) (lf 4630585349)) (lf 12819226791) (lf 1745107) (lf 13577312605488242360368)) (node (node (lf 10537345173) (lf 116558702215196) (lf 10537345173) (lf 10537345173)) (lf 105016045559963) (lf 123709890928797) (lf 8255266875)) (node (node (lf 6375858207) (lf 16644571200) (lf 6375858207) (lf 6375858207)) (lf 140200551833759) (lf 128108474425541) (lf 141303419248833)) (node (node (lf 126456052433063) (lf 131956697071716) (lf 126456052433063) (lf 126456052433063)) (lf 1044949476249747652) (lf 9224444023324234498218) (lf 3227961))) (node (node (node (lf 109961364504713) (lf 3441021) (lf 109961364504713) (lf 109961364504713)) (lf 16174686383) (lf 999917328870719638) (lf 9445818463007429755056)) (node (node (lf 118209782210711) (lf 116559775957036) (lf 118209782210711) (lf 118209782210711)) (lf 68723570745373) (lf 69825364418591) (lf 1711436585126035516)) (node (node (lf 35736342732825) (lf 117661166649416) (lf 35736342732825) (lf 35736342732825)) (lf 11806208975238779568160) (lf 131407143526567) (lf 3490053)) (node (lf 32438613270563) (lf 5436448837) (lf 132507057873125) (lf 3227973))) (node (node (node (lf 1695903) (lf 14227767303) (lf 1695903) (lf 1695903)) (lf 12617810068) (lf 6241869851) (lf 137455464104146)) (node (node (lf 1269787) (lf 117659958689846) (lf 1269787) (lf 1269787)) (lf 1564735) (lf 6510321745) (lf 115457101795695841518534718)) (node (node (lf 123705863938193) (lf 15435874383) (lf 123705863938193) (lf 123705863938193)) (lf 680003) (lf 132506789404901) (lf 3227927)) (node (lf 59926403964965) (lf 909391) (lf 9298226494919463764140) (lf 3277139))) (node (node (node (lf 7674638256168252833928) (lf 13892780056) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 93696104730989123407757334) (lf 68725987057741) (lf 16577781943)) (node (node (lf 85837127663781805736230924) (lf 125356808634426) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 96111964126363120197550110) (lf 1859683) (lf 141304359002305)) (node (node (lf 1351717) (lf 138552693194836) (lf 1351717) (lf 1351717)) (lf 116561924391109) (lf 16712081641) (lf 3227943)) (node (lf 3288719403) (lf 132505178579145) (lf 140203907735727) (lf 3424613)))) (node (node (node (node (lf 73735) (lf 3539313) (lf 73735) (lf 73735)) (lf 1450033) (lf 1744981) (lf 132507192107217)) (node (node (lf 1237015) (lf 126454307012636) (lf 1237015) (lf 1237015)) (lf 1126003273486385306) (lf 139103053717709) (lf 16980599003)) (node (node (lf 14966595743) (lf 1695811) (lf 14966595743) (lf 14966595743)) (lf 9371810785588751483038) (lf 128108474179749) (lf 3162371)) (node (node (lf 11879637129) (lf 131956831289446) (lf 11879637129) (lf 11879637129)) (lf 1044949476249747592) (lf 68726792478821) (lf 3440955))) (node (node (node (lf 24740957921293) (lf 3359103) (lf 24740957921293) (lf 24740957921293)) (lf 16174686381) (lf 9076798001593970114710) (lf 1007715)) (node (node (lf 2214797335) (lf 126455380754476) (lf 2214797335) (lf 2214797335)) (lf 12685107373) (lf 140202833862871) (lf 139104127525053)) (node (node (lf 35736342700049) (lf 131954818023496) (lf 35736342700049) (lf 35736342700049)) (lf 106115691421857) (lf 135805189808295) (lf 3211529)) (node (lf 10994736881380318601250) (lf 14027432133) (lf 139104127639725) (lf 3342663))) (node (node (node (lf 3288473613) (lf 15435874311) (lf 3288473613) (lf 3288473613)) (lf 12617810068) (lf 14832853203) (lf 8523800631)) (node (node (lf 1270064576834289691) (lf 131953610063926) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 35738356211759) (lf 123710025212065) (lf 140204578824383)) (node (node (lf 123708011454617) (lf 2031695) (lf 123708011454617) (lf 123708011454617)) (lf 55531042054213) (lf 132506789404873) (lf 3195163)) (node (lf 59926672416781) (lf 1958095) (lf 69826572574827) (lf 3359063))) (node (node (node (lf 1269911) (lf 125354526933016) (lf 1269911) (lf 1269911)) (lf 135252682399910) (lf 51132995575837) (lf 140754200477928)) (node (node (lf 121508719730829) (lf 138550948364346) (lf 121508719730829) (lf 121508719730829)) (lf 106115691405471) (lf 6913024035) (lf 141304358904033)) (node (node (lf 1417381) (lf 126458199326806) (lf 1417381) (lf 1417381)) (lf 56630687899719) (lf 1925227) (lf 3309867)) (node (lf 3154468903) (lf 123709085524113) (lf 8855513644349823500462) (lf 3408231)))) (node (node (node (node (lf 1122313) (lf 3473779) (lf 1122313) (lf 1122313)) (lf 35737416605713) (lf 120960574963908) (lf 141303419347153)) (node (node (lf 10671562903) (lf 139648446742556) (lf 10671562903) (lf 10671562903)) (lf 35738222026781) (lf 8265136760400524181660) (lf 17114816699)) (node (node (lf 14966579351) (lf 15301640259) (lf 14966579351) (lf 14966579351)) (lf 35738356260913) (lf 1044961022799544484) (lf 3252619)) (node (node (lf 15637717129) (lf 16644964464) (lf 15637717129) (lf 15637717129)) (lf 1695949) (lf 62129722662957) (lf 3375425))) (node (node (node (lf 112711552966797) (lf 3473791) (lf 112711552966797) (lf 112711552966797)) (lf 16174817457) (lf 6510272585) (lf 811059)) (node (node (lf 3825475609) (lf 139649520484396) (lf 3825475609) (lf 3825475609)) (lf 12953559213) (lf 140202699579551) (lf 1139548160517701820)) (node (node (lf 106113677910173) (lf 14227767375) (lf 106113677910173) (lf 106113677910173)) (lf 869299194305052832) (lf 9076843046387410583718) (lf 3162383)) (node (lf 128654538801323) (lf 15906480325) (lf 139104396091565) (lf 3260747))) (node (node (node (lf 82209907429036952849055752) (lf 85772107743256) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 34638441930775) (lf 14967070875) (lf 17114800375)) (node (node (lf 14698143899) (lf 105565599039546) (lf 14698143899) (lf 14698143899)) (lf 69823350956063) (lf 141302345474209) (lf 9445881521099734106302)) (node (node (lf 8265006124671624773776) (lf 17046683727) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 55530505150469) (lf 15638257865) (lf 3391773)) (node (lf 90673421238059478307602444) (lf 62128917192781) (lf 69826438324327) (lf 3277151))) (node (node (node (lf 15944596496389) (lf 138548666662936) (lf 15944596496389) (lf 15944596496389)) (lf 171527639580696) (lf 123709890978005) (lf 2056315)) (node (node (lf 1302559) (lf 12885549120) (lf 1302559) (lf 1302559)) (lf 140200686117047) (lf 128658297356515) (lf 141304224751841)) (node (node (lf 1368103) (lf 139652339056726) (lf 1368103) (lf 1368103)) (lf 126457663258823) (lf 109412288176133265261609002) (lf 3522861)) (node (lf 7449600047) (lf 8855378520966094717072) (lf 62129856946257) (lf 3359083)))) (node (node (node (node (lf 9740205138888510980100) (lf 3219847) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11216124826914795126800) (lf 120960574849172) (lf 9445818464107210014896)) (node (node (lf 118208171548823) (lf 11543273516) (lf 118208171548823) (lf 118208171548823)) (lf 68723570860061) (lf 69825498701915) (lf 1711436586065690716)) (node (node (lf 35736342749213) (lf 17046683715) (lf 35736342749213) (lf 35736342749213)) (lf 35738222010417) (lf 108203214782563847118798918) (lf 3326211)) (node (node (lf 127555161342088) (lf 17047683198) (lf 127555161342088) (lf 127555161342088)) (lf 1925327) (lf 68726792429645) (lf 3506497))) (node (node (node (lf 1302673) (lf 12214255623) (lf 1302673) (lf 1302673)) (lf 3959873587) (lf 6510256153) (lf 2023635)) (node (node (lf 87971199107220) (lf 109963377180726) (lf 87971199107220) (lf 87971199107220)) (lf 12684992669) (lf 1843297) (lf 14093884496544902529086)) (node (node (lf 123708011454623) (lf 15033172047) (lf 123708011454623) (lf 123708011454623)) (lf 1153027620231053472) (lf 62129454243941) (lf 3293455)) (node (lf 26941055131685) (lf 1695823) (lf 139104127393965) (lf 3490125))) (node (node (node (lf 14026940553) (lf 105563317338136) (lf 14026940553) (lf 14026940553)) (lf 93694038668630720082395158) (lf 53332555816989) (lf 17114783975)) (node (node (lf 18143888236557) (lf 13893058618) (lf 18143888236557) (lf 18143888236557)) (lf 69823216705583) (lf 1153045214564941984) (lf 9408965512754617893054)) (node (node (lf 2886000675) (lf 125358553464916) (lf 2886000675) (lf 2886000675)) (lf 117111747322053) (lf 136904835899593) (lf 3359011)) (node (lf 8707709976289488486564) (lf 62128917192721) (lf 132507192090855) (lf 3490145))) (node (node (node (lf 1253525) (lf 102265050841116) (lf 1253525) (lf 1253525)) (lf 94905178124558541550665754) (lf 121510733455517) (lf 8389615675)) (node (node (lf 2080595991) (lf 123158187999296) (lf 2080595991) (lf 2080595991)) (lf 140200551866551) (lf 13134568226422340206628) (lf 141304224555201)) (node (node (lf 10847144907794593103878) (lf 16644833376) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 114912455614661) (lf 15906726059) (lf 3424567)) (node (lf 16040468655) (lf 6107603027) (lf 13577312605488510992464) (lf 3285391))))) (node (node (node (node (node (lf 4630618117) (lf 3441009) (lf 4630618117) (lf 4630618117)) (lf 16040452263) (lf 14698602707) (lf 13577312604388730732592)) (node (node (lf 117108525703317) (lf 117658213859356) (lf 117108525703317) (lf 117108525703317)) (lf 855787295844155546) (lf 139103322218701) (lf 8255135803)) (node (node (lf 10805829787) (lf 138551351017536) (lf 10805829787) (lf 10805829787)) (lf 7084410014100092207262) (lf 130307497681093) (lf 9482770506746634698944)) (node (node (lf 11879637157) (lf 16644866148) (lf 11879637157) (lf 11879637157)) (lf 936859236700815496) (lf 1941613) (lf 3277113))) (node (node (node (lf 1155085) (lf 3473789) (lf 1155085) (lf 1155085)) (lf 132504104607919) (lf 1108007568553951382) (lf 1007735)) (node (node (lf 963870386419859607) (lf 117659287601196) (lf 963870386419859607) (lf 963870386419859607)) (lf 12953559227) (lf 105784551419033653416149022) (lf 139105067049149)) (node (node (lf 53328528777241) (lf 123158724870216) (lf 53328528777241) (lf 53328528777241)) (lf 11806208975238779502624) (lf 127008828350631) (lf 3522821)) (node (lf 58826892337187) (lf 5436448781) (lf 139104396091627) (lf 3342661))) (node (node (node (lf 1695919) (lf 14362001415) (lf 1695919) (lf 1695919)) (lf 1540260) (lf 6376087579) (lf 2023543)) (node (node (lf 32437673631771) (lf 123157516910646) (lf 32437673631771) (lf 32437673631771)) (lf 35738356244535) (lf 12986944728738600452128) (lf 141304358985919)) (node (node (lf 123708011454621) (lf 15436734566) (lf 123708011454621) (lf 123708011454621)) (lf 811075) (lf 136904835916005) (lf 3408153)) (node (lf 33538393350181) (lf 1712335) (lf 9298240007367613317292) (lf 3391829))) (node (node (node (lf 1237141) (lf 116558433779736) (lf 1237141) (lf 1237141)) (lf 93696104730988573316399126) (lf 53332555702301) (lf 16577650871)) (node (node (lf 103914654638235) (lf 126456320278586) (lf 103914654638235) (lf 103914654638235)) (lf 96114251522628260181950494) (lf 6913040483) (lf 141304358969585)) (node (node (lf 55528357404707) (lf 139652204838996) (lf 55528357404707) (lf 55528357404707)) (lf 125358017413317) (lf 16175145161) (lf 3309863)) (node (lf 3288719399) (lf 132506252353741) (lf 140203773485287) (lf 3457381)))) (node (node (node (node (lf 188423) (lf 3359091) (lf 188423) (lf 188423)) (lf 35737416622125) (lf 12544200348022960848916) (lf 132507192107185)) (node (node (lf 30238650343447) (lf 131951865233436) (lf 30238650343447) (lf 30238650343447)) (lf 1126004372998013082) (lf 121510330736797) (lf 16980598971)) (node (node (lf 12819095707) (lf 14227767363) (lf 12819095707) (lf 12819095707)) (lf 9371806279240076607646) (lf 130307497435301) (lf 3187075)) (node (node (lf 15637733513) (lf 16644882534) (lf 15637733513) (lf 15637733513)) (lf 1044949476249731208) (lf 68726792478765) (lf 3522875))) (node (node (node (lf 24740957888517) (lf 3383707) (lf 24740957888517) (lf 24740957888517)) (lf 106114751766673) (lf 6510272597) (lf 1007699)) (node (node (lf 1677910025) (lf 131952938975276) (lf 1677910025) (lf 1677910025)) (lf 12685107357) (lf 123710025162911) (lf 1153060609606910172)) (node (node (lf 53330676293657) (lf 16644636744) (lf 53330676293657) (lf 53330676293657)) (lf 141300197744829) (lf 9076870068535266394310) (lf 3227913)) (node (lf 129205167038635) (lf 14832771277) (lf 139104396091621) (lf 3162443))) (node (node (node (lf 5435957261) (lf 16107044871) (lf 5435957261) (lf 5435957261)) (lf 1499191) (lf 16846135515) (lf 7986798679)) (node (node (lf 10671595675) (lf 16644489270) (lf 10671595675) (lf 10671595675)) (lf 35738356211743) (lf 123710025113761) (lf 140204310388927)) (node (node (lf 123708011454609) (lf 2031823) (lf 123708011454609) (lf 123708011454609)) (lf 55530236715013) (lf 16175145191) (lf 3277083)) (node (lf 59927477723173) (lf 1712209) (lf 69826572574823) (lf 3277149))) (node (node (node (lf 1728663) (lf 126454038577176) (lf 1728663) (lf 1728663)) (lf 135252682399894) (lf 68725718556701) (lf 17181909238)) (node (node (lf 6936696433977169445004) (lf 139650460008506) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 140200686117051) (lf 15504023779) (lf 141304358904001)) (node (node (lf 15369347237) (lf 131955757547606) (lf 15369347237) (lf 15369347237)) (lf 98530627489893313900199942) (lf 7315742763) (lf 3326251)) (node (lf 7449468971) (lf 132505178546321) (lf 9372026984762365821102) (lf 3424615)))) (node (node (node (node (lf 13745036271621) (lf 3252619) (lf 13745036271621) (lf 13745036271621)) (lf 62126769446957) (lf 120960574963860) (lf 141303419347121)) (node (node (lf 12282175639) (lf 100067101294636) (lf 12282175639) (lf 12282175639)) (lf 68723839311931) (lf 9298167940976811278492) (lf 16846250171)) (node (node (lf 14966841503) (lf 15435874371) (lf 14966841503) (lf 14966841503)) (lf 35738356228145) (lf 1062975421309026468) (lf 3260675)) (node (node (lf 96768164659336) (lf 138554572243056) (lf 96768164659336) (lf 96768164659336)) (lf 1794253) (lf 68727060930637) (lf 3408193))) (node (node (node (lf 112161730035853) (lf 3539327) (lf 112161730035853) (lf 112161730035853)) (lf 16174686353) (lf 6510272537) (lf 13651140118577370775602)) (node (node (lf 84626873552489231146975240) (lf 102266795671606) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12953559197) (lf 8265145767599913156766) (lf 1153060608667254972)) (node (node (lf 123705863954589) (lf 14228774996) (lf 123705863954589) (lf 123705863954589)) (lf 1153027620231151792) (lf 9076870068535266164902) (lf 3211535)) (node (lf 128655344107691) (lf 15906611405) (lf 132507057627309) (lf 3293515))) (node (node (node (lf 10805715085) (lf 94568200896536) (lf 10805715085) (lf 10805715085)) (lf 65425170178103) (lf 9224371956933029675162) (lf 16712130791)) (node (node (lf 120409073901723) (lf 12482797626) (lf 120409073901723) (lf 120409073901723)) (lf 34638576148527) (lf 141302345375905) (lf 9445881521099733975230)) (node (node (lf 8265006124671624741008) (lf 17047347326) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 55531042021381) (lf 136905372803301) (lf 3440925)) (node (lf 97318390292645) (lf 62127843418129) (lf 69826438291503) (lf 3293535))) (node (node (node (lf 46731190542357) (lf 139648178307096) (lf 46731190542357) (lf 46731190542357)) (lf 171528109367320) (lf 139103322218715) (lf 8523849851)) (node (node (lf 2214846491) (lf 13893107776) (lf 2214846491) (lf 2214846491)) (lf 140200686117039) (lf 1876069) (lf 141304224751809)) (node (node (lf 56628540137507) (lf 125359358771296) (lf 56628540137507) (lf 56628540137507)) (lf 126458200178887) (lf 16040960235) (lf 3178801)) (node (lf 11879702699) (lf 8855446076609906966672) (lf 62129856913489) (lf 3457387)))) (node (node (node (node (lf 10268844169) (lf 3375485) (lf 10268844169) (lf 10268844169)) (lf 11879702701) (lf 1761367) (lf 8892402629997261095088)) (node (node (lf 118209782161559) (lf 109962706092076) (lf 118209782161559) (lf 118209782161559)) (lf 35738221912093) (lf 69825498701911) (lf 1711436586065690684)) (node (node (lf 35736342749209) (lf 13422420040) (lf 35736342749209) (lf 35736342749209)) (lf 35737953509409) (lf 108203214782563847118798886) (lf 3350935)) (node (node (lf 127555161325704) (lf 139654889193596) (lf 127555161325704) (lf 127555161325704)) (lf 1925339) (lf 68726792429613) (lf 3522881))) (node (node (node (lf 1433745) (lf 12482723847) (lf 1433745) (lf 1433745)) (lf 3691405347) (lf 5704851481) (lf 2056419)) (node (node (lf 84122707067016) (lf 12214460470) (lf 84122707067016) (lf 84122707067016)) (lf 16980091053) (lf 53332690051153) (lf 14093884496544902398014)) (node (node (lf 106113677893785) (lf 15034081376) (lf 106113677893785) (lf 106113677893785)) (lf 1153027620096835744) (lf 57731273498697) (lf 3326223)) (node (lf 26941055131661) (lf 663631) (lf 9298240007368016167084) (lf 3178833))) (node (node (node (lf 11879587985) (lf 10201096216) (lf 11879587985) (lf 11879587985)) (lf 93696104730989123407855654) (lf 68725718605909) (lf 17114783959)) (node (node (lf 85837127663781805736280084) (lf 116560715481146) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 69823216705567) (lf 9445746397716005126304) (lf 141304359002361)) (node (node (lf 6644097059) (lf 126458065109076) (lf 6644097059) (lf 6644097059)) (lf 125907840344261) (lf 16712016101) (lf 3457315)) (node (lf 8707709976289488486540) (lf 101553310987325458780586000) (lf 140203907735787) (lf 3514795))) (node (node (node (lf 14295441557) (lf 105563585773596) (lf 14295441557) (lf 14295441557)) (lf 94905178115550791936065562) (lf 139103053766813) (lf 8523833451)) (node (node (lf 4228112411) (lf 125357211287616) (lf 4228112411) (lf 4228112411)) (lf 140200551866543) (lf 13134550210374361710628) (lf 141303956250849)) (node (node (lf 12282355879) (lf 138553498501216) (lf 12282355879) (lf 12282355879)) (lf 128107132035271) (lf 16040943843) (lf 3473719)) (node (lf 11745452199) (lf 12470404365078758056002) (lf 13577312605488510992432) (lf 3309935))))) (node (node (node (node (node (lf 4630814725) (lf 3457393) (lf 4630814725) (lf 4630814725)) (lf 16040583343) (lf 1761491) (lf 132507192107241)) (node (node (lf 14295441557) (lf 123155772080156) (lf 14295441557) (lf 14295441557)) (lf 1126004373065261226) (lf 123709890863261) (lf 17114833147)) (node (node (lf 10805829783) (lf 139650862661696) (lf 10805829783) (lf 10805829783)) (lf 9371810785588751548590) (lf 130307766132933) (lf 9482770504547611443392)) (node (node (lf 11208532105) (lf 138553766936676) (lf 11208532105) (lf 11208532105)) (lf 8560226109437932765320) (lf 68727060930667) (lf 3359035))) (node (node (node (lf 15944059559941) (lf 3506557) (lf 15944059559941) (lf 15944059559941)) (lf 12953460909) (lf 1108003719927611542) (lf 974931)) (node (node (lf 1253401) (lf 123156845821996) (lf 1253401) (lf 1253401)) (lf 106115557187757) (lf 123710025195735) (lf 141304224653501)) (node (node (lf 35736342732817) (lf 125357748158536) (lf 35736342732817) (lf 35736342732817)) (lf 11806208975238511067168) (lf 135805726941351) (lf 3547567)) (node (lf 58827831877675) (lf 5167947789) (lf 132507057873069) (lf 3227975))) (node (node (node (lf 113261375897744) (lf 15033171975) (lf 113261375897744) (lf 113261375897744)) (lf 1540244) (lf 6107586587) (lf 8523800679)) (node (node (lf 50031738724379) (lf 125356540198966) (lf 50031738724379) (lf 50031738724379)) (lf 35738356244511) (lf 123710025212113) (lf 141304358887647)) (node (node (lf 106113677861009) (lf 16107044943) (lf 106113677861009) (lf 106113677861009)) (lf 1613893) (lf 15638257893) (lf 3424537)) (node (lf 26941055082509) (lf 1695943) (lf 1957999) (lf 3424597))) (node (node (node (lf 1269909) (lf 117657945423896) (lf 1269909) (lf 1269909)) (lf 105015642742935) (lf 68725987057693) (lf 141303956300009)) (node (node (lf 121508719730843) (lf 131953878499386) (lf 121508719730843) (lf 121508719730843)) (lf 106115691405495) (lf 7181475939) (lf 141304358969569)) (node (node (lf 55528357404677) (lf 123159664394326) (lf 55528357404677) (lf 55528357404677)) (lf 125358554316997) (lf 16712016073) (lf 3326247)) (node (lf 4228259887) (lf 132505178579089) (lf 140203773485231) (lf 3539301)))) (node (node (node (node (lf 319495) (lf 3391859) (lf 319495) (lf 319495)) (lf 62125695688749) (lf 117112149942421) (lf 141303419347177)) (node (node (lf 47832447000599) (lf 16644276252) (lf 47832447000599) (lf 47832447000599)) (lf 1548349) (lf 139103053717661) (lf 17114816747)) (node (node (lf 14966579355) (lf 14362001475) (lf 14966579355) (lf 14966579355)) (lf 1581121) (lf 1062977070778040516) (lf 3195139)) (node (node (lf 11879620745) (lf 138553901154406) (lf 11879620745) (lf 11879620745)) (lf 876635) (lf 68727060930661) (lf 3277119))) (node (node (node (lf 42334217805837) (lf 3408255) (lf 42334217805837) (lf 42334217805837)) (lf 132504104607917) (lf 5839167561) (lf 1007667)) (node (node (lf 2214797333) (lf 16644407340) (lf 2214797333) (lf 2214797333)) (lf 16980091067) (lf 140202833862815) (lf 1153060609606910140)) (node (node (lf 53330676293649) (lf 138551887888456) (lf 53330676293649) (lf 53330676293649)) (lf 141300197728433) (lf 9076870068535266394278) (lf 3326217)) (node (lf 129205167055019) (lf 15906513101) (lf 132507057823949) (lf 3195211))) (node (node (node (lf 3288473609) (lf 2031623) (lf 3288473609) (lf 3288473609)) (lf 34638441930803) (lf 14832853147) (lf 7986798647)) (node (node (lf 12550643867) (lf 138550679928886) (lf 12550643867) (lf 12550643867)) (lf 69823350956087) (lf 141302345490593) (lf 140203773386943)) (node (node (lf 7084274890716363292816) (lf 16912449615) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 55531042086981) (lf 136904835915977) (lf 3326235)) (node (lf 90673421238059478307651620) (lf 53331750395977) (lf 62129856897071) (lf 3211615))) (node (node (node (lf 115459056910484) (lf 131951596797976) (lf 115459056910484) (lf 115459056910484)) (lf 135252212498582) (lf 68725718491165) (lf 16712122600)) (node (node (lf 8117414157133615939732) (lf 12885450816) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115691372719) (lf 15772459235) (lf 141304358772929)) (node (node (lf 1876133) (lf 16644751446) (lf 1876133) (lf 1876133)) (lf 127008023060679) (lf 7449960547) (lf 3391789)) (node (lf 4228243495) (lf 132506252353681) (lf 9372022478413690945710) (lf 3457383)))) (node (node (node (node (lf 40133852209157) (lf 3449251) (lf 40133852209157) (lf 40133852209157)) (lf 62125695672337) (lf 117112082825364) (lf 132507057660081)) (node (node (lf 14429659287) (lf 102266124582956) (lf 14429659287) (lf 14429659287)) (lf 33539064438813) (lf 9298154428528259072156) (lf 16846119099)) (node (node (lf 1318945) (lf 16107044931) (lf 1318945) (lf 1318945)) (lf 35738356228129) (lf 1892455) (lf 3285391)) (node (node (lf 127555161342116) (lf 139654083887216) (lf 127555161342116) (lf 127555161342116)) (lf 1925325) (lf 68727060930605) (lf 3440961))) (node (node (node (lf 253969) (lf 10200743943) (lf 253969) (lf 253969)) (lf 132504104607889) (lf 5839069209) (lf 2056439)) (node (node (lf 88520954912905) (lf 105565330604086) (lf 88520954912905) (lf 88520954912905)) (lf 16980123837) (lf 9371954918371161129118) (lf 2089087)) (node (node (lf 106113677910169) (lf 14362001487) (lf 106113677910169) (lf 106113677910169)) (lf 1153027620231151776) (lf 9076870067985174806694) (lf 3244303)) (node (lf 128655344124075) (lf 14832738445) (lf 139104127590605) (lf 3342667))) (node (node (node (lf 10805715081) (lf 100065759117336) (lf 10805715081) (lf 10805715081)) (lf 30239992635415) (lf 1810525) (lf 16712130775)) (node (node (lf 981886983952629915) (lf 109963645616186) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638576148511) (lf 1153045214564942032) (lf 9445881521099197104318)) (node (node (lf 2617548835) (lf 117661971955796) (lf 2617548835) (lf 2617548835)) (lf 97926090784102505085681668) (lf 132506789388489) (lf 3522845)) (node (lf 130304812916909) (lf 62128917192777) (lf 110620845065368920025317422) (lf 3318163))) (node (node (node (lf 46730922074117) (lf 94568469331996) (lf 46730922074117) (lf 46730922074117)) (lf 1531963) (lf 123709890977949) (lf 8389615723)) (node (node (lf 4228128799) (lf 116561118134336) (lf 4228128799) (lf 4228128799)) (lf 140200686117023) (lf 59930162274341) (lf 141304224686305)) (node (node (lf 56628540203047) (lf 126458870415456) (lf 56628540203047) (lf 56628540203047)) (lf 1646665) (lf 15906726115) (lf 3359031)) (node (lf 11879702695) (lf 1728595) (lf 62129856716849) (lf 3211631)))) (node (node (node (node (lf 13490069641) (lf 3391869) (lf 13490069641) (lf 13490069641)) (lf 106114751783085) (lf 103367511432038389123694614) (lf 9445818464107209818288)) (node (node (lf 12282224791) (lf 11543371820) (lf 12282224791) (lf 12282224791)) (lf 68723839311917) (lf 69825498701855) (lf 1711436586065559612)) (node (node (lf 53330676293663) (lf 13893173320) (lf 53330676293663) (lf 53330676293663)) (lf 96716463925156082222497824) (lf 108203214755541699262988326) (lf 3416479)) (node (lf 1400875) (lf 128657491869900) (lf 59930162339885) (lf 3547567))) (node (node (node (lf 1695889) (lf 13422362631) (lf 1695889) (lf 1695889)) (lf 3959840803) (lf 6510157849) (lf 2056403)) (node (node (lf 87971199107208) (lf 13893025846) (lf 87971199107208) (lf 87971199107208)) (lf 16980091037) (lf 6510338129) (lf 14093884496544365527102)) (node (node (lf 123705863938201) (lf 15301640271) (lf 123705863938201) (lf 123705863938201)) (lf 565315) (lf 62129454243913) (lf 3457297)) (node (lf 59926672416811) (lf 647239) (lf 8855504637150434525356) (lf 3244369))) (node (node (node (lf 14027071633) (lf 109961363914776) (lf 14027071633) (lf 14027071633)) (lf 93696104730989123407855638) (lf 68725718605853) (lf 17114783927)) (node (node (lf 85837127663781805736280076) (lf 117660227125306) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 69823216672815) (lf 1153045214564843680) (lf 141304359002353)) (node (node (lf 3422904355) (lf 131955623329876) (lf 3422904355) (lf 3422904355)) (lf 125908377215173) (lf 15638241481) (lf 3309861)) (node (lf 8707709976289488437388) (lf 101553901283135817486237712) (lf 140203907735783) (lf 3375461))) (node (node (node (lf 1286293) (lf 109961632350236) (lf 1286293) (lf 1286293)) (lf 94905178124557991190806554) (lf 123709890928845) (lf 8523833435)) (node (node (lf 6375596059) (lf 126456722931776) (lf 6375596059) (lf 6375596059)) (lf 140200551866527) (lf 13134568224772871192612) (lf 141303956250817)) (node (node (lf 15503581351) (lf 139653010145376) (lf 15503581351) (lf 15503581351)) (lf 114912455614601) (lf 16040943787) (lf 3522871)) (node (lf 12819226795) (lf 14430150867) (lf 111225344864161882050265136) (lf 3342703))))))
set_option maxRecDepth 524288 in
private def p2478341 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16dc28847b38f9a1c5e1c887170f6500ce01981de836f07f40db49c58c7a13bc4e286ac93ff04e44ff4b7f813a09ba5bdc2150b2e2dea5bec67b05b2192c578caf10d392dee33d82c516f31a745bbc9e706412dd63248675093a11845b9c6bd16e32bbc34f4b6f93aa0c825b6c4530d5e0ec457a4b6b825a28ec34e4b5d88f22d723e5c82d0f952da60a3823106752d9e152824496cb00e41728b638e721fec3c74b61821601740234b5f86c2104a5aec401083113261ff807d012e1054264842496b7129c26b4b59894e10142104b57880e10825aac2cf06412836506878696a7088c0234b5189de143a5a7c63d0da52d362b2862296970d6c2094b49856e1ac2112c237044a011a5a2c5a516892d1e04b8424968b16c41cf4b4380ba07ec02347ad86b21eb440c87a08e1b1c343d683909683173424e86be967f09740bb81750e252cf610c8b3b87b61812579c3750aa60dc2360c6750d39114e35a86b10b4a16c4579410f821e114c25b46bf8d82189435f4b398d0209e259bc6290c5e1af259ac5e304461882599c20503f6066a598c67b058a1a7c597c9e706491f1e40b87c689ab041c26a4b2d8c960b6412f4b2b8c5e1a7a594c45708312c9e101819a964b0d7c2874b2387f611742064b218b9a17ea58fc36f08552c762ce877096371ebc1c84b1995f2214a58bc07f04952c5615f8af896270aac1444291852223aa588c2bf133d2c3e17e82ff008d2c363708b0b8956197436a4b0985b2241a583c3ff08290bae17482ea960b127435e4ae7820a0a24145810915cd2c0e0418246960319641364aff851e267a57ec2fb04d92bee2b3867095f301fc1234af795b60d9a57ac68915e71a2c1cf4af18d7a2bbe511881c94a30bd417b80468fd329443f44aed82fa011a575c6530dba19a2574c22303352b9e0ff80468b7305c42dc85108ea720843a94ae58b0a1872571c5ad0a212b860cf8582829f135c270810b029d2b7e0b5822b03392b7632f830304d92b6e1d983b10d592a160b58a8495b306740fb818295af1a1c3564ad5954a0e241c5835d07e92b4e55f866e8f531fec3d44ad182d62812567c69305192b361b78661084d2b2e33a8ac98b3a1a72563c9eb0a012b161af807d1587100c20b4ac180f602e255fc6550cae0dd2558cab115312af631c851089ab13540a94abb8c6e0a2255cc35f0c72144a3b8c1d30ee21a7255bc80910492ad619e810906692ace1af851295630e2c1c4835b07e92abe159824485d70bac0234aa782fa2a9a556c7dd104d2aae0fc8aa98212011a553c2ef04d12a961e283c707151d5e39387568ee320944048770954708840234aa190061f8641087e0953f0a8c14b88ea953b0adc1224a9b8802105254cc38b07120eac1b34a9785421a8a54ac4ab15271974212474b90361d2a3b7c8210edd2a460408a72951f195433749eb93d61f82546c16b04912a2e113816b03292a262ad866e8ed3206c3b44a878102092a542c2bd04892a0e4f587528e3f1f8438f88030c092a0627284fe94ff1bc43384a7d87d20e2a53dc6f30ce129e637a867094ef0d7c2878641082529d60438a73880601ba3f1c8170fc529c615b8a6f82de0912536c2b7143d29ae4c2896914d3195c3374a67810e02f2532c95912ca1b9c4b04a638abe05bc0cc4a618466188252fc0870829284e2d48a1294bb19643364a5b8aba19c252cc82b0649295e2ae866a94ab021c1234a538cae19b2528c82d1001293e16c86bc949b173c2e48a4b80720e4439a8a4990361eba523c39d092929161a3841694870c8c4ea825e9483120c20a4a3f8902105251ec16f124d28ee4f383288fb71f743ed4a398a16105a51bc3ff084d28d640f88029467288c4004a3182de28be0408248945b1a341578a11848e019c144482b942220aa3f6c8170fd928ae15b82469453021c2408a08944f1574337477f8e4e1dfa512c6a9048d288e416882a94430a3c50fc081048d28763f688171061286e2c084f294331a343214a1787fe109250ac8310ef7205c3bd4a138b6e0e7a508c82d0f25283e1ff842093eb27d4496480d8c6a1a7c4068a0d905a2072505c07d1413100c20a4a0782de281603d8248940711b434f4a0182c606724ffc149008d27f6406863493f700e400d873310321ca24fcc08904951cf6203842a8e3b00e438e873c93ef09e434e81bf064127d632989ce93e705c428849f18ca619aa4f7c1b703b927a609689e893db279c19149eb90421e524f4c3230d3e279e3ca881f9042207a4f2c16f0491278e1f784dc93bf05cc4ef49e18812190a4efc163032d277622a806b0855276e279864293b31f7c4ebc82d0fd127563c98777905a1dda4e9c06504dd274604a826e939f158c33549cd81c6037401680c50e27000401c870f10361cd2388c0010e261c424e5c8090fc91e76393879c939311e4245839e938f022c12f47c590421f124e2c475090a0e7a4e1c03b007a0c124e0c365082506c60ff8281036126fe24086ac937b0adc35749bb856e0cf24dcc2b7133d26de33d869c936b0fbc11a862093670e443db871b80021c7438d49b1851e09124d7c03904361ccc40c8774935b0acc0a1c16b048904d60a18135008d26ae2a68181033526a60bb85cf0a39269e1af8412934b233413889a3933e21c24d0c8e9115e264c14882c5042a0c824cfc07b048d) (ReplayFast.packedGroup 6 0x4b4091888698c72a842fe4c618d022c1262fc4ed0a8a144262ec68118b1316e34082c9064220ac62c4b058c922c1262cc6470b9a1aea62bc4e50a3d31562d986b498a7126c24f8a4a89d7068c275816098a31bd436e8906989f1ac434586b50b7616ac626c8f5073d2e1e2c98b86989715c401c87fd0bad304e2a78922975f0f4c5254b1b8caa2eba579c16304892b561b7852d15a719042104acf94461aea55fc6f50de623ea389c1a10e252ac610a8604905b195432b896a904313b440dc5130a220ecc1b148198a9219a240bc64b04b9205632d85e50a59204e233812901b920461f786eb09c1203e10885871495202638e87d8900f1a5c22a47fb8846109433083728ff313bc32147f585f62b3a3f9c3b5076610623f7c4e706111f7627483088a6314c431c85348faf2b5455847d5878e2b4a3e1c3c715e51e461e38abe86eb0f1c1ba4371878e0dc21b9c3c706e50db61df834106d91db63c8876c8ecf1e443b3474f8f221d3a397c7910e5d0e463eb839080731f5c01c40018fae00023e0c7d70fa91c563fd87148f771fec3fc43fd902a0ff23c1c8150f051d8e40a87628e8720543a147a7902a1e9a3cfc81b16351c3e40d870e8e63206c398472590321c92004c79f00111dce3cf87728ebb205c3ae4721902e1c823adc8210eb51e2641087888e771f7439d47338fba1cca38cc7dd0e311d064048740875320241d4473790121cda029c80900a51ee640488068f6b20243f74573905a15ca0b0c82d02c118d640986348ebb204431a475b901e18d22b9c7f30ae51d063fa857287fb1f041fe473f8f860ff21d4c7b907511cee3dd83a887231ed41c841618eb6058239bc75d02c1014e39f80528e671d0402940398e7600e2392c73300711c8e39b803880131c9400447218e42002238cc7230011000638c80008e2b1c540004b3f8c9a2cfa4e6c29713992f365568c1296f700345e64b31852a2cc23d7c3c30f5d2b9e14f8b7a93f7010c573400b801627ea4d4c64f1351300e2b28c0289ab017c26a4b2d84762cb2531c02114c505e6007817882f7003c0bd43fd86860ff21efc3bd07bd0d6619f83588baf0f0c2eb45d987861762252c3c109490d5e19f83568037002c00d436d80220db21eec3bd07b90246006809096c70bec5b14c498dfa2f3a5a1c3cb16852d861e48b6087e70f141f943f1878a0fc21fac3c507e9311e0fe81828bd70f2c2f544b7879212da2f6c3cb0bd912e61e484b8896b0f2425a45ef879617ba603c201180d043e1e4810e988b1734621c4e50a39310625584da987f19841b7852c8e731ce401c4b638cbe1a4c36d42e396c60b8a61ec387123d30ee0bf8208949312941c88a490f9d1c3e38780008f1b1e7c3c64787905a1e1a555c05d155530e631e852e986f02841364c35895627f61f484d6861320b44fe43078612010418347af8722175c3d7881b0fed30ce35c8c3189321082051c665014609b2617c44d08921b520eec3b5076e0772616c4ab0db530ae01080c098530eb41da861e984f1a542bd8286984b128c2508a4a8eb300e439988190eb1308e01e803b061910a61e483c509bd108e211863b0851308633a869e983f19841b784288f5b1eb41c84b6396c600e239cc7fb0e712d3e2ef8b4f17f13076226844f0511306e47088ed093a237a24bc0d9092d30661b78420982f0d1c038840c95db069c13c409984da09ac04c8aec982b05f41354c138c42188c1da8575073d30462e386ba8897112c224842095470ec41d6838285df0bc417780468db308c4551430386020c0c02346d78db218dc36b4aad87960f1431047c98f922ab43514c0f8b3a165c4c14c0d87ae1812605c4ed0a5930262768bf8980f15fc0d94c05819e03ba601c2351803007c0cd4bff8cea1af2385c8190e1600023d1c8150f452ff6010819a8e5b20543964bfb8ace00841c64bf98cb6177c2964bf7884e10a420284b697eb264432788d097e725cc32888d0816f015c05b802297e3275c40e4a7f8ac629fa5f7c67b08ce1a7a3dbc7b7072127565e089d506452fb61568af897d715d43104be98556092a5f3c66f0cda15843824be58b0a1aca5f1c08908292f8631d841297bf123c20a4aa984de09b41018aa897bb09a40c3824897b70a544db4bd98fca13ea5ebc2ad04892f562b38bd380420e225e8c271058a08ec18f89d517812f3e2b08670979b02343894bcb82e222ca5c5c34b17152f2615d8244978f0f5c5e24bbf8ac615745df8996978b1a745e1ca350c092f06047865104bd2efe2c78988977b0dac28f421f845a087c0234ab78d361f9655b87e496bf1c043364af58b1e1a723a3c8170e8d272634389550d122e3c4b289c915ea18fc5af4bbb8d0e25543448b8f12ca272431f874981021052393c7270e911cd639a803897730dac5dbc4e50a352ed6161833a97670afc5d8c089048d2ebe2a78668971f1a1c5c789310c6e2eb65c4899a975709bc032824897530f8c3114ba782c628125d2c07f11252e8e31b86f50cd52e861d783ad0d692e7e0328246973b05c41254b9b8de2273a5ccc6f312fd2e5e1498b90972b02841374b8f8d0e2e3c4cd4b9382c609223d8c7b107212e460918322971f1a1c5c686f3087225fa5c6c6370cd92e2e27284f89713159c3374b87869615042804b85813a09b25c1c5470a212e0611986228f9b)) (q (ReplayFast.packedGroup 6 0x163c6974d2b810e05c41244bb99a5e141c4758cdb0d8220744eb85391a661f5e32485cd17711b262f885071ac20c3c61988590cb212ec382866f1a5623743eb809d07fe1b22695c4391a551b2613686c9152535864698d7b1ac135ce2c788e29ac31c0447086e91866216432c88d7087210cc46e88df07fe02746b9866f084a358417884b70a8a27061ca8449138135ee32c8b889867196428388eb1866336c469870111c235d621f8b8911ad30ce32c8d7b11ce141c4758c331a6f163c51388e2986719643378d370a0e23ac6ba86a3103a288c32c8d7b11ce1b9c61988ec9aeb19646bd88e70a0e23ac6ba86e711da331c360881d144630ca6bdc6fd11c210fc46b8d798ac219ba619c50711d619d42b3855111ae0dcc472843d086e191c2e688dd1866237a6bbc499141d35d622b850711d6238421a843b08ce237c46e887b07fe2f8a6b9c659170935c62728d6f8492091c0b1828f09f635b63f286a29ad7058c5174d698d820b3c4f64d67810e09226b2c3851ac70d1c27c418d831a02fa6b0c65911b629745af86e91a762fda6afc29f0641357603284269ab70ec41b34d5998b218ac28d4bf788462fdc08a80a29aaf06041374d55817e01940604a018cfa280269ec3ff0825297e2e68c590d7e19f46294a018cfe292a333c34909f1180e04584228a0f141c69e88d30c061bc436e866711c219bc5008d531a76159c46b843f0872216446e86030dba141c1ff8a371a12026c25b847914bd354e2a8866e9aa313c43214d4f88f2105269dc56706e533a633f86b8975f10fc21c885919d223725a0c8e50a720da41b9851b0ab613944714a0191c21f5e69d88de87b70f6c5d7466791da239c47088db0cb2195432b87910cce22d447288df059e2d0441787e1086a2164216843311ba235c5ea8021068e0d7c1c587d711c6018429d84e5140213f269fc6571a7d353632c89ce83f7188c30c81fb0bdd352e2b08cd09033195440c46038c0629fc47346039a7a234c3018215150a225a6a4c5670cd5180e28388e11a7a234c57d88d707ae351c472853f0cda194c32c865711da22d446f85cd059e180c5198b409a8f19542a8866a9a8b164c2fe4d43825a04a442c8cef99de21ea6a0c68b08f21ac23f4c7e90a3534fe46f843511c134f669c88df14f2141c4708d3b8ace10cc46b4d398dea294a69bc8e10ace10fc46b4d3584620cf2696c6890d5d141e53d850711ba1bcc5298d2d11bd34be2ae88e28a0f34bc37984810cda18ec20985070766159c1b24d2f8de634bc46e8481171a1ab2699c55111c934c6379866c9a5f1bcc52988df14f634b62b3842f11ad34ae2b388d69a531bcc6684d2787fe190a619c3ff1865349628886390cdd2db62d686af16da18f42874d2389021bcc3584d2198ee335a512c567144a19c268fc6dd0cd9347620a83b106c92b6e56d83649a3713b42994d19811612643fd4c979776325a571c55915c5345e45a867b119d34563ae8822823f0b3408f832299b70a5466d4d13864a34463028d0f8f721e62686c2150b2e0c944f3869c9a17330c44c4d098cae283a683c203040a1b4a682c6e714a507f60fe81b29a07033c1444b53846a2d4a680c65719ff12ac5ab4cfd8ace10f44974cfb98c613e267cc16b05560912398c7310e6933de1b687a70f6133d62ae898699e710ec4be4cf187d20e32677c085082933b63da877c99d718bc35d4ce98cca027451b4ce7847a1c3a671c35f19c6144a672c4ab141d338e3208416947728ec3514ce1856a21ea66fc6b9146617ea66ec6c1146a17f266dc28f0542336657c887a9397272c412869c99af192424e86b899ab1a7451a85fa979305c45e4422f845e0acc19e4cd3856a091a668c6570cd1333e65582468adb09e413d856d01921d3e3a787b6999b156c6634b5f8cb22d7a665cb5f12ed332657c8876998f19643374cc58142101c5664cc385762be208cc0c502320372526c6050bfa0f6c1e98a4c98c30b6411d8c61142a2f024f8c6e913e127a623089e885af285462e42d585ae0b543914cc180fe222a07ac2c701ea0c8a3fbc7f70bad32fe33d829b140503d607a827a8f5f07a43d74ca1847602346504cbd8bba1a3c3684cbb82e609aa557c171155d32e616c86ba996f214448d8a4a996b213448b8a4a9967223415d88ac9963221c15d88a6995f260c4ba86eb13111ece2e586ba88e31ecc2384cad856a0acc43b40fb81f609ea655c07f110d227e23485950d35226e1de83c30bf520e644f88391136292a424c93f122621245254ca9880a190a58fc661163d329e2e4851a994b04ac3914ca3823a0c8a650c2d704bd327e32f82f304d532764a8839e9937171c61f4c99825a0c8a64bc5ad0d5932561f284dc8b7716cc2dd8949073d324e1f484dc989f313c44c42df85c20b7c39a4c91852604a41914c8f856e0afc43e47dd877a0f0c301470d8f6e1c3438d87a1047e1f741ac4c8d823a0b1c19140f781ee03e435e4c8b87860f0435c4c7b8d02127c63d4c898d020b6c2e886ba990f1d744184c8585923172641c247190301fc4484c7f8a9e19ba63ec5cd0c8e1ae263dc2dd0d79114e4a6845298f319244b74c77946617f25cbc2c9172d31d615f86b098e710ec4bb4c718cb219aa637c6530cb22342636c2d105a61c8a635c7e709f931a634082c91609319e2ba85ea98cb) (ReplayFast.packedGroup 6 0x23ac476864b1682237c5f1828f19b6234c3808db31a8e0cd429c85630aba159c47282c311ce238c46b8db51b7f28743eb4be391ba23845a088df1a5e36cc33788d30c762f8a697c5630ace239c69788d697c7132445a831911ba23845a088df011e192c28388eb0cea082c1678be30eee288c13186bb02e636dc0cb867102d61bf444b821511cd2f8e18c850711d61e4c40e83230d3e048c22b8be310f52d0628388eb0cae0ffc5298da10cde1bf446985511ae6239c66d8b41103a1b026dec03d004536ee32b8a53171219bc374855106e6364a6bac4bb063234fc6ba4db990563262407c595101d35d66ba83189b671c043384c7f8caa31fa6d0c70114a5366626488b50c9e141c47587011b31364e1ff86571a1228dc6ae8113082a112425b4a158d7628541314d898dfa3342520c089148131de63b86ba99f720bc3f084f8975f163c67d407780ee1c3a5b9c45d149527ce62c85cd18ed0c6642c831911ae141c475856715f627cc4708baf0cde191432986550cae23b447288df0cea2dcc6c586ff0d36239c40e85cd1446335a5b9c8df11da238426488b50a0e23ac469870519b60b3c5b98b7511b9306e32b8b88975f27cc470831911ae159c42c850711d6118446e8baf0c7619ba4f9c31911ae2bec37388ed099222d438088d3059e141c4758cdb0cea3124473856713e50c6642c850711d60c6460d88e11b1214e42a885631ae623944738da111be195c68288ed0cea36dc3368d930e021a7466e88d3103a0c546d4ca2318b1368660d88e11b121574471856311ce154447285390a0e23ac69b88ed1b2633ba6c4c4c9116a141c47586710dce1c0437e88ed11a6239c33a8cdb059e27ce33786390caa27cc472869d1a672bbc62c4c1b98362394547c551151d306e60d855d1b11306e4718d331b112dce25d84c9116a141c475866f0ce218ec32986ff175e23b460d88d30cea0b3c66d8b729b1310cc53488de9a67158c6b988e71a6610cc46f4d3387ae141c475853d0cae34cc66d88d30cda36a43748dab11d934ce1eb850711d614f41bb851706e610e446e8d091b5212643518bc31b56209c47687db1b46131418e88d2863321646d98d330ca634dc4708d4311ce0c646d088d29a87194c37289ce9a6f194c373866c8633141c4758d3719b634cc26488b5107a235446c811f1a860c6419482191b0635cc34e86a30cf2118c6ce4319899222d41eb850711d6336c41e88d511b20c646c185391ae604ba6c1c6530cdd34de699865310461f8c33686e511ce34dc33785390aa2157447288e309ca2e2c27d8d6b11b9350e1908323042a04a46c14d33899222d428388eb11da19d43258d931a861b0440e8d33144636244694d4391da364c28388eb0cea132445a8d8b11a60b3c1918db91ae619bc31c863b0cae237c4f988e70dfa23845828b710a0e23ac22b84611a8623724f9c5850b2e163c44b89f311c535ce2838d7311d536e628388eb14b619c447185630b1e239a6c9c50711d6336c4698d331b26362e6c588e71b63158c37f86709b27141c47586751b261a6a699c81d104a275c3dc8d329b27141c4758cdb11a6132445a864b0cea115c6c988e10e02052c270867109b60f3429c85631b6e126466f88e69b27115c28388eb19b6234c147846108ce237443d80871b6204f46c94d738ac615746b988e69b6721643c987950f32275c511881f0f7236cc4698da311da34ce6dd866d0cde36e46994dbb8caa195c47288df06d636e43388a5b0ac6238c5db88e69b731bfc38088e711c20f5c29f8d8b164136d628388eb11da19d45ff86bb1b6e19c433787010cae306a6d9cdb3099222d428388eb1b6a23b433a8d89859e2ffc35d8db70ce219bc32a865711ca306c2e68d889b6f15442b188e50b9a239a6dac50711d6336c329866d0ca6141c47586e70dca23844738d370d46118446e8403175d34de2838d3711d536ce26488b50c8a193c6a988e49b6304f404280ba9b5f18ec20b4dad8cf21a7a097c60517862f14405845908c619dc3ce812e9b5719d434d8a35164104be1908329023e0b2c0978a4a9b53118446e83ff175d369e32a85450cdd369637e85550ce114862e685209b47194c6d0c6e90cd9367e2338bc28993132452e4c318cb2295a5e1cbc30d452d0651189d711ca191c28388eb0cea173435c8b41186134be29c850711d615446974a778cea1a7c36084570b0a163c53b88e29b37161c6cd4d9d8422203c5258d9b8cee1a726ccc6e911da306c33a85cd0d71365e2e885cb149536565118bfe9b2701ac0774d91858609aa6c7c55d02da065a6c6c3d70a7e2c826c5c50711d6165c2c78897155e238a6c4c6fd11cd27ae4f583249b0f154429a4d858f2a207c3514d8390f6330c44b473d81421cf26c0c58f0a822f126bfc3ff134d35f640f86c09ac31b043f28b8a9a5f23946778d2e8a43316450e852099df163c3eb8bf197e21b02622c6591aa52ebe22b846719dd132632c84c911ce1bf44708c330cde158446b837308662ebc46f4c338cb22ee62a4866e976f14ec32385cd176d1b2629d8c4489931b2447086e71ac20c3c61988590cb219bc2b388d70992237421788df013a2ee421184ad04da09bc101830a977315441b944c98d92238432c8c3310b22ee426488de9773358436488e10cb219bc2b388d70a0e23ac37388ed1772))) (q (q (ReplayFast.packedGroup 6 0x115c35187e51c1d3866337863b0c8a194c32b8e15086a255c4168969114a23e44b987490b3a1bfc33a845712da12fc34d4e1785b2317270ac6550ca6256445389751bfa25fc4bb8a1f1c1e0a3c3f1882315952dd6535816b15f6380c2b3840b0cde195c6f0831b04e2374462486f116ea233a709c6f1119d384655f897c9ba309c46e84e0b920e09c44684e098546091c703c07f10f92dd6329831504e2372c46088c516ea2342702c9710862258a701ce0310ea38146a1886e9c0b29ac70188750ca6159c702885b0dd219aa701ca6b0ace2bec70488730cea2e2432a865710da219c701882f1c1621a46d986fd1c0d382e5828cd7062a173442d86ff10dd380e70188651712195443686390ace1f545358afb1c1221cc0b187e1103e382c42d86ff10de383c435835f164a0e0c1c483af00b63752707c58f1c19382e18d816f02d621ac56588549c0729ac57d8e0910e6380c4378c490dfe21a442d831506362dd46e74e0394d6380c5358afb1af6215c70488731c0a216c380886908c219d42cb869b103a288c7054e0d89ca14ec27d4e0b8c961adc2b38b8902de195432b886d1bce094462c4e098dea1bc4703c85b10de381610a8e0382d62152700c6470d9137fe37486ff132d37f647d86ff12f137ee47b86ff12bd32ae6558248990332041244dc58c8e37126e9c2ef1ba537e615d82429ba7374c0234df787960f243684df592ee25d42e682451bca0a3c15b82b30fd625f44538de3903e2b2a6e2c5cd103a275c6f24a6b8416159c0cb81730ce237146f1866f0c72191432986550cae2acc6f38deb1be62fc447e8a6b1b6610d44ba4df39be623e448084350dfa23ea6f9cdb30dfe25e421a896c9bd725cc48384351b6625fa5f8c66f0cae37b432a864517e236cc6f5881d13ae1b246f8c655105a10d44bb4def84760b641324bf1920a23fc2c785cd048a37941478bf09bdb19c453c8abf086a23e26f5cded086a37ac4be4ded92e237ae122858f1bd30a3c3604de78ce2216c43a886710da21ac6d986ff14f221a443788730b9a19d466b8a1d1bcb139429d851c9bc7159c60d8de19bb236cc47b885b086223e26eccdd91bbf37744ac843512ad377621d8ddb8862259a6ecc86510d2375e21688669bab36cc37f83f49ba7027c1364dbb90ae22dc6d988c5087610d44608dbb118537162b38dc50cde19641248dd304e202044604dd3810221926e8c895042a232a6e2c567062a0c6c18e86711b9e10b421888690dfa1bcc4378873042a371442a8cf9025d373e2b38dcd8cde372e32c8657118609c44334dc58cf619c4216843110d21b9c37e887510de19bc686865510aa091443682bb18b2214c417881f197d370e2b686c09b6f159c010819c8bef007c0ce457387b617dc2b940c98e721d3452580c90d0609ea6dac2af056e23a41648902897f20943dc881d144614ec2e68b21097e1ae2567c6750c8e17343608cdd103a0c545674dad832e01640cc4d998dba0bec1604d8b91020e7a6b9c6f914c1284e4a68a12968b25345a245358cc2154c1b7853499531a4432e8ca89ac30a5c13d44098812019c22a458b8cee162c34e4d3f8c6213e25eccbd915951e8622f8dac8e171c2c3d083569a77030408380bc9a5f1d8c3914cd9895619742104c438302198c1354c098bb613c461f4be38466065a5a0c5db09e214ba019c22b00652c5e0b88b1691cf150c604477589561bac36845078bbe196c36881150da513262b286208633007c1c3412f899222d418c812f04e2234c3ba85071b851dd614787750286225a283c4c9116a04bc5a082510c96141c3f588e70a7215442ae8db711ca310c47148e78a0e20bc26488b5063204bc13888d30ce21bfc473866f0caa195c6cc88e48a0f132445a8319025e09c4469850711d6207c5f14b41899222d418c812f04e2234c28388eb16822f8e6c586c09683132445a864b0d6e0c64097827111a620745118db48eeb0a3c283877511d5203e105819a8eeb0a8c66c421b85960b3438e87250eea203c22c84631b3a1edc10d8a778cee163434e480f8e4a1dd434f86a30cee19e44078a4b0b42086a46ac12d065104be28388eb1a5e234c66d812f11aa237c53b8d6111b929de46a88df025e34145a088ec91b3154469d48d5825e141c4758d2f11a6336c5f18319099222d4218843711ba235c2b3883d11da0b3c624832111ce1e5440f8a76907b194c3738668825f141c4758d2f11a6238418c812d19b62f8c26488b5107a235446c8d3f0a72158c6b988e71476130c0974d3f863234fc3374d2f9a5e370e6d188ec9a5f370c4708d2f1b42237a697cdc311c21c046e2828f1a5e19c26e3c657139d37166e287011b9937166e78dc511b6372c4768be3066e0b0c6e386709b9f371446d82310442011c09d8dcd9b8623826e5c231044208cc32986e914a20cdc5b086d50dae1a3c6a385ea9b9314ec4f94dc7899222d4325850711d619d429c85631ae636dc63b88e69b8b0c6446d8dc311c21c046d98335067a159c0a688d714a210f421b88ed11ba2d0446f4dc3863212ec21d843511ba36ec46f4dc18b1e1b026b0c6571712235c28388eb14a619bc51386e70a7215446b988e311da35844724d758fca1b025f1c31917c635d446f8657171210f446b4d7597c610c418c4be39aea238469b88dd11c2082c26488b50a0e) (ReplayFast.packedGroup 6 0x14f42728bbc9caf158c6634e5585762ec26e6c2511b62216c72986fd10d2217c2b184331b99394e2b186709be70a3c14e8df29ca30d241a689b29c9f23d44318271117d393601181989c9709bc088826a9c8b23f413888c69c8319d435c405f8c3618841d7805f07e138b651e824890270a3c15688129c4b23fc13888c89c1323e413888c29beb231413888fa9be3230413888f69a2704b41eb8d129bdb11dc22a4031806236623f4c7e90bf53666329866c97e311846b68b8a8063194c36e86e90dca1b9c018887310b621bc4348bf1144e21aa5f8c25110be150468e866f0aa221b41b984e517e1347666d829f19fb33e442a4bf18b1e0f5c21c8865178e0224429846702521a8c219882710ce1f6c507849909892f1e2018730947b058c6f0481397e21a72398c417082a0d1c22b8d6d09f11b1668e84168063360c1288ded0d8a28f412485510aba14e436e8031010233f44b14031849209140188bc7051e33e4097867b0e6210f4040895a8e631b9c398843f12ed1cc62c7869d10461f8c3738b8b087e02044ac4031849201c4122828f0dce1ba448e88f1107e24244928929124e04b4272858f178e06e467c82bb025e21fc5f784671052208c41287570fc61ee440980e3023213e459e80c7074e0014526803104221cc25e3c249048a1ba46f58d98947b15442ae86e70dd21b7432986b702c606240b5826f04d60b0c17d812f00ca091c1478bc70cf628f2362c5510aba14e437386e50ca61adc71289791256260c4c584e51be206240b5826f115a01942ce86c51ade11844af4df18dca1b9c4bc8249010210e44af4ded8dce1ba41288d111bda09c421f88c49bdb0944688843f11f537ae03f82489bd30a3c7044de7919e09c44824d1191e209c445d4bc79c3e2414497897d131e261c70e812d064a0f5c29f85931a2128f65e38a3d1bc224a25e3cbc712ea22a44c08dff07ae165c29f8bc4978f163c6f0854112ee380c5e34b29832e36b411c430182fa0c0413546c58dca24ac4c5853d09ca1adc71284f50ca609ac04084030d8a0924321816b09e622b41cb859d06ca2ca46b74de18b1e272c7074dcf8afa190a6e4c40300ca10626ddc2c9025a0c92690c5970d812b7632385cd0b1e14ec53585fd0586200413589d702e6379251aca350d352ae629d85cd1a411f9632382d10baa1aea197c09f15b9094660d832f10ce1f942b38e2d10ea09444398a7b10d22ae412380811bb12ae615b885b057e38d4094885284a30cbc716887515721f942b3867504a221a46d98cc71712216c42b86390caa0b3c4368c59105e207c535886b02de144412285851bd129ae33a858f1b9109461978e2d10ea19d434c8c1b10ce192455c85f10fca159c25d842d10ca2e243388cc70faa18e431d86550e0a215c535886d061e21ac2e6853b1bce163c1288c7697e319ec097432f8ace331c1978dcf1836159c5c486531bd50cbe6e785671b7637b46e78ab918361f942b3864b1c8239146f88e151bc22e2433886390caa2acc122832f032e05cc6fa843517e225a270ac5671b6537c65c4816b02de058c32a8df1048e385450f88a300fe392615188829c2b02044ae8d7512b537c660d8567051e05ac0b781630ce236cc70a8df11aea391e21a89689c8b159c47b866f0c72195447f8e4502c605bc47e8a1f051e35d2722c5cd1566091447e828f1c2314ec7214ded9b9e38442b38c1b1bd938fe71f85be9c23306c2b38971120a19c46d98e109c0b102c7024e418ace373c60d840b1bc138fe1ce84929b9f2ae43f2856704e238fc6e78b890c7218ec32c865518de230446485cd0ce2390455982450492231c14780890a7621e40918e43119e1bcc71a88c49c87163c66e4e4182c605bc3a488c70102287c512828f1aea233a71fc4311b9d36660328d99160138f666d8cc999f2332271dc18706ea0e1a71cc2ad048d38de0b1816f1c1a25d271ac28f055e04bc63482c914b138ce03f88889c631a3415782889c272c5443c4df395f221e255cc567157219c2643c23b190d2ae660d85671572384c37f8df310b538be41187e309fd384e55c886f0ace306c6f94ab99572384c4cb8e2d8ca62e22713c0651601384e55c8e271892350c43a843512fd2ae655c8e1310de1bc44394e139572159c1388cc71c26232a714c28f15f12ae67138567157238a471682711c5e331c4624e2f8dfa331c4654e2d90de31244344e29885a10d433a856710ca331c42b82cf160a20bc40f8e2902d62154715c29f159538a61228249051e022434f846710a52ae671385671c5221bc4358c4902de21a42168ab910c938a61388e271af6232c624843511892ae655c8b889c4f306c6e78b748fcb159c66387e49c4b38943788d43133938964ca86dd132d388e1d983669c4323e410a88a49c3f387410a8c511209387645886dd1165386647b82151145380e47f8215115537fe47e8215115135d62c78d751c1d37566ff89070dca24026e5c6fd0e0224025bac8f90dfe25b2535c56706be2c944d3838907060ed400f8dd48fcb380c535816b0fca09c46e88c491712231421a8dca8fcb2dd4535816b02de2bec2b38e0302c61f9470c8e1b91ee1bd44b14e198ace19bc32b863b0e9202045128971120a1c04708c4351c211f9670c86fd0e0223f444c866f11ee24042018a1f0b3a19543a4828f11fe)) (q (ReplayFast.packedGroup 6 0xf2c33d86751cca2d8c4aa4ea585e61b5a74dc517030535ce6b9894c954b00845524e358426292a6b9ce9b12920f141e585631d4a25443788d73155a23d40c289cf0c6e38d41224ea587360e4c34c85c30ac63a8c0228e9f03053a8e1e383cb0caa302a74fc659144d3a6e4a48e9f07360e4c74d85c29d430b0c1628a4d0db52f8e2ac816f17c53a6e4a6816f1d353a7e4a48a7f12993a5e32c894c9c6b0e4c1cc839b057e362c74b8563139e2ab432b820b127217e449e81291c693a760918bd09d3715540cb861514b53a665aa89e70d811c7e2a083d70e3d3a5e28683cb0792255436e86d09d2b392c17c80469d270a7c2308a3a98c70a7c6af89e7159518a66318e0c84c7020c121425b84c618a412d4b7f8cb22dfa748c5cd1c853a3e4c289930b1e2662746c48309b13a2e33a8b049d1323ec21988f09d0f25b42c789689d0b163c2804e838d5e0ed43584e81915e1b9c4594e7f8c4a1a7273ec8510dce211a73dc9070dce23ea73cc99b12f61bac4c94e7793121b944c1481785b2205a523c397148d318e2e68c629ceb12245c786b0875f18841d7861a85d3169435a41af8d2a0ba40d782869ce7168c2884e0b9c160a22738c5a50d5d2d1e2038b469cdf262416788c69b2b32646ca87928eb3020c71c41318eb204c2736c3ff1aba1b1264ec5b50b4e3272735c0d1100d39a6320850e8cd314343344e5188f21ab26cec01d017112fe32384be9a1b0a7c6864cf7868233da526c6930d1e1a4473245c5878e0f2c29845bd8b7a0e5c2e2470d867e1c322b9c2191b390c4e1de857284370c4c10d47dd8fba29326f4c33f1ca12fc629e8bf09b2f0f0c6cb43db877a0f6a612c3c11849314e1e08c5299ef0f0467b4d118c823442665c29f1bd11c2e19f870a905b20b46654cb792a632da65ac947196909fe11f827e97df0a6c5f747d78a761f5a019c5b500652d3e32d8b4e89d708fc2754b8b8a7a2e2a6f7c64b1bdd0c0632f830098bf029c62f47758cba1dd26c3c6551b0d27ee01d89fa972b19945ca473d8cca1cf26fecdcb1bf930262a58c088b7716ac2dd481589e22052732c8db073d35b64a6839e91d304bc474427f8cf6068c13f4d2b8c6e18e40ff82070b05329e1fd871b0f561edc1b68ca68d4f10c44b9450d8ca614344b2865712e610c435347c980ca02fa353c6a70ca6195c4b9850d12ca159c69546a78ca621d428687910ce235b47328249048a01c404188931cc60a3c329865712e614344b283f90c72144c28883470b0a1a9c4ce846d0f921032732cd6d0ca621d4286879102de398e0108a989adb194c32b89730a1a2594695c42f126131be31c881a944b18e42ad8ab28a1b143404482490ca628944c4850d0c761054247899d08ae058c57c816b051e22cc2ce8d6c95c30d7c20b4a2582de0924044850c89ab0084060838b09aa02f2286ca1f0ca6224c510850d12fe195c4b98c6f15c2267415e82b7055e22cc48388ed025229fc4cb821517a221d4043824902de18ec20a8a250d892b86329850d12fe2b8445980810492398c32988930a1a25fc51080810492058c2338d2b1adb194c32a89910c7629142728d6d09fd398e2ce8d2b82de2622570c6530cae25cc0b58249010e10d443a45f98ac61bf4338450d8a1a2884329865513222624272863b0e92020412484810d8a05ac4ce8c491166265c2c9853b178d1436329855d1b66241c44986551322255431d8a7b0ce2267437e8d2b0542265c4598e630bf2085443a807d082e10541af836108ae11cc49886a3073e14fc41488250ee61ee42fe85c7049218dc31c81630a1a2b840e74e6382de157431c86530cae25cc5598437126134ae2ae86530cae25cc31c816d0a2614441d9824503ae398c5598d2b126210dc43a4e6392ca0d8c6db843110e92f2e4aa839e8bf318e42c28597179614422b9c5f90ae539164b083ff12dd3896272853d09f5382e14582e90365346e0c086631a353826332894d0abe374c6f9c2310bed37c6173826a99ef127424d8cf69bcf164c10785fc96a30d7c2af8b509a37151c68d4dbf8b2e261a3f6c7ed106231726ddc2ef0146011a17cc17d05f209aa688c0650829317e1288d1118be294c21b8e0898bf373473180311c1609446888c5f116e36ec6f38df31c8a399409782d91b7e19bc2a88e2518ba20bc3f08df11ccf058c7074dbf8a82195432b8e251c1236fc62e4e659be639140188e0b1bce373473182511a2233e444c86751bd237c40b18de1151e38926f9c2511a2205bc6f8c249010210f46f84dd195de31726ddc2510062373462f82511a2210fc55f4c5f9cc6382c68882711be6399c3828df51c26317c7228541150a374444a8593053a399262fce63048a0a3c35382bd055e317c6e8812f1c4a32144158dba9ccf34443798de71362399c722855d1b4e349471285850a7e2b3a733c2710a82163c5678e669be709c47318e0b02c605bc0b58e451ba222542a085931be639946fa86f31bce35d4733ca8f119139967318e0b0976344c38282c9025e10e41578a1f1be1398e4658271120137361288db11ca61bf46e68e571a2210fc6fa40c9834203226f1cde3105d315e29e8c569ae314f46b84e619242397e21f89589cbb10fc4974e5b887625fa726c0a116010c2e20380a104de09b4037817d021a0c2a6d6cdad1c9939662038642977b) (ReplayFast.packedGroup 6 0x253401f8951078a0f242dd893d0de60f1c64e8934878f0f1c2dd893d0a8a00fc53d89508a8b15144318567087a247a2a2c03f12a21bcc1e283c90a8a135c48f8481085e24d22ddc3c70866247c2a2843510c515162b38aa488532e2c55085fa878f24e432b83c707922d5a1e5c76318d90eee2e5874087370a9450f4399854a267a0b6c087018200840b4c4030d8900fe01f894c82b305bc6f5404382da091201fc03f11ea010c0ac893d0e0238546d08429123e24e421b8862808b1f5c4ec8b8a80870114147803f11ea010c14c8143114105662dd8159078e0f1433a85cd02d224e42198cd7123e20bc2b387e1073224d41c1834706be25042c784e50a7613e21ccc169085a24e20b4c67502b216ec1e383c91a12195c49a8a27128205a460d891e87270f5c29f84611b5505a62c78aac82b32a3c4a24045807e23d42dd81591282011432a850d0cb2251445f839302d22d9c46d404582b225042dd858f007e23d41e383c5079601140b18393128a361c2a8852d030e27c427189550d82208c3f184fb09fe150461e439382c605644a0803f11ea16ec6ba80430cf63782022c159128216ec2c7803f11ea2d9c46d867b0cde14e42a88567128a247c122804512aa17340b48cd5117e0f5c5af893c808b00fc47a82b3114205644a086e9008a35cc16188bf0476193c272867b0b76163c42083bb0d3a378440e882302ca1e1c18487e304f609e427c8447034e37a20b4c67b0b1e1b0416c8d3282b300fc47a85bb0aba15140b789f1128a255433a89e502b23164417881f0d3a165c55788a082b300fc47a8b6711b60b0c16c8e27117d01161e483cb0dd21b5a021c9550a1a293201fc94d007e19d42868b2f0736171445f894d007e19d428689551d4219ec46d830f129216ec0ac88a1042a2c5c4a0858f0a76010c1908df71d460ab44404043929a0e6c2e2830f007e19d44a489550dce24f42868043162e0f141c98e4f010e0d9c49a8bfb1d4d00fe2dd81591142085418780450be200fc11c894d0736171445f8b171282163c34e882910461e743f18169128a14ec7078e91178a058c4aa850d12921b9c1cc893d1c9e0f5c6db891e82d316ec0ac88a1042a0e6c4a685c5117e0c3c32a8043073201ec7274159873625342e288bf162e25042dd858f19f2236c162867b0d3a20745118b63165e0e6c2e288bf19f2236c162867b04762c5c4a085bb0b1e1a7440e878704f2208c3f181b912162104272853b1c1e13e40038159000300043af816896c716ec32a850d18b2251258bcb17129a05bc2e288bf1a4a19142dd830f0aba1514124850d157a251433a82cf18b22d8c1228835105e33e415d81d70efe207c46d88811b1e32fc11d8173126a09740438e4e9a4b289c4a64b638a8a15742dd85f1008a060c594439b99b60a7c1cd4b17851e0a7c15088a1162e22021cdccf911410e665aa83211d422552021ce2d0732236c33d80430b8a011418783050b760f241e5858f0d3a2074511894d07361b6c4aa8c85165f354c4a2439b8b760e6446d867b129a0f1c1e5863d0492058c6f089450aa214b21ccc5c5117e16ec187839907360e4c5b1867512aa349475089e51282163c4a68cf90dce2284123893d042a0ab46c5846702522cbc3514b6396c638b64f2894096c716ec1248ec31aa625322e2c5bb07320e6c1e48393079638b47328b6312aa3a5c67c8ec71142092410a859702de25047158add104625143f185c49d8f3a5c76385390cde2532763ce971d8e25140c089d29d8f16ec1cd8399072638b47328cf91142165c10a83cb07922d8c4aa8cdd8b9a3372762c2150b2e3372716ce2d1282281c431816f04920f1c1e480810e7a24d42188938975705bc5d54ec3947a2512753c439123d38b62dd8ea70b1e1a7441187e3103a288c7168ec3128a14ec2728c8509f225544a68081126a0d2c48f8567183620f449c842d12793b0e7168ec18302198c4e94e2d8b763a9c2c7869d10461f8c71689450cc61712716c5bb1d4e38b22e2c3c7079606042e28ebf8a6e14e42718b9309f53af62ca86a29d77165423786a2949b0e6c1cc83931cca0f241e58a4d05da1b6a754c5970d39296652c8c5c9473021c51c4ea38b761e543cc881f0f721a8c2fe84670b9a24f43738954947319bc1248403147137de2dd858f07320e6c1c98e9912aa3a843738321127a1e5440f86a308ce11846c58bb112692c1627481608a8b1514751494992aa143469245bb929225341e583c50b762c1447a86ff0ac61862692c04500860f241e586d71bee1a4c1824b05929a25242b1894d12920f2c1e285bb0c321b944aa86fd127a1bc44a8861d1a4a250411588a11c5620745118ea90cea2c14167866f0cb222fa692c949129a16ec2aa816f1a493ae604389e49d6f025405e418f831e0922750c3c907260f2c7504b858cca2e1275ac68d055e1aba5f4c16b17d13ace0b581da9d630abc1234eaf82e22fa2569cad30a6d3ab60b58242902f08ec40b4cd38112334a755c08319a53a9640f869c99ff197467f4d7387920f2c7524c9d8902135a214c14b08512ade3f08b8a955b118455b8b8a8b7716144a483991ae616ec64e822b129a158c55686e512aa050c14786c1103a288c1158563155a1bfc47a86e512aa1bf449e8cf911b631a4754ca69127130f61a38c3c9d4f0e641cd83c90726)))) (q (q (q (ReplayFast.packedGroup 6 0x3ac45ef896f111e267c4748129057a31a445788350f3a1dfc192820b042a264c219892d0042299c2b2808b033605cc6f74f29810e0ffc20a84791c261fec08584b69dd709240b786c49c27021c77580c094ab0a3c52a41838042159c5ea838b06b6060a6c3cf270cae306c6848a37144e044c25b8d53872a11e41b28d3c8983384c26089611e52130470989611e46354a260c4c11c26361c794cafb0e0a159c0108afb17121e441c58a990c2605bc55e4d878982384c6c38f238cae3c66336866f0ac61c12260c99f1c260394481828f085a10e4466899912de24b416784610042308478c8f1b103a20a44578a230f3a0aec5ff888f09823c14192820b033a14e42a9855f0aca26344c98e8f159d3c265118f0917fd3c66167829f184220745118f1317fd098e447816b04c5384e7098f191e4623dc1678a7f12be2a3c4ae899f057e0abc15e828f110604bc70c812914b13c9e46c87d49e473c64791842d087223e460d88f09e4b00842b38bd507160eac0c1c3f5007a060c02d4f239e32384c167899f051e10b421c8a7f151e3c8c09482af057a04bc3408f2512da25ac7108a589e4b195c60d866f144e24ac494889d0a72249c2e682150b2631da791c439085a0afc78e4f21842a3c7e2c989f2956315042c983d715613c7643f8c1b11093c664b089031c260b3c58a899f111e0a3c15782bd025223a4457842d087225bc49680211e363c741928f190f253c761058215033a15944c94f1b8482389a78cc96f0d020b3c5118f178d7a3c4e24c87fa8a6b14d40cc898d0aca31644c94efd87860f0435f4e1381ca22dc4608f131d92384c09788b514fe232c77e8215150a225277ec29302523bf238fc593042a1c7c5c34f158cae101c04b866f11b2109a789c0e511991fee03d8407012e02f401087fa9e2304a4787c29d06453c361508cdb0eb2221a785c3710a61346668c86bc9e1312645a34e978caa3a5a783c0871d613bee1d985be98eb04a4150832297bf0afc5ef848f0c7e100477d8c749e0b04a42338ef495a72b341b78ad29e0722c414a88969e030abc4744eff82c63832500cd9714021aea048c3f901213bf61928793144631744648c7f087222ea301c3690c053bee3598b450e0d3be634088e89def288c3bb836f183e2b4e045866104b6097c0b9862f166e1aec24c85c715a516e627685b89deb0a844f68c20801b0034007825a9de71d0c0484ef18a121aba777c8a90696227245ac2cf059222d2776ceb71dd70084774c0871dcf09240b7816881cb3adc00e8ee70c7601ec04a806f0176091c08280e502a53b9e75b801d00f6025449e80ba9dcb10b44b04ee382de156440d4eb780f63ada770c21114952f7e0428bde9db7159476d4e978cda3a5c3374edf89de160a76ec43310fd3b6e1f6838a92ab02744aa4ed9914a10cc44e4aa188f22a8276bc07b1da13b5615588b09da70abc1224ed18cca027405e80bb00ae24f2767c75d0f1518d63eb87b50c693b3650389849d971aec3f285d318a536ae3468daa9d930abc4cf4ec78236049c3914ec38d1a1aba753c28f048d3a8e0c0866313a120ae648882b18d103b606780ec81f703ec2b64ea1998e19b474bc5490e09043e20380a1021e01ba74ac6891aa13a464b2864912ad39ee4988649124531e663c899a9cd7051c09b80469ccb265c324896c8b6b267432489708b4f22bc2da85a71ad9393e2d785a31ad938b634884b10da11246248888e9c4f025c05e4df7858a23a26e9c35d0a25371e1658211064136ee37286e712f136ae15886ae9b4325344d54d8f88fe35b26c5c0470606028a04cc3030131361e6a98d73885a10e44914d5392ae10cc4904bf597ea2fce323864b11912dfe483864b116d108e5f9864b0c92230a0c6cd53013a306c663866d06e6108c267818d16fd354e0c08b7e9a67300c0234d2588ae119c20a8085111d327640f8c20987b241c32488f8955b2ab4323864912d530e643a864710d92fde34386e10da11f0e2ef854d17ed14be29b87c30a5d2fee2a685df0a612fde61c8774892311f42488d6c8a2b16a428a4b9985861b6a46dc68f0ff12056276864282ab1a441b0851281e310846ae88150962236c20a40ef81de03c4083805502a92db669e836186c20e7a5b1c6b11d0611e46b64b578bbe1dd25a9c6930c852cbe18186d50da612cc58bc5e3008d2c3e2b38930955f2abc73d4adb93121b9c4ba4aad955a2642557c7010dd225fa556c64d12e52aae5558b9913392aae36e86e712f92aa64b286dd12c5235610a88d4954b031c5254aa189163132528c929086e25aa526c97713ff19344b3403f807e3a5236cc03f0db1276601f8dd2938b00fc6dd4955807e2fda4a8c03f16d9253601f8b52873f00fc1cf421f807e087a177c03f05dd252601f8aaa860700fc1814945807e2c3a4a0c03f14a1026601f8098927b00fc5544225807e089249cc03f138924d601f89fe85d700fc1754047807e011a09ac03f0269043e0878424923f00fc60e839e88e3166c238490b89da0d8432186950d2e35b247ac47911b7122c6b648bf95b6104a450c1811729220621d8863887a249202dc05b00c2066a420cc090a960dbc5078aa30ebf11246b645cb8d121a2c6b645c5880a39aa2ddc5551b11151637e8dc6879310f449643c792c2223c2478998878b26342b1898a807f) (ReplayFast.packedGroup 6 0xb0c28e48e192da2b3c4b5486390e223840b183110cea0b2442c81c110c60ab4429846d0d3e208c3f18dcd04a205bc437885f170e21aa470c3110cea0b2442c81c110c60ab4429846d0d3e20a43ab88e093df111c06548e188da0b3c430883706220c5c124807101c600ac636878304e5218e167885705862e7c438456d855e3b521dbcec9119d070616782c903820edc2b688b5055622522b6c2c90ada2b4444b456d85860aac457851d812a2c021dbc859055621520e0c99f059233f442c41438a3a050c35b830f081615b44be82af11c21a042608869057e319444383b710c63b745f388a7051e244449d8ccf0f261e543bb878714461d4c35e81c1118a27bc4bd41c180ea1a0411d8ca11ac22f0459c80c7094a069c0e087cf01c611ac3cf456d8a3a15b44628cab12f515b628e86b7061e050c260886910c63b7474b82ad11c2036433a828f122224ec11d8e570f261e543bb8787103e328413d869f0d3a110c234856c9caf147435b830f0286130443488631dba3a5c15688e104762f9c453828f0157357c19181bf0ef202ac59641bf8cea1e2440f8b39037e1a72655c51d0d6e0c3c26088690286218c76e8e9701b22f9c4538e570f2a207c715897502de32aa72bc6b7061e14740a184c110d2218c76e8be7114e357c10a8e5712f13b765f388a7051e24ec16182c9059e0b4416988e1118a0abc156897d110e319433a846d00ea1a7c414879d0e4e1d5c19480e30862084c01689670cca09b404580b5087a002a5f3c2ab17ce0b24470486390d225ec12888628287147435b830f0816050c4be8af3076d333e4438c651e1d050e76e81430a3a1adc18784c110d219d46678af91d2d333e434897b1b9a333c4bc81231a193b7628e82c3059e23145cf897a828714740a188a69c6f04ac39a4be7857a0aec74b897c973f2e7c580451d887614745f38f371c6e04bc790830f0d6e130421d8873162a214c4158edd10cd3c8621d830f0d6e13047924e3797ce38dc0b1830f0d6e13047904f3797ce38dc35b830f09820b240b18f210876216279ac9991da623a2790c245055e3c82799c07f111d2f9e21d8be70a3b0c3c35b851c97cf10ec34c830f0d6e13045f34f31859e233a790c43b10e538de35b830f081638dc1db84c108762f9e216886717ce3c82021c2ab008538f6147829f054238f25f3c65717cd28560f281e914291f0633a86210c46171c2c287c10d753cbe20380a108492b9633a87930f2a288c40f86bb0d36171c5724f0d99f222ba779c5650c3138de2608c289beb199461b4c29887621c23e0caef0d350ede7798f2f1e663cd409183b70f8237d432c8b9b150a31144bc88a712ee085414e83250f261e54511876f18ba04bc1578c288f833cc43e0821514fe25e23e0c29d02460c8c3c98a230f0e1ddc4f788c514fe25e471b82af0f8138de14e812306461e543b7879314461e1c3bb8c290f832384340823b102e328459c8e9d190a322413d86bd0346031c0bd84a50f821d92614c68d1d6209140b7806712ea0a2c2c9819f039d27be32c8a85188a2e6c453897712f20a7410a8c5b063e04bc3ca82af0fc209140b78e370b2625d21dbc2c3059e0b2478688c483bb07741db8c29040227ba79acf2f162a221a799cf2f12f5202640484a49e632a144534f2f88763bca796ca2d11d12a0e14e832915060372795ca85115d3ca6035828a9e4f033c14545c588fa1712792c86904a23c8621c885e821f19940874f1985860b3c16488571e1b04bc58080651d613bce28e84c110d2376476ec4391d97306c42f451d898221c2227c2af1c621abc3588e83089e309c1cf41ef83de147271aca771c693a5e4438c651d1311b477a4b379d962cda60ec6b11d06307270fc5ab035a076a60ecc1d092537e62d2839e8de319fc24d86bc89831304378899b0a1a3c626a7c2bb133d34960418df899230aac4cf46f181ca1304468890712fe1a64648850d1a4a259433780871e0e19b458a853911da1bc451c8893058a0a4c4cb89890252267c15e86a91166387c20d8593064a0d1c3ca82490fc2058c2804d258a1a10e45c48930992313044cd44d587420f7a260c4c11d1213540438c91080625ec547899f1a4a1052309c59d1ad113562608e8912fa19d447d80e5118a0b3c4ac897b133e3c8c4b383f91dba20745118e9712ee0dd462c89790ac619c433786391a9e10bc49280210716135454c8613048214426a7c0830eb20924470816f0476353a1a8c35100f2103259fcce7167d3b764cf8f0d184211b44438cb1010638ac4f289749ab317344eb8a231ab13a2626088fb01ca23141678e8914fe3c9c4bc8a8f12ee3c94492853f1d92267c50388e1057a25d43408f21114d3a26260897a9a9f25d427283088a2b13bc28a4a559de63b1a260c4c114aa021c201899f1a9e324420a8903151e34961ba8d251dd5353e2608a55133e021c2018f29082a23e44818f271a4a3a2264ec4011a9d295626080e514aa021c6488c9d151e0dd478c863b1c27091c77584151a4b2bec010856709aa03a40604c9d944223344cc82cf12de100c7458d25193a20ba6d4c4571411324604383ff082e105470983b1048e03a424a84490ff5295626080e514aa2a3c53f8f2703063ba25efc681192220ac3c9896b1b5225b2533cedd1109295626080e514aa021c46682cf1e52)) (q (ReplayFast.packedGroup 6 0x23841888ace860f23a4183888e901f0c3c0128c5f0cb2050c698830f004a317c32c80a71b9a09445478363125224ac497880f144e249a407c53b117113a62a08b1c86c710f4012430786360b246e8427382de0d8a0e1c34b09ca1e243f081c304f108265a28d6d03f3121435641e183f218820afc453090a11d46b68b451a5903b66e6886e804b009407682730a6a24e40a1840b03c220840af8a6283c3233442789190286102c4c284e913322c544cf888f051e0abc15e88e9115e1a0411d8209125a154c010815f0332066c0b18a9904823c6c1058369126a02f40608c6f03c2088c045880f07f2264c3c987950b261f2c184876f03a6107c273802f005630920afc02102bd08262748999133e0abc35b830f060e0af40a18ad91326153437b8a05048224d40bf85e10446082430d85a5036924d649a80c101760074049804695b30ddc46684e91332267c15788e904761a0415e88af051e2c544478985109e24642a082150b2631dc2e38ad9064a045c5028241018202ec0c98187012e3c2a56cc68118ee1e4c3cc878714461ee46b086bd0c0a031c07f83d907a2365a274c1430cea13a4496855300422b54447831b054220a43ce8d55101f045c49a832502fe203a274c14309d2223c09f80830176025c57144e98cea10bc18d896f103a198478440018a82163c1a5831b08da0a844118b1d0f8e1f8c27c863109d2103403c80010e223b1c6864ad5827e020c060415f82fe24d40af80c0954b198456a482182de151c4104939951e09ca431cd3f081914d6547887084e703b40128d2112722634503827286c71bdc431427384e6264c0a186b708160d8c29a892d133207ee010856507d21bdc6788e2306ce0e5c0fd453586c624b4010814304e619d44c2899309ca159450c8adf19e20dd445783471c56167440e882314461f8c35d84ff0b8e058c29a819d03ee253449a809b017d0d8e13981430d6e102c5528999119a26144c98363133e2e7c14782af057a23a4457823b085e25bc78b834b09ca20d4417878d0fc22ce40e1cb8b038613f2552c675130a3844457816b1a4a223c18d881d14461af424c842f13e71fec4b7427384e624b401089f314c605bc2af8ad893e735144cc8985133e14ec4f942738b9a14fc643816f04e6266476488cd1232213c4a58b15133e23a4447828f057a1a0462e823b115e20d441982150f3a1e343dc85fd064a2e1c59c827b0b12166408d81a1154909ce29f867504e631642cb882f103e0c6c4478d25115d321e29f8d45133226144cf89f3857a22bc10a859313e60abc77c49399a4203b401281430bf2102c187893903ae398c4948c871255398e2b38b8900421e4454c41d78bf205bc2ae8a27038236dc55e87910042298c0fb8a6f0716075c1f58238990f24e40a18d451d2e195c5f3c40b06ea3a1c1fc8e63117624bc4938be709ca1a046438c5c9cc7159c7314e979a622e244974e87924625c453dc56714f524e60a18f15085e24e272bc2bb048d351633a8d449c2338ac2ce8d4f90461f8c5c54ab7999e164c55b88029a8b3164417881f11c20c6c3c088bc92730ddc2fc840b133e25b44b5853f03823514400893914460abc62e88e8838305bc2ae81c09a8b25b42e68969199e24e454288a49a4300940a1886d10e2094442f8d210cae10bc4334d219b9a21bc6988a2710e623844354cfd803a0302667c2151a8924e64b8896911c225b21b1c98d06ee14e429e853f130a264c37b85ad12720d8c1cb83e503f524e637b85590b5a24e428745878cb20632076c58701da32ae6368ea3131a35ec4944c6f92de31fc4914c6d98da3a8c4c64c6d9dae2a3c217896a963b0d2c2c789cb1d0903b62c380ed163a280a5f3cec911ad2e1e14e8127170d2e7e37b86730d0223a415784530d5e11d45a24b8784260c9258ec0ed0b0e3b5c571c42f12dd29f6493887f1c56353c44e4a198aca29f2501c92d00423ada489c88f115e098e15d826291c314ec2c78272917b22246a788a88f030a7c690431b8542280a139c675159e0c6c4f940ed8b0e093401281430cb234c40c68b89144e09cc3c080ed068b25c4217892e81db050c66385390cb219b437e85171c7a03b41a28549885e24aa1a2c8b9122624fc2a4892686830d041a2851a91732b742c7831b159d161e2c3887090c716b449c8ae2907709ac725894d008e081c3104771842a164c4f986290d02058c79a4595895a3cba2c3c24d004a050c6e6825104e621bc42f8781151e21b42c388730de62a145298c3110aa219c43585930089161e430885d1a3a152633a853f18b22b3c41785950b0e207c3cf851d88ba1a7a1dbca1900d23ac2168c6fd0a9231c20e0cc6f144d06962e68e1082bf05fc49a87c881db3a1c4704025859e009407688b5076e215a076c02505920b0c0a180ed02be267c1618241012a09a40c3817d173d057e42c8a2d10e503b601282c9140a21647698872804b07041888315059e050c33a88630a3a22d441d88bd117228140b1816f118e01ec565859d10521dc43b98025039e057c43c82ad027e03b20afc67505a60b44236802d005e00ac636871109d206940af8a4b07f6203228ec8630cea0704188831505a60b4416782c905862e1c28e8b1c973f24d405c4b1d82c623a41398759109e252c447816f0f0a261439c802b16392e1e502886295a3) (ReplayFast.packedGroup 6 0x5bc29f82cf0a4235640b98793032e082c5aa485d83ae219a364ce9f00031b240a180010de6294c53d8628907716cc6d546c980021b240a186f314f6351c529896b0efb10bc49446c982860004364877d0ac634a421e843110b91df60a186f314a6005c0a1883b087a217453d88bb12560b3c2e6853b127218bc3408bc1025e1df467c88bc927b15dc2794939859e1aec4198a85117b1ee4667889c90bb29ec491483b9172050a364c14300021bcc52985f90286000453d88b90d32102c364842f10760b3c28b885f17ce24aa41dc8571cc622ea364c69910ce25b44cf85cd057a3a1c49e88a48c5325a4217892686c7167441d811d1ad100061b180008c071bf44e743638bf2050a108c7771ab2180c12f4157823a38da012c53b0b9a163c33a86c11aea069466a881d043208441de89d714461b2435d800f02ae0b3c012418d8ec605e2000c017000206344ca89830c5204bc16485f706c622346598af88c53260c67c88ad06c70d8c547898a86c738444958c1b086225b20c6c001002e0634097885d130e336c31482c90bee0c3c62d83631bfd217600b885d117a2a3c4c748bd825e0b24340801719b617dc1e5881d10521ddc3ce8321041622f40b5843d1272159c63f81971af605cc40b88c8927305ac6f5887e917b0c3c5478e0290bb04bc34085cd190a14ec41a882f10661e7440f87b9172e333c1e588b1106f05ac64043cb8b1e336c34e418d861e33e40c68987115237fc71e878110521e7419481230795063667c830f031a20dc2b38c7f198e263c70188c90b1e38f474c4837887a2a3c494418d99f22fb450a8c1b1c0a0c3c71e81a508623882000c017081624e40978681059200044ca884d128e260c4378cdb1cc62a3c495898b1c2222b40b58d25111a32fc236881d10523bd4511879d024e046c3f289af064100060c680010c532a3c4c04001831a0b243408017028612ec20588371cc62a3c494898f1286212c48a8c6d0c52163c50e86c10422000407c483785921a0400b8143097621cc41b885d10c229644368d1d103a03e463f8a2310be3224000418d8d02102c642882f103e22f40c68e6314b122f64c3886b0f0232fc45e418d990a20cc3da882f103e17343408017028637940078a59031a24bc65f8a7c831b1a04642882f103e296441987b5176e0efc3dc85cd0a76333c27287e1106a1dfc3ce82c9069623845c584fd0b1e058c458899f12e234941478657031a224462d8323119e084408d8a55165929664398d1d15e924e62058cf91272398c63f887310de21ac42a886d1a3a296249cccf912721d645478a63132a24ac4c1898b1c2222b2531c30f142a222c4c789291302380c150858f18da287250aca15125e249c44e8e3d14b308540d24a15942a22444448e1110ed28764c78e99119128562e6853f142a261c18388a8942b173449e88b10cea0c6c2c78d4e927b14fc55b493990e6217c43588551c2224d6547886c91c3316450e87d691731964698489f88ea0e7a41dc08f059e19d46318e2b142a084c40e87230eee1d8c5e0825b047a05ea407c11d1949202613c877182b605ea1b1c88905760d8a07cc675103a20a4511879d0d762ffc19083230ba203e410c81308e1b19d444f82cf16aa371c191869f1b36086408e8b7282e3222c0b882bb1982090a314c2a119b61d6444545f782463a221e5c889055a0d8e7198246860f0a7c762403f93ce0c6a012c3cb02f1005e0a1802504e2203c466803f06c624b400b86f70aca0fa4034c0690cc60604601883a80d31bdc1f485650d6e01a412482d302fa06142fb40698dee057c2b28241062e0c1c03445f78c42188c2d285ee80d300ec1f486f700ca01a4136893d022a324c24284750d4a1aac1cf86430afa186200bc80f004a0d8c4968271119a00fc4c988b9150a22bc10a86990bee08544c285930a7618a43b8816305923cd2004c02d02ce005c0048c6a8bef05bc79a8245057e223c091804385920a4c52c403f804a09c440788cd0286010c4c9803f087a24b42cac30702de0c5c218859512dd00fe407802504e2233401f818105a72e54410403f901e26144c6836305a62a34407898d05a6050c0218993125a0fa42b28999007e22ba18bc565129a0c5c0be8196819b027c066806e862f15944a685f7008d0c461568d02807f19d4012880f131a38ac40e8a230fca208c3f1859d09ca09c4466824902c613fc1a78355007e0c1e3328820807f0d1c511892d131a19d418382c30d761af42e984991e5e0d1c49686751296213c48c896f06ea0fe42508c25070e1c340248187007e23a2183c26b186e38ea169c0710286203c0128043132624b41f48565133219d413888cd1296213c71e82d3037205ac1158adf19f209140cb801f11d20aec0be82c9111e011c091831b08da03cc40e882915ca288c3ab83250fca038c02589ae85a7203c01289990cea09c446688af1c562074511843112de19946fa82c30d7a12647974043804a203c4cc8271119a050c25d831102de09240218ec11319010e0b7824900e2091471e86751296213c021869d103a20a45118757190a316463e87e511d20b4c18b8cf9055a22bc447846d01ba038c218844500562022021c6750b2e22bc03f8043060d0c46407802506c624b42f8899904e223344c28e8f062222e64c68cc5104310c44b743118a76))) (q (q (ReplayFast.packedGroup 6 0x1aec5aa81e518950036000815d119a21c40a180f9001a223c489893904210016000815d119a03e413b800112962464427887106a2145c2e88675028612ec00b802705423a24236831b0236049c40e88291046288c3ce87570f8e1aec35e8b5503d21ce401c87350fa61d343fe85d7071e15bc25283f9101a339c0658079081a00140704351800221c44c685d1001b19d4000894b1232213c43880171d1211b418d811b024e2074411877714461f1c35d86bd0fca174c24c800d13e50846108892c801b1cd41fc800d06a230920aec00110e2057476b896e84233844766415d80021b2443840f9917a0b3c01386b7064e0b2447482c3004e1adc0ae82111d9203e20aec2c3004e1adc50a8c3902ba03e2193c645119a2fd45dc88ca81f3191407c830f064e2e147508c78864f202421c8868842303e40ae8b8518f20b44732415d90de0b4443840f998722e1455640ad8cc6355a013c0f90a6a28b4013809d962a223a013c09d0246009c5ef8535145a233432582cf04e203e45f383270f261ddc511843d125a154c5de8ad30932190464d86be804f2f7c29a8a2d119a192c0a1809d04e203e42f8898d004e223c0ae888f09120afc2e682cf0d1a1e04359821517ca084441a88330f3a1ee419385fd0c02045c29d83cd015a2612108c5cd059e316435f862f0932171450989850a76333c108880082bb23a464288350f3a330c4d040ad89b2284a013c09d024614d4516898d119a0b3c13880f9004e20d43ce8c12804f027409185cd17be107429a8a2d119a192c0a184bb059e09c44a58919109e03e462c86bf0c5e19f433f8c6b04be097404680ad02ea05dc25287d10f9e1f4c388879f0e72009c1ea821902ba1ccc3cd4c6b8eee1e4c609c32717cf08547954bdf8a6a28b4410809c94c7192c3bb8a2319d62f02516c6b714aa000229ac0f90d6e0c3c29a8a2d0c8a191c63c8bdf131928b604e853501f22c54447812310c62a1445782150d6e0c3c00b8a2d064e25bc3c986651446298c5efc18113a63ac41854a63931a173435f849915a928b6218809c90c70b0c1648f2c8a6b03e404e86590002191c6988c4518e506a61618a2d116903e62f880f90c961adc29a85f101f2191c35b81a90b0f31e4450898c83532a3c2f880f90c8e027435b8aad183610f4494409d8352192c35b809d0a6b2fd454788cc813b14d40d486b7013a3b5c63c409d835214d404e86490c8e218a04ec5350352192c32386450d6e027429a81a90d6e0c3c2c348638c8a34c476b896b12ce10e46098862813b31e44c688cd013a355a2c3c58714ab2a3c5fa4587988a2ab42c38f228a6b06a435b85351871285678c887090c719bc4b74809987221c463f885e835306a42f880f900022f9c43847698c5e097a235c23b0d02202440b41a994c629542f88a150002005c46688e9109e24644a5823b0d020a4c5ef87930f2a1ddc3c38a230ea6205c13c827b1912321435d815b0ae2031c0bd87610ec61da4387879f1d8e06a4016846b00f2038a2c8c34f0b22218a2dcc5470b71298e2f88a6297cf2c444474a5594aa17c45318bdf0f26288c4748c8519552f7e2f880f914aa2bfc00b8a15064208540008f2a8c4f0fe43134b3f841a2cfa004c0730011026632f80988c4f189c6534b3f853e38d2108c6470421280677e8a00838714f40e1400d801a2cfa5dec64b1ded00261a6800896ef14fc67745218c8e14825b9c2c917bd10a629f84289083198442048158cc62052597c65f165d057e37b815e90570b2441547c38cba1f0a5a9c2931d390ac61588e1e963b007c76d4afd8c9a2ef256fc65f16a52b660a38d9c95ab19947974acf8cba38b255ec6531a3d2ade32f8afc94fb0acc7564a6381f23b2452a44d9894e136252cc663131929560008870942b03e40008a1510e128760938328942b36d44cf40f9800203e44cc4a0399ce097a07cc00101f2264a10ec21d008d05760958219064d03e600b80f902ba17dc1318001115e330c44749cf98b2139467d415d81f20b3c16482c30cea000400b88e9119a057444782ad188626343c0829f004a29bc4c24781911e0ab44578f331d59057609182a1063620a43ce8329042a3c3207cc001002e050c25d88bd02ba03e2131c29f042a2ddc3c040f9909e252c43885d111d20a5407c82630f0222ba131c263111d17463ac888e82bb19d40008017054211b418d8ef5103a20a4093811b0eee288c3ce8c8b18b21aec19085d1042a213c43888af0e461d0c3b18cab119a32444748b2d102e08ec048817b02ba203249cc02115a922f6167800110e2233476b896f0d9310bc5014171854222bc4748f331d5d00060a180011b4a00040a1870d117a1b2400080171272273c167830f1b4e263c4c585f702de05c44d888ab1c06165c50e49cf9b4e232249cc55d1af62a3c5348a50917b102c0a180010d920c3c0eb8da710d91b2600081431b4a00040a186c90e1b1bcc52d46c980021574534814300021b2474f8017117a10c438648bd9d3e102c18788bd059e1574205830f02de075c439886f10be19d468e8a8918b22af441785851af922f60eb885690bb15740b78dac8e1b25c4422896d126e243c461816f0cea0b3c4d88c59106a20bc3ce881f0e191b2621e80010aba29a4000855d002e050c205830f0d9221741b581d710e621bc42b86751a3a) (ReplayFast.packedGroup 6 0x10641a3824902c613fc3198365074220a43b9881d14461e1c4b7894b109e24643648123023a04ac18e8bff039e1284064430b8cca020418546c9804a261401c88e90cc6258450f8999052a0b2433a892d12320c3c4b7867f115e0b042ce8e2b1a1a120c044881d1052208c201824914461e743f1841902c62ffc35d832509cf0d1c1b284ff1c4a12841d084e70f5d19fe0b58a2e8cc700944968613887a00122c3c6b7002e191c2c340ed94821e4c5cb888e8073009449680ed119a12ec4cc8985007222bc0b582ab06c62a1c4b04363919a0b3c00282710cc6266201cc64b059e001413886751296213c14f8e2b05a2098c631881d02460474095820d1446223c01c873917fe1aec15687fd0fa6184c1b185d7071e1292309ce2b10461f8c2ce8e111c4a25840b189f881db00944c28025133224b430980ed083a19fc4b08e450a411ace2728d628cff0014450898d0c8e384400b86638bee1e02076c24d004a266433a892d1296246435b896f18f20dc467c88af0b3a38ac40e882313ae288c3f18bff0d7612842e380ed131a03840c089d31d7e14c2076c4e50a7a1f9457e8e250ba613e40b2834901d9184e012892d058616ec2e8cdf512dd16ee21b800481230ab44fc4025804a15745348091000a25c421b892e81eb03d42dd446b8d6e009c00089950a8a16d20fdc1fb08d5171621a89228b770ffc5ac87f916d902460488a31004915c61878c5e8123024401280051cc200043258e9f060d057614f889481230094002809111d20b24053815c83e31adc00085550b76108a048c0a7012205760ae8da50aba15544908a6904e505762ae86750d6e07c45478a69155a0004490895f12ae25740ae885c8aab009c000864b119507c637e855518e1024635b82cf01222304013800103e2232a048c6b70aba30c454786fd14d22ab4000892112be257467c853f0122228a2b7ca230eee1a0468c8b2c8a430204775446b88d6248a281c56f061e317c35b84230a060c9c290456f859e22d443c8535855a2ec2290c8c5110e0b446588af88a07230c44282d10112395c45244d99186259c1678f0488d710d4492402586c200921e2c40314810d860408ee686a3195c7364327893a36520fdc43f086e259a012c1fb00490c1e21d88c4804b009400280011cc10b4614f8612804b001435b802505a207c400042d18ac624846c48273886e255a108c59d17b1009601281fb8c8a191c3378a8f12ba009c1e240258002256c000896312be2a3c71e802512b907c637e81f110322fd20f8c6fd05a2294c55641e98d6e3a440138e6483cb13bc73941d788e6363a0e4c90b06e5063620985030c8503d631f86950d2e0d8420940e58de6120453d80e51a6103b60c687b081cb18ec31b88be800b001435b830f01ca03b407a8961119a192c26081c9145226620e4c0ed000a03d44b080e5119a192c167808713ca1adc18784c1010e100c20a84571d4e19d44c281bf01821a7c08b84d309a220744148a230f3a1aec19285c7041607244c987c10c3e14e42a683c50b0a139439841c98cea343454688ae81eb03b407286b7061e03d40e48a5509810726043840313ca072420a81bf0cda134c06041c9810e18ec3c88e12837f008436241a99a6218ec51f412783523cc207bcda50c06312431d86c481eb001407680e50d6e0c3c46082cf0c9613044cf85f903ae2a3c147895f12b6257429d80f912c60abc15e88e9114638643408f1e81db039400286b710ca21c442b82cf151e21b4076887314fe2c54093886f10a6216434080f710d2361c5b9886704a203d207bc6f30e1a29ec529886b10be238443340ed90ae0b3c68e81bf10de03b42b185f914d221a44338e8b106a20bc3ce881f18ea03dc42941bf9a3a19d4547886d01f221ac513816f0aba195c51288671b5a217c0aec17306d614fc290412781023ac207bc089048e0aec42a8acb01ed0396002812701ca3bb44b040e5824e0014187815d1dda19644b18d3101c9057600281271c7a3bb435b830f1d46257432384c10bf23a7c4af80f912b5049e00286b710ca21c432c8b8910be049c43988b910d2361c098c43310cd049e32c8d1d198e289c2b1886b10de24d407cc647004903de4f2886a81eb10cc42f40e18cb22962048c5cd060d0046008800f0a3d001635b80050c8e192c0488c79131a22844664091800a192c32480270d6e0c9c0488c330c8a30e4556866d198e1bf42b0837312a902464378ed712d9003603d80ba800b000407c815d119a00144cc800d0002050c013899302be0abc474823b057a22bc15f888f051e2e7c4a5884f0976005c0488793170e0c8c190811b041a1c7401c87d90ffe1d9407088350efe1e3423540e18d761af42eb838f0ae215bc2528b3907f23b3a048c23b0eee1e1c511881716721aec0f8857108d6175c3b387fe801b00040a180271326057c15788e904760af445782bf111e0a3c5cf894b109e21c400b86b70816145c13981fb130a24b427281c30a7a0d2c3ca8779105e0c8c1908b2d0fca03dc763874301220c243ef8b8b039213f2002c00511d20a54000815d119a08ec33a894b109e21c40a184bb002e03e400680e11226281c4c2859d18c638ac6b48213041a06fc40e81310f2a1e1c07a40e1852a08ec33a8017004e3a2418d811b024e207441487770f0e288c3ce88171672)) (q (ReplayFast.packedGroup 6 0x1e1c40f8b2d04f63084360844308d203ea055c001015e233401c88e904760014138807702e202aa01cc00100ee001405788cd04e217dc01c888e815f000403b8005015e17dc0ac888e815f00042c340778002009c4c98025000a0b3c2ca88cc802f00044b0801700020014019c43b12f5005e0008961004e264c01283e9130a266400280c9083a07a400b88cd04e217dc4478077115e0d8c0b582bb11d200cc057898d0cc20dbc6048b591ad902be11d82950002009c4c988af045600942b2800504e217dc32586751296246405787930f2a2b943bb8787103e11742348ca11b8502be11d8295000a09c433a80011296213c5aa8323191a04ac18e89af106a078c3c6827880ef192c0028271004e19d4000894b109e246414f82d11596318c106811d0256055c40e882910461c74511879d0f8e1ffc35d85bb071e11741fd85d709ca203411e8ce700ee09ca00bc1e9004a10740008961130a0014662898d0c8e005c2fb888f17da23a40578cc3115d02be14a80170002252c4278919000a2b2c631820d103a20a4411878714461e743e38bff064616ec0ab844504fe02bc387827386aa2c8a0f4c00105860b3c6fa88cc819300044b78431000900060128c1b0002195413940018002032450f40018d6e0c9c2118001000a029c4ae81e91bb229ec01241e9800a029c1e58dd90d6e0c9c21180010192009462481e91c7a091407c816f12b511ae1ad839e824f19043a440c9804a306c0128005014e0944093828f06ee0abc15f88e901921ccc78e8a7f151e2dca064c0050192049c15f8c65055e23a415e86b7064e108c0008025014e0944147896712b223144538bd114fe08543a143279af60092093c0c9004a0014093897d086a306c4b84127804a306c0128471024e00942b38471198e1adc211840b000a029c12880c9051e11ac09683270a0610d426c446b8d6e108c0128005014e09440648967122224ec4ba88c5011e11ac67c82ad114e31941684471804a306c0648ddf00090c9e35b8e6f064e25a2235c8e9047611c459643cb8d6e258c2da800085af0fa458e814e81db14ec4e740c981da0394076802501920d7c0f882411b5e2a220f8ca251511049e5c4816f1449032600280251892032409388e9059207c416b8cb3172e1e4c3bb8d7b1836232c364896c85af07c409388e9000a009406482d711620aec4488b970f26288c6428c7f131d0b5e012828f000a2e2463f863b14820b5c5cb888901f2222a16bc6810f261e54511881f190a2bd44c041f1824e009418781b90582290431d8b88824f0a3c0128c4901920ab4093878111122244446859d042a3a640d288791116153c663412785560a3c00280251892032409181270ada22a4456858f1ad235ec44a4127804a31240648127132a260c1688d7b1195049e00280250192085419487930f2a288c40f8d7b183631fc0f88127119e25c44c785cd14c507c635b8675159639bc62c898081db0094147800501da23a462481f111720af437985710aaa228c58d895f042a316c4ae41f1800a009462480ed11d20b2406483cb03e2257c66688c10476306c63f895712ba0b5c5e041f1819203b447482c9004a001462481f10796258c441895f0576098c45143cb804a31246bd855483e31a0416481f1172e258c4ad895f0f2a207c1e541f18bee11aa076c2af03e203b43c0c2ad055621da076c1f1019200142b682ab114603b416785f683e300943c087af199a0ab40f888828f5f1e040648025051e00140918ccd03e2258c46082cf06461e4c5118da511820b3c33a895f18b231fc4ae478181920014076864b0002258c4ad82ad05a2048c44140ed81da09ce5c4802481db191432c8001118103260128005014e0942012c273000a24b4076802501921e04240879b87fe1d223c0c00504e624b43b3c43d12c11d3624087488e670b24399470d886e24b2064c273019118ce0448c0484e709cc01286b701ca361c002802504e607ec072c70d01c909ce012800504e618cc32b8b9b0e9a397c01380010aaa191c622898a8c6700943198a7f03d22f7c4ab843312b109ce01280050d6e1bcc5298d470c662ab400082728ecb15ec145474d9242009c495474392da25e44158bb311191cce6dc8c688d9308ec5e04663857a3152319c6b71cf6000449041e983d200044af4613933200142fb8bc9111d16ee33a89e906460c8408e812b041a1ce438e87d303921294578456f925a139e21b896e82e30a540b8431d98b21f944d7403982de2f5a012c025125a184c4b08a31007105c614f8170839316842c687b681eb0ffc69e81c901e903b621f897a8073009401c897b125a10fc00240c9925a16ec4b74039804a26144cc894b1232001425d803911d20b24331896101920c74466864b047611c45e0896f1c8a15bc0764471852a0b2433a87790eee1dec3c4881f0f2620c413d858b0d8230845cb8bff088a11c218ec0250072198c4b086b7061e0c2c35b802518f225bc0648985007223a4331896113320b2433a892d12320c3c33f8a1f115e0b042ce8e2b04c6318c2418089103a208c201824914461f8c20c816317fe139c35d40c9804a00e43318961000a1adc1878271119a0c2c63c8025133226141878005007223a416482950cc6258413888cd0d6e0c2c33f88af0b3a38ac41187e3143e0b0424180890806) (q (ReplayFast.packedGroup 6 0x38e444941619222246c48781e3122d00de00080a7006e33e4025404f89562b52025c8b3006222ba01bc2c304fe012c3ca803703ce0ca2025c075000210ec2188272806f09dc13f846d00ea0b0c000843b086208f413987950652013c01b88290eae037407180fd00962d9201bc001058609fc03a843b086209cc3ca8329009e1d1421e831b0ce618b433b846d0d46055c03a8277058608fc0b082ab1626098c06180dd0eaa1f1c206833f0e2e1ec43c7872d05ca00dc08080b50007000c00d427388da1d4c40f80dd0636030c3398b131166229c4528e811615013e13f843d08da01d41618001047e0aac02788290eae03740618b1315761a4c5d68930809f000413f843d047e0b0c18d804f0ce6058211fc8af113a07a62868b8882c3019c589404f84fe0c6c33b862d0c5619cc23686a302ae0b34218843d087600040278219035a163c41c8eaf1091013e23686a3058608f403a8273135e07a4027804b0556038c1318287047e1d443aa819f0e8e1f1c05a840d04b213dc1aa8160852b243c148c6e7161509fe3c08cc882c3055c5958161136509ce48c891b121e245c48486e51a9508f64278851108e39f411e884484c706b42cd823f83d22e744b48989195e25d411ec693161507a645988a7115a229434981e38dd62c2a0d6c4691d7905c644a8c431155055e33c851c825708fc0d18b3881f71a543b240af99f222c2055cf03053e0a4201cc689073d009e0108d54804b237c15688848003009c01280010072261400b812b08f223d45098b50800b10d400240398002005c013840b0d321adc18780af0256122c47a8481078e172c05588af0b561abc3838039052623a40d6822b1d6500e60008005007223341678017004e04ac240897b04e21adc18780af0916172c47a80ab115e16ac357870719321e4c3c385ab119a08ac0b581db0562067c474823b167102ae01380250002001401c88cd04e20b3c00b812b090225ec21a840b1c8a123c6328699078e115c057829d1e221e4c3ca877714461d4c3f080fb131a055c07180df00e2030c20b834709ca092c0b1806f011602ac27e415780020094013840b007223340028271059e192c00b848112f610d434c83c71e221e4c3bb8a2301f626344a5884f123200ac016802f028618bc59b414384ba097c0bb817516f502ae325825f04b618bc28c80aa825701dc01340fb8c9625bc7228ad2815f0a3c0008039119a192c167800504e2009c2058017055e23a4340823b015e23d424086a50d5625ec21a8c9912de39143c987770f0e288c5968b390d761af4045819f0b8e12642c18639084902be01380010072233400b82af11d208ec15f888f059e0014138840b172e1e4c3bb8bc11c8a1d22034c51511e900e60008017004e00e45d9888e807300e4000897b002e009c00080050d6e0c3c50f82af0616010e21a896e8073000400b8027004a1204034803913261bdc4df8b4508021d240134039804a009c00b8481000a048c000840b00722f9c50f828f055e0c9447487930d02010c51180ab131a03842e38127030233142974069890218fc5a585ca804f00044b080271326005c03488cd0c96050c057888f057e057a057c001119a00140918001004e264c012864b02860fa400b86f7059e09c45cf815f051e0abc15e88e9115e02bc218896f01f604ac18f879314461b0c2e38ef281f71bdc5a286ab16b501a60008961004a01a407d814280d3000400b8961004e264c37b8068815f0a3c1f486f70246126405784d70f2a1aac18f812b84162d3207dc6b70c8e31e4662898c815f1d4c25d80751296246424c84d708ae121423a8431023203740718d6d018e00bc2b58a4880d300040138993004a0fa400b80050aca01a201cc863002f005c01280c9000226140008999000a00e44bd812d002e02bc4668271059e0b4478288af1caa223a057c0fb000202ba087c841131903ee0008999007225ec00b86b7053e2b2c40e8a23143e03ec745896f145e090408740fb8002001401c897b058610d42e8403980720094064801681f303ec2ab8b2501f2168c0eb40fb8c8213bc0eb89a681f3100c4d340c98abe05bc0408ce2807300044c28039015f22bc33f801681571adc35d86bf0c8a191c3248c79093226347228c1880ef100c3a44039807200044cc8025002e001414f8acb103a288c03b88cd059e192c168826317fe045c09189930932223c1f48e8c80ef00044cc829f159620a43ce8039002e001403b832302460f1444740778002266414f8acb10461f8c2ce80170586287c621898d09ca28bc0b1824109fe100c5224039802e000401c867f115d00e600b83c5143e0c3c0dc82c1000226640028017143e0a3c56588230fc620a43ab879d103a288c2ce803904e2233401282770a6a223c0918b87064a083451781630482100c20a841708ae075c1a3856b09fe01dc66284e5131901de4a5884f12321adc4b78c7917fe1284251871d0e6a1d2c06580df005e1eda01cc001000a09c44668017143e0a3c4cc802505860b246218df511d226341ba82ab09ca03e445789930b3a2b2c1f4856510460e0c3f183471ad613fa00bc001000a258401980011332258400b8077000a02bc46682710072184c4574039802e00044cc896100ee001405788cd04e217dc0b886751296246401c88e9047602ac3c987950eee) (ReplayFast.packedGroup 6 0x102c349843d086224b44b7830b07d20c5418d8565128a252402b8bcd0c460e3465485051c45012e0168142807f00fc1914025814e00940188033014e009404e82b1111e2be415688e90cf6000415d804b01d6000c25d81351cf103ae01280a701d60ac4018809c81d700940538031006600940538031004a05840018001014e223c57c82ad057623a4025867b01d6264c09ac0b31a1903ae4478301026a0d8c799848708ee03ac1248d6d037a17741f78235032626d21b1c4db095e204402343598cba2c342558c4102122fdc1038304847b101425889dc804b08f4012843b110d0d162d4839e864f30fc4b7431d82120c12012cb15004908f600080250dc208f455e888e86371bac61a43158dd60fa425584de837b197c6b683030d1e06f20abc507060900960ab802519e634140f3834486231a4c17d831083fb0bec13541578862055c012843d1e39055e0128157086207f2172cc0f042a0b920fec00315f20ab4474867b13d207f46588d4312f208542cb82e58642279c40941fd9a0a35ec21e892282af10c4012800315f20ab415d88e90cf627a46a181fd02ae230c4528ae712d907f6658897915ce23120abcd05004b04740ab80251331064e0c9806283c716bc2ab8618804b000c44782ad11d219ec4f4897b057622bc1808431111e197c4b784ab1b1600944c982150b2e2de2012c6eb0049055e0ab8998838727b434e4157911e0ab415d88af0862000c474867b13d225ec00088cd15ce39e44c9823b111e0c3c4b7865d0956078c18a863f0d221a3c3658d6d090e055c18d89fd026a16bc4968203130a1f0c4c683730c9e070c2158779138d078e001867b13d225ec0008e7903c60b9208ecaf9111d009609a89e3004a11dc6b6868f03f903461918321023a034218dc15707ca252430f431589561dd42ee8207060a04d408681571ada10146f64307876a13720fec6d10bba0e7c0abc487192903460d681570ae5000e2188001000603440fe843b155507f60fe8001133509ce091807501b903460fe8001058603446fa897281a300040fe88d1058a23b4001899d171e0b0c20583151c620abc13980d11d060c1c3574315800207f446882c511da000c4ce8b8f05860abc3588e830d5e11d4183cc2717950b4637084b48593159c66842b1806226620afc97b02be264a155c53b0fb90a1e36e8286815f224414e80ae852b0a4c41b42918372301a143c6d30d6230bc13fce830d5e15d41cf4273855e3072100c57f040217aa131ce830d5e15d46b6423d857e39d20fec43103f903f607e8b0083fb000c16180010816029c0fe82c50876098c5c7823d1bb2230c45c896e847b2c34462823d12f5098e4b889991a0a25f211ec6dd14b907f600182c30816029c0fe843b11d209cc11e82631bb108f6157865d161a08f436e897a84e725c44be82911331098e4b886e1055e3a0c35786b1050e15ec44f423d850e1b4c74186b10afe247a0fec6870d2623aa0f1c68f0d22264c4b7888f03c635b20f3c5671079000e00080030201078e37584ab07ca121c36b84dd0bc604d2012c135090e278a001c0250586000c20580a703ce078c6ec41e78586000c012863704da09ac0f3882101fb1b9c07e8c7083cf0b0c001802503c718dc61b4003800623a416288cd058a0c1c01282c50c6e1b9c3358567087a22ea0dec6eb0daa1b4c2578b16804b0094000810193361a9c5348001087a2c3a07ec06501f900de6a188ca804b000c47482c5058600940808025006e39346ee410185860b1418380378002143414886e7006e2c04638806504d603f60c48248806f1b9c000850d118619ac2b3842f117500964668df51041000e16180031296009421d893a804b00044a98693052210c449b400380060a7c150827e8007000c0968123000210c416181010049000e21d80a700020b0c01b800304e205840de831501fa1a4c4cd81cb84a210f449840fd886211b403a81b904ee0b0c11e81cb0b2e1a8c41488250eae1ee406e80e3018603f4015828d16ca07cc2fe8539180e0d8a0e5c2ab0cbe2adc13581cb03c601ac14641e38afe07f20e5c2b1064d06f60808a11055a224c018888e82c309c42b888cc82031a4c5d281e2800710c421d82c908da01d401b82c30002000c194831d14761e542cb859d0b1a1d4c3e2881f01c6055c18d802d0ce618b40b0840d087a1eb2001c03703ce084c10a82c908da01d413b82c3000208f41398295037a055c18d86a304c618b40e581c90202038c3978755087a1d1c3e380b5000610320dec1e708da01d440e882910461c9c3ab87c701ba038c07e81bd038e00b4017871d0e6a1c945b287a50e96339c39489ef081a10f41ac801b016a09645828b7a859300dc16883290f2a207c16485971d261a74339843100020e3a14ac91912220a5448d438f858600960128a1086c70d8c19f899a86c70c9c19fc50d0cdd0c9e4bd896f0cba30b2012c277055a009444988870522223a18ec4690b4228ea185ce7905cb2c2c4b742d1806e0854164c00108760b2416182730512019c1648246859f340c447426382ae098c2d086a285930ab4449888d1a86223a11fc6db0cba08fc4b642b19b761b4a155c97312fe265c2a2899a84e718dc349897f132e180c4cd42638426085453b8cb7196a098c59f8d43109d098e6a18918847f350c4b741e38d26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d421f84350d26264c4b78e450cba190c07c80fd047e177427940fd89321b1c26283cd07be18741d085770b8503e632e89930daa1b4c24c84b10bba131426a8d6c81eb246442785390aca13e427d892d069a059438840cb9326000c4b086b7061e029c4bd8e7901ea032c4c685df136a03e407e837107d22cd40a7804703ae1a3c28340fd8bbe196c5a78bf90a62251431e8d0702ad03e62ef865b09562b3c65e81351ad9032e07a86b71cf225ec4c9800312c20c3c0538517019624b41f480f906ea0b5c50c838308e610440c78bcc81f31974255831b197a075a065c517000625ec1bb80ca81eb000c4bd89930a9a159449680cb86e610dc4b78e4519b1014e00c800312c222bc44789990196165c02940cb915e0a7409188cd00062584065821506521e5440f86a308ae119c4bd8101004a0b1447480c9125a10dc4b7865d01e9032e001896100a7014c21f80c91259014e001896102de264c2ac81e50196014c4bd40cb8c7a0552029c00312c203e449680530cba139a029c00312c203e406580531319032e4738b5706e1014e496800312c2145c1b98ce509cd009619187930f2a1ddc40f8e7f0ed21a7200ccb15004a014c4588d43115a0564454858f00a622c40018019004a056445488a31a6e229c0968d43019622b2077c2c305f60c8c47487950cf63a92065c24d0a6a02245d88e3d0492204c4748163105219ec3ce8de106460b0c0b84053804a014c0ac8d43181e26542c98986812323546878ab080a7006401280530cbe2e240448ee6806f24bc01b898e80a7009400189631a860064012815900060a7c187895f1c32014c4ac80cb16d5014e4af829f0cbe2be417282c301fa09aa012c02500062ecc4b0403787ae14fc3024025915e00644cc829f0006258432f8a1f0a6a02244748249080619ec0b789850b3a00dc31e86910d1e35b4246802509ca263462181810d962e542974037819a000c4b0865f0c86138c01284570906123423d80e70d4225ec1cf8a73105204b42be80a10f3a0c8c25a8b98804b26140b18419068e272c27f4019962a070400c8053004a2254467803717da165c10a8d1716d5014e00c81c1025a014c04888b117da350c66d832311d222b43ca867b103e2bd40ac88a881231adc286809117123972048c053025a0a7c1918795103e2fb4474867b02b21a746a18c0e80a70b14014cbed11d100660e088af119a266414f800312c204b425d80a7012223a4162867b06461e5440f80191592261200cc2c504760a7c09683230f261ddc5e0896f0cba19ec3c3827b018609e40d081a3034e000c7228795103e1e644b089191296213c07789930b2e08543518e7f08ae118c22c8ca11afe0f6c3d88a4b125a1c4400c802900a503be0b780890ab20794104864309da2634539864f138d0246044829f01b20c3c34982ad012205bc16780cf14e6261416180ef0b3a0c8c22b8d84838307045f681f882b7056c0d541c1919a25ec4cc88af038223a411d82c50006040457389930432097c5e0825b0c9e25bc0b987c31319086633d829f0ef21ddc3c4881f0f2627da0e0c00312f6258424181c1022e0ab431942098c7a18fc34885110fe635b20e0cbed11d202ac0e081f991d2072c69b897d118a2b9c45341cb8d6e14346dd866c8383000c4b088cd12f60b1411d848306461e4c3bb80891782391420a415d842a333c6df85fc8203022c047896f1c8a2a52001c00100060402075cdf90d5d00960ae88ce8007009455e800281a31b7452940af82c61c7a001c025000602bc447829d1e5502be7148002804b009400180af01560a5447440af80062fb405740259c7a000e01280010006266c05381ca800700040128e5b004a000435384bb004a000406889971336246c4a9885101d62aac001850d08162e2453481c1151e24c45df898917162642075c0250002294c4cd40d1800200944cd8001004a396c000850d0c05032e33d831111d1000e00187e70fc61e7441180d0809f0bec6fa403f8f261e543bb881f04be18bc57a4025807e377401f80251836220201fc025107a10c421e856711b234044914033855e0edc49e86ae804b00cc012804f01d605840658993007e1b8401940cb8dd600ca027c0cb02c210c40278032837b0fb45a640cb819600ca0d6cad7192e16945a284f3195103ce4a6861e81a719743588ad7168a2b3c20284b10bc6115436a828301a60c12065c0cb01d710c4027c04f12dd032e4108001004a03ac01f8b8f161a19742558bf7040e0c3c46680cb11d20d6418e830508ae121423a80f3022235b42b585750bca2634327898d119a08ec48c894b109e1974255803f17ee171c03a8123000610f467f84df152624b41b4837d06f60fdc73489850a76139428d87f10fd61e743e287e10eb60c7c2c8868504323b82065c001171e06f41578262807f048c00188cd129624644cc846d064600fc3c987950c5e189433b86790cf61ddc3a9881f04be09cc0d6808d0e9e032a0c9cb0d095619745fb8207197a2d5c0c981f9063a0c1418a811106e610ac202839e83f3064c32e84ab197a2c341cf81bd88ea101422a82830d61064e2d881f881d700044c980eb171e208432e84ab16ae32f4104847506360dcc11e40eb93320094091800301d623a433d803e826b0f942ef854d075e1b5c30c8949060d03ae4c984bb0002) (ReplayFast.packedGroup 6 0x10e447d41fb898230f47688b7e83f3102c32b88f90caa23fc69b890715fe23f42fc890116ee398c47841ed8caa23fc31d80ab10461f8c0438249082e058c1a38eb9150223f2055caff0d8202ac4838d3711f502ae0f6828f01563244469829b160621f20f6c69d0d4619ec23381ed11a502ae44c8699054602ac0f6c75910f9079e2cb82a30d45075e3d187be8397198469341c18cbe07f207fc2dd04f603fc35e41ad85523b0a08dc7a106420c8c08d8572835704a414e83288327197c1358c03060505c60008965000621d20afc657144d056616d827903da1aea0abc395073a16fa0aac68d0d61053e1ca839d0b85047e0498ac082032afc35740fd93ae288c7008c5902e6364207cc001115e1bd444c40f197121b12073c06b0171033604480cd141102ae055890511320a6446940cd8806123423d865f01ce0e7c07c80fd06ca35ec06640e7891a11ec32f88db073d03360448bb101ce123423d8483091e197c66986c5019a0e7c53983010d1e0284023864306ea03c458e87090afa1b4207ec089158503e63478d5081e312d4228839d13b503be04380c0815305bc2ac819c806f0f441ec8a0080330b34651400b80322af401b867f001501a646c8d0880a71434069403f8592351c33483730aba0d4201bc00312c6006400580030d6e029c6a1816b19f2257c4d888e9006e230401f8a5d0dce3762027c81f17dd00fe0018d051836398201bc67b0a1a000c162823b006e255c5e087790eee207c3c98af50646256c0968a6514ad00de001850d18362484336843f14c9006600580030cfe2582005c03f0016197c00c805300d203c45c48c450dce319436e8a3101f202a402786e50dce1b7432f86b7042a00dc14e83291556259c4928a4d12ee2b6c3c98c0f06d6275c62b80ef197503e637286dd0d6e26546dd888d115a262c4958e770102303c2338d7081e3197c069cb8907fe1482027c11f114d00de14e821511aa1e643dc804f130e164c01b404f853a013a054c0f9110d02360408d6e80a700fc00c86b70006228c441829d00d21b945328053155101a60058a5d007d014e4af804f88ce03f201fc03f009e000c4b0896f08061d3421a897a809f0064001896100160c3c32f8a1f05820be455b806b0fea100c0d9858115bd012e0c08bfa807f0064005803f0096000c4b08a1f0d521e6a025c8af0032002c0018961007e012c027897b0602362c01d800312c2287c15788e9111e197c0298071193a035c0508a7280a70a744c988d50f321ee43ca8753042a000c4b083ff02462464427843f125a03244c285930f36115c47a8a8302323a5406382ab1319013e18086870cbe12ac4df88a118ce2fda025c687165e08d409a86b7114206b447a86ab0bba186c040824903122e5201fc00312c20c3c50f804f0581006e36e86870d6e14341578d230d620a1c23c82ff096a09fc368400b807e2af401f8019115e223c02980d312f6010c46680d312f602a414e88d50f321ee43ca87e1000625841ff865d00d226142c98ab1125a02344c6853b09ca006c48c894b109e012c005408d8cba0ffc1b780f080170a7446a87990f722ac42c987970e8e1e543a9879313ae1ddc10a864f0a76139430289a9167a002a025c00312c20a7446a87990f722ac4496859307fe1e543a9879313ae1ddc10a81231232252c427808b011a28dc5668369131a193c29d84e50fba147c59e845b009501a6001896102de04046bf835f00d1040607a897a8153010c29c829d11aa1e643dc87970e8e1e543f087530f26275c3bb82150246000c4b089191296213c1ff865d020226142c98ab1199e181459e892d0aa6263432784e50b9e02a4005801b80e2358c20b400b82460a7405a84c301c600b4005801b059a280c39540a98c9e14e4045808d146e1f741b4845b0a3e02a4025c25904ae012c07141018abe03d2069c2150006258434386e109021ac4157800312c2120437088cd0d0e0c3c474835916a625ba029c00312c2264c4478053061e04040698042826b39c45b140d38dbe1a1c32e80d308f223d45a285dd197a186c259894c8203159407ac43f1259014e4c986df00062334343830f12f6057c080819312de3c043288123053a0b1411d8a42807f006435b803f0a1a014c07a80f9026a22c414e88d50f321ee45c4892f1562261c2ae8a69086a25c209ac2a108ce03f45c4811f887e227207ec5971b0a235207cc89110ee0a7c2cb821511aa1e643dc8b8910fe0f5c55886050c02222429c853f0b8e1f54605888a81eb03d435b850d171234dc07c8a6903f503e62ae88d906a207ea07ac6b7000629944ac8a5303ce255c065c4371241014e01f81cb1b06158c2b3843f125500fe00c88af119a223c4cc8053130a032c2ce829d024624644a5884f00060854573832914761e54233846f08be1dbc40f897b0b1639fc08087b7007e1db416582cd0e3a00ac0e981d102ca06aa065c99900a62614457859d0032223c14e8123119a252c42789930196119c3518a3b1052209c1058213041a1e743ed811f18ea1c9416182c50f7a23a434980f5131a196c2ef854d0da61b6c21f8435125a03f419340f5919a0064457899900a62614065888f0b3a119c14e86a310521e7463a82c511d2048c51d820d0426213c4a5811f0e4a1ef41618723104e1f6c41187e30416264c001851709ca)) (q (ReplayFast.packedGroup 6 0x20740b289d71446380462c821918fa05e40818d2e8a6f14bc4bf800112f237f47294535800225fa297c0a71b46002c47d450992f6142447d8001155614b6286866c8a1314bc296897b12fa0adc37a866d0ce218dc12286af1d06142453f8a85143e38fa299c6b10c6e14c637a866c8a5f25f415b897b0dea2e34358452d92fa0adc57c452b826e0892294c36f05ad149e1e586d089e3100c278452588b21be411985a508e2186a0e6c12b055507160e681c50bf9148e0478b2c83ef195c53488d9146d017619b81f7020e0174023451f81021fca28ec99304e621ba155c297055505561578154863315941f683188a2f0a9447442f98a2e286a100c5170401001e17c80068397072c00342fb85f6001a019c5170065012e02580068a3320640034515954a001a285cea3000d141e28b893c815b02b400345059a36001a281c5b9000d13f674a800689ef310c00344f39b42001a278c815000d13b6297800689d32a3c00344d9983e001a26acb1f000d131661f8006898731fc00344b39812001a251cb41000d12866a38006891f30ec003448d959a001a0bfc17f000d121e294800686df0dbc003447b8bc2001a23cc5e9000d11de2f2800688e3176c00341818302001a234c52b000d118e32d800688bb1984003445b8caa001a22cc54d000d11562a38006888b154400344238aa6001a20cc54f000d101e2a58006880b145c62344018a2e17aa1efc537000d0f6e298800687ab14cc00343d18a5a001a1e5c5df000d0f1e2938006878b149400343bb8a46001a1dbc51709e50e9e2788006871f13b400343758a2e0dd21c0c5170bdd0df628b856886e7145c1b9437b9356001a191c543000d0c862d18618862b08cc2ac862286170aa41588337046f08c417540fb8cf603ea116c411018100c619e8337045a0baa00dc337067a08dc1754007931a001c47f830b0002264400d895d000621b469b89770cde10e4494855b1cc5006e00388ff0002264418a80310036100c3a4800711fe00044c883211a6e25da190ca31062a001c47f830b0002264425d86930c86286c2798a47055a3c9a018c00711fe0c541858001132200c434983ff0c86021c69b87591e0e2c1c51c8a4709e50c5600388ff131a0c2c0008991062a0c8469b866f0cda28e437288d90307021c0c181688643001c47f8001132200c44c64315800e23fc0008991131a0c5455e898e862b25744c6800711fe00044c8800310da34dc4bb832112ba001c47f832311160c544f2432391ca001c47f898d00022644001886d1a6e25dc2308323119204a45988439041624a40b78db6864f1b7c56b41f58d02293a07dc2991d5103be01080ee800f001c4c88da31319001e0038327131603ec15988ab056e263c15a888b054a239419188c905b207d44bb82cf15de3a2a0fac00703ea2574217898d1c2a24a20fac1f5131a052c07780870e0236cc336863b0492105c1b1c50b07021b120fac007083a21b44c6843514a238544bb400792d6001c4c8898d0dd2294a003c96b01f60acc45582b7131e0c9c4c582a511ca0c8c46482b511160a3c5f982d9000e0b3c40e8a2317fe12644c6806903ea2572034c06914d1001e4a1891510960b642cb867b04761b045be8311103a20a441380c5018e1e1c5118773094a2ce409581590f9e1f4c3ec81a70e361e7c39c802d08de085c1ea873b000e074a193cdb1131903ee4c680fb105a25dc50f895d1c2a1df207dc327143e0d8c4ae40679d62019c07d8e0a824304840714363897631ca18dc0c504f507d660d831a83ab07540fa81b286b30cf419b82f10db10c8e191898c8133026400e8eb6864f267c4364323864e25dc5af8d3706450c9e193895d1af60c6a193c659171224a4776843f10d90c8e4c8800111fd0c862058e63063710e449443158112020c4ae800310d90c4613d8a0d0d390c2e4c680010a1900c6436800b8062002a183c58f0a8213e217dc0210aa6066217cc4ed17050b962a082dd83f2240a16dc681034e0eea16bc407012e109a167c46703cd04d622981350d1223d2158c33d066a051c17542ab8d0209ec59c80c50e250a560a3833c850f378c7454273861e0a0c6d182730dfe372c1438b7502be29a41ff86571836236451b84210136270425b4287951e10741ba8ee903072a3c6bd818285070c3c6fd8e5312bd017e1d7805f0c420cec61183f084e72bec77442638d1e373c36942599b361e8475d8a4b0ae6287212bc59f03a60e9c280423f8006002c4b28973007e266a072c55d04ae2bac6d380e5047d095e12b864109de2a844d3425786be2c942d480811542106a11fc8f111f60dcc2198d9311f108663408cb883f307e410c423d8cf60c2210cce53120108262ab895083fb02ac62f885a83f70ab443e41f99bfa02ac42d843b11ee10d447c81ed8cae034a0d4c43b11ed03de68a86a0815707e447b8087015606a407b8900835307b40d488fc83db07e475c88f6835306a44828aff03f223dc043858f03da19bc29c8a8f11fe13945e340ab83f223dc04381fb080606a4482865303f223dc3368a3911fa1adc6ea858f0156208c3f1866f0a72021c20b8347174e3a120d4c1f911ee021c55e81a903f507e6503840b1cc623c40fe81f9120a1bcc529842f11f107e647e88f100f607f469b890715fe07e433a866d1b962e4c27441fd91e2) (ReplayFast.packedGroup 6 0x164c40085fc86f3179447b82db12c60adc57942db92c2256c2fb88a312be164c2f789650cea18b446e829901f62074411882513ae288c3f184a109ca14ec2e68d7519ba2edc63e84f905b633540b3821706f20e8c67b81d68c5b257c2f7896512c2179447b895b16ce058c2fb88a309422fb47248d748c57002c4b046279562343c19246258bee258c34680670359075619a83370db227ec0828695050a07545b3461d804201ec71346138db20cea301c2ef029a0d62300c0c70bad17e619a833702761b620ffc16b03021164115819683bf000429641db83be076c02a810903fd17de2f289ad11ed17962f285ef9b3225822f5c567124117a66d88d4311ee179600089648bc302dc19e45df85422e422edc13b029a011a2d0c9b912c516561f4838a8ae30fbc02f422f8aa608ba0ffc1ff008d0d9e2b28594854f25343104031854e00c419a814d05d50b261f4840706de15c416484e115460d9a2b8c553029a04ec2b844b387fe11741b78421080e12ca238c7a90fa50c8623883208a4f118c29341cd88ba0ffc2d04127824e072a002c00503990aae00282aa84b3001412c411b800a046a0e4c0050391175e00289b2828700140a145d1800a203a171c00505c5173e00286268b9700146f445bb800a297a10dc00504350b5600282d485bf001416f45b9800a292a1c8c005072116d600287b68ac3001438e4529800a1cd228dc0050f61146600287228a0b00144e644198a0a06045ca8370878705bc1e140d18a6e03421e1c9c900021a2c344863d14e2240c626855d0f990efe24e8c7c800b00144a5409b8042052c05f833b01361b621dec3eb029a017a164c36f0705034e1f48382802f11742944005800a253c1de85190c8a034c00b866c81a70b2448e80d3087224ca1dec2c9123a034c49985b50872005a164c0d312660b2400b83bd0cde195c2168936877b034c4998005129e0b2400b84610a7215842ad8419128e24fc1df858f0c4a28d444d42c9859224dc2da85390ac2156c20c8947127e19341df40d39296146c1de891d01a6195c1e140d38a360ef448e80d3078710cc49b43c1810e1b12069c0d312950ef64a58005129e0f0c1de85b910c2267c261828f0b7624fc1e0866f1af214e44a3858f077e189466a43c1800a253c4a585b910c2267c147808707820f0c31d86450a1a105433a8e4108ae2dc22ddc08706be36bc51c45b98a3616e421a89368b73306c4a5451b8a36005e002894b0a96150c00b451b800a253c518893f129616d47298539128e163c3368005129e191428d850c8b6b19c44a5418b8c42062c1ed44b387d2129c1b784b308d60e0a00bc8f3002e254a2d6c16f03c91036239839e877f00144a783c3077e0ef420645a186de10822c6c47f0e91161e242858681a3121435a400581a223cc0028d3912950346002894b000203444a94005926e1634002894b0ace10cc48e40059296163449b8aeb12a6001453c88f28b1b252c49b85a111e60adc2c688f30a6e19b431b8b49090210c449945a19296000428685450cd9166e24084d707d216b430588bf0c761b422cac3e90c4516462408a0a8b1b267c430458788ea0e7a2bfc4ab0da115ce24086b08ae3011c112847b0c4115b60a584e082370a8408d41cd852e07320a1c64f028500ce01984a0862319ec18841598d02056207fc68101fd146628c8444803309c400c400b814e002a10cc64b043107d632581f483c70f8c0f145698c8e266a25dc4bb0e09054625d815082a712ec0a9449589761252249c4bb0925137e25d870887e312ec1f843f589760fd225bc4bb096d12d625d84b480bf137c02f44dd89ba017a26dc4db00bd135e26b805e89c3138402f41498292017a0a6c14d00bd04e609c805e827704ec02f44a7894e017a23ac47500bd134e269805e88e711cc02f414b8296017a268c4d100bd0fbe1f7805e899b133402f43eb87d6017a1f4c3e900bd132e265805e898f131c02f44ad895a017a267c4cf00bd12be257805e895312a402f44ab8956017a1f2c3e500bd11fe23f805e890b121402f43e187c2017a2aac6eb00bd120e241805e827f04fc02f44898912017a2a9c70300bd154637e805e8903120402f454f8dee017a2a6c6e100bd152e380805e8a8f1bbc02f4145828a017a2a2c6f300bd150e373805e8a6f1bec02f45358b4a14be2d8839e87ab11741b783d48a370f041e183bd0cea337a28cc3c3077e0ef429c85630aba251c49f840d8b1e13943f442299c32257a10ec22904390c1e1a5840d0c620c1a284c22705660cd2260c2b3143d0f7622e836f1ab9017e02f897a876303846f841d787460d5c0eb83dc86d7171c1ef423d847608f2158c14719f9060e15282b0817308cc1584095812a01ec5538ad91cd60bbc5ee80b8825f0ec41d6838c80bf04bc434899f025e21a450284e902de017c2f8812f10d23c544b3837503062564731842f1249017e0b789750a12017c2ce816b114d017e2978a5312ce25e428c8bcf124a0dac29e89ff09ca058c27d87df13ae146c2e3805f1a9a231202fc12f10d225e4297851914a627fc5e7824d1a86158c26082a50466017a297cdfd1b7614d2097c12f12b2220409789591836376a097c4e9146225d4297897f0a6e1734284858f000223ec3238675108e24ec50f828f054a0acc0d286c11bc204bc4538217041e))) (q (q (ReplayFast.packedGroup 6 0xdcc39e419380b60b9c6fa4191851e0a6c799824282d3016c179805900c205f40b4809910e2010c02d82f31be905a62a38168830b154c0b4c5db067503366e28dc0815b0ccc17388e88147374407d40a185860bcc62e899a80db151c2a9899b1aea264a030c05b0096327c4cd806102c605ac0b788af130a13940368961143e0204201828f054a0adc47489990d0216746d486a110461f8c52284fe80db2e544b78099086221c2031c999056e0ee2030c099145e2584169887080b70264438890300062584517806100b6240c04c88710006258450f816f048205a2030c09910e2240c00189610002266c0408249065e05ac04c88711206000c4b08a1f0002266c066804b02de0904201806105822adc56f806b05f21fd2030c403019a197c3438eb10c860edc1ce857d01ae2a4413380a104c60b4436d405b813221c4481800113360c040018961143e033432f8059009607047258047003e06540b5816f04820b045ca84030d0e190c1db839d0afa105424086a9096a1b4202cc04b013221c4105805b125a01b448180010006266c4b0865f00c6033450f81930602392c135888f051e264c10e80470586048c457805900c2028c4c285930a760204124816303222e541ba8387068e27ac28040a38abe05bc594406d80b624b4025809900da028c0c28a9c814717ac36c406d80da266c32f823104422762036c6d905e208cc110820b10e201b41348185015a261470480a312dd02b64cc899313620692051c2f104da18e4330809f88622582036c09f0db1016e02d86d905e2026443880a309cd016e04c887112060004001899b12c2197c0318e4b00b625344c94063830a28ba02dc9030002266c32f820b1c9608745d589030002266c04c88710382000c4b080cd143e0b04457865f04d60b0c137804b0a7e0a3c4c285931a261204036874880970264438818101c2012c2f8805b12060004001899b12c2033405684f7143e392c18081c105860a3c031820b043a22bc160868709e226142c981ff125a1504689854d090217bc35285bf076637220ffc4231652090403684fd11ea1052031c9030002266c27b83030302018c49684231801018e43889030006258450f8001133606040e080cd00c619fc160406390e2240c0018961143e0a3c27b82c30002266c2f88a8517ce1a1c45784f1130a164c2a08d130a9a12042f7812703fd016e031805b125907fe070818103fe15d42bb84ec83ff16f447a85bf07663724137406381c20604211826b05e20bbc36c8c0080b707fc51780e1030209ac0b18377083226140ff804b0a82016c457859300c623a4070818105860bcc4cd8681143e027415b8b95133231e43608211103a138c5118c1109d907fe04c876710e1027614c82970139016e0c080e113a629f2025c99303fe264c0c080ad00ca2e5402d89030002266c025819306e1016e4b7818108b20384725894d032e05bc4c284f7058613cc45784a305de0bcc02b805b00a6091c14782b7065a266431182870b860ed41ca45958aca165204ec09d1331026604a8903000202644cd43458b6e0d122cac0210b2901e638880790a091b9e06380c50b711b2e76b86ca8dcb27440c48a048dc301f40b446cb8132025447c800112e51b2600088f88d8f10b444246bf82960302155c12b05551af601080be8d57257c4ad888312c6163c23386a28d4f112425a46a5874e15d40e584ec8293052409c804687d705241f5805e89c30fac27046958426083428c43e587d213821cac39507ca137408a84b88cef0a9453741fb8cee0a940fd467799c2234a288c38f0a21196e15782b711a5180e27b8cbb1c010ee629b865a876308cc1d8855306690ec62a9860280c706041d8403580c6188c1dc80348063152c0184665869e175a330c55f1565196e30185f88c9319941778c15138918b60c08b9480a718b443a864912ca266c2868b8900a624c421b89728cab1674351464d858a08ec4ea46498c5a21d4001843b13361434557866c8be70f342f98d648c5b18b44cd46338aca0fa41c6463182fe2ba2279c1811c9613ca251c4590302128a316c62d140e398c49889651e2a10bc4b9462d940e021c201899b0c4b143407845f78a1a289a2f7c4810d59143e24c83cd09ad0eae28783ab0c3101360268a5b12c117ae178809f04d117a650388648a4f12a4293404d809a25822f2c13b095a017a2d0c299136d0e96024814286f3136c1d6805e85b71214356404d8bd2179447b82db12c60adc026862511b901361d285e511ee0b6c2d08963056e25844af895b06f201321d2c5e511ee25846d18964809b09dc250853b15f217dc45185930d6e01341058335067a0b0c08483a502a2095c61183d70bd631c21d2c04d04160cd416185f71146085c57c8883094214ec2c98843121a294c3018957118208ec1d287df0a022bec490834d0fae00143c687f0874b21943bb89d717821f5c128892084af2c845198c5c809b1a0425085cd0bee228c57c8883052e14ec2c98843121a01342ff88011016200c51187730fc2073c0e98257034e0684015862c809b12842e6853b0bee228c2c9804d101617f2026c681094217342fb88a315f2220c14b8593108624343b981cf03a6069c0d083a5009a17bc511862d8c5a314c63e462d8942191c421890d14a617e44ab82c3184a1b0a2f7c5cd0a76) (ReplayFast.packedGroup 6 0x9220dcc00100a505c60b888f681f306e407c41578372055a0eec1b904c5018e0ee8062806300c403145639076018a0edc1db00c508a60dc82288983130403145098a12018a033c1b900cd06c60dc81b0829f06e40a745499d5a018a281c50300c514ce53e80628a6306e4705421f843e018a290ca8b00c514760dc85c08a3716ac03145178372170a287c1b90b7d089e1138062847306e411c41b3837206ca0dac1b903690b060dc82c0857716cc031422b8456018a0b5c16b00c50ace15d806284e70acc03142378cba15fa0eac2731325060e1528183046e0752278c3f300bd10064d680628507081c200427384e624041d8800b10de194c5c4828312be19bc2ae86e0850709cc1d88901001621bc78a828304e60ec42a1842d12d90a0e1398d99076109ce13984f10a960a0a278c27309e221bc20584e90a1e306c7318375028d143e1398439125513c613980a709e20a0e5298afb0a9225b2139c28304e60e6c4744273850607b44b682731196196404a8b8910de10dc4954273861e09cc2868dd50cd909ce11d828303da25b416c851d04e6143c28d8bc104a210d42a585170cd9146e16c81ed12da1dec4188e8b0a9619b457d85178c761482287ca6d13290eb626d83ad07e513c6278899289e733e403144f190de000c480843b0a9513b63f68e0086fb06540cb802106f907660ec806289d719f43d9427d8c0209f2273c2c5161112f60a5822f845e018a1b5c7771446205c35d817306d512362468870894708ec184449b8002216a133c21704cd1236246885b00022af443a448d8a8a0adc2998545090221945298867085e2bec42f444782de374a1d5c5af0755110e0408be900c5110633f80628833198c03144139ad613ea15ec2bd00c50ff600085f6862f0fa418b43d98892017a1e9c1fb048d0ee616c86c28763265c00081f8872b26241c3c00111f90a1e16c8299050d0d761f4856c86b31a24738410f8c8212340878d1086a711d42428d6c8697000c435433f90ce000c4ab42b18cae1b2428641478ace2f54010835d07160fd40a387c9056101f62b38bd500420d6c1c583f500fa0ac2199c43910be306c6eb432f8156216a196c3e90aaa135a18bc14900bd0c2e11d82d916710c0e230869a85f319d4411880510621a6c2fd86b908ae143a178c467025228ea16fc70f05bd05e60b4817885df222444782ef11220bc42a58afb14a621fc44282f9085e220a17ccafb10fe12843368a1f0a1a0a3c5bb42f185de2244444888f05e2287c65682f90603368c44942f98cf6287c1478af5103a288c4eb82f905860b6443c86590c050be60518e8b088a29a444242f1910610e42168f1c85df223c18786f5191e287c02689b910a61bd457d843d10fd0b9e272834b069e173a170c68d055e15ca0f9c49b19d107be0f981ee85a713a44cc42d1842e2cea155c5cd06da1eac3d382ab164217f402883d30ac20b842dd42ab8b12166467b8ce90a3509be21f887084d300d4466426787b21812131c63d074e1abc74185be8443052c013419382fe2ff20c8c4bd0bf5062615281d482fb025c05d41698ec6146207cc5730d6a18fc3448efb082503de0458ad8815b0f0c35840a18aa60cdc050833480bb017419a40a182760892036c55306cd018e031806d115e10fc21a889d1836229204fc3c3056e3bc454e409d88ea2d2204cc54b0cd901b6457806d0a9619c404c856711390266457806d0a96018c3368657086e2292036c06300da2262031c855115e026403185390ac6159c2ae88ad113a22a404e88b31b32150c70e843911462bfc04384391146163c272873107fe10cc452409d813222bc031855d115213942b3889d0ac622b446c85390002173444c809d0296152c77488a31dde027c458858f0cea2ebc076820b1769027e04a88950c8e13941858a53112e229411d868107f218d204ec8ad0b9a191c44e83d71db2195c29888b10b1e10e433a88a31aee337a031c8af00c62bac45980f90ce1018e4578063013222c404e809f1132025444a864f1b4622cc33a867114d21f5437f88a51db222b424e80210b1e173429d8cdf079a0e2a04fc8af00020cfa04eca071151026627488ae80c722bc33885430a96018a036c8af0002002c45940639166000444c4061811e0ff202dc02d005608ec155405985860b6428b83328097012c13d8443088e03da025c78b0f0e1d7440e84410d4100d6025805900b601840be8169133602842ed809902c605ac0c3818902de2614036803500c501b604c816b115e016c030817d0142176c02c828f013a02b201ac06d1aea0cec1ac899305de0ad41f780348133016c030817d014205a44cd8173009602644388a9d1332027c4b7819311d206441108a6f07622614066899284432a744cc8191013e25bc324803b133628bc4b082b3056a22bc4478cbf10461f8c11089851c120f22110c0cd0b3a264c5c583171259027e517809e81430264050804310e10876217892c8143016c04c80a113320adc108ca1f03ff21c40e0c43b12c102860b4899b032623a4340805b0c920124025856900c205cc42789190142058c0b5816f115e26146fa809d159613942ce82c3103a208c51184eb0fc631ec5ff86bb09fe126c2ea85d30a3216e41a987108143192401d8a2f032225842308c21103a288c6fa82c301422ffc4c98499062e)) (q (ReplayFast.packedGroup 6 0x120ecc273044e07621dfc5a104c5005e00b896e8593154c16441cb894e017a087c10f03950e661528c2686d70a64474435d88fa00c200dc2a5003506de2908227036e076219fc63b0c821a041b5433388e611fc1cf433189ae0f841cf432d86662412193c2a5066d041e0dc80a18be2154c1698e78813b0c9c050868b0a9e0272068c10700ca2c1c05240a18372034405082d300a50c9e0508053050306e416940d18a9e03442d28689137908de0a5833c81e709e46b081a10dcd034629782b701a20e7a050c0f30142121419340a1846e02841cf423781e611d419340f38d0e153c0dc8b45095211d42cd832d09ae2584496860b085e08da050c5dd0a9e03cc36b828101422502140c6870a9e03cc2ee85a506ba1b5c35786d10c72160c140804d046e34ac32f831d00be0fa421789f48627000c48140f38b4a177407942378a9e1a1c11b81b912dd0b9e19f88f881e70c9c2d2854f095e131c07942d38002240a044c08900610aae2cb8b7d05b21274051854b094107261ff8ae0828f2bdc1c1413f8cf61e2c411827904f61a840d080c7018a0722080cda3008903f623086a280fb149c02940458372075402980450002029c4dc832e808b051c03e804500a5026609f8030808b00040538051065e164c07e814b0a96026420c845b1d5600c4080897115f6011449741018b9a152c338853900a2040415182a51c8623a41058bb5014503f627a840b1cc603f212cc1bb093e0c4a07ec0510b26096433a8303104a1ee440e842d0872248c32b866f0a72111441f89091446275c32384e501fa2edc62c81ef055622ea12cc0510b26102c173892f07ae0b4c12bc5cd0851051e12b8259028e0b5e2a58afa828f01f412c81b905ae2a243c8814685af102c731425980a6096403e800105ae23f42a58a530c51007600e8d5485af014c000834d01550966274837300fa35cc32b82d684af014c00080aa818324bc219897080fb01f402980010182386c02640c180fa014c0dc81d50002029c028832f133e021c1cc8259056e23a41698095080627944678987037e0b642c9853b0182095c19883d715f624ba1b1ceab006101f60298001015601f412cc54b0ce2013433680870c761afc12483631b5d057e0dc81d480fb06e40af825900fa07520c8c00111e210cc158407d80a60004274807d0ce206442ae88fc84b301340afc699037212ec0af839911d1057e029800102be37ec34c81b9097601444cf809509d20ad446085cd006208642338aef03cd057e34c81b9097601f60dc805303aa13a40c8825900fa165c028407d80fa2bfc351407d89d206e40ea881d104a288c3dc83bf1b1a01f40af84bf9836249a03ec4e903720dd403e892284b3115c50541918b9a191c33a858f09ca14ec12c84f90fbe1f8c5118823100a1ae40c8869a84b3163c33a834704b212fc34d425988ae119c20d8085810a00c208dc7971046371c75d8259059a046a241c483006105160a2803080c7158c03144198a96294a050c14d0ae1006e2a9801b01410efe33a83be87fb0a7c32a43b189f613e40b381650e150d762a685ee806300c44474301829605f603d817c85df1a0c3f742eb8aa60d7215dc2031d3507c61038148806300c443e80011126002c429850d03e22e2477441f183e200c443e82bb0002224c0058853110610e4731887e857700c443e8001112614342a1866c80630aec2a584a103e222240dc888d05de21ec15d80310b260c042a58afb10fe0c3c04c8657110a1f5c3f587e117160baa018c22700610e562a5852c85770c3c0f881b9111a0bbc15d887f08720bae44181fb83f6287a15dc4c3037222340f8888905d6163c2b383771e3a27c444986750b9a0aec66b820b105e20cc3f087b51c1a277c70042eb8ace0e520f8c2eb03e20d321caca7911210d362a58a5a83e307c41a6888283e315740b78a6903e2299a1a6c15f0d8d0bae1fe887c857719d42c78ab880c70aec15e86af0d121a2c20c839f0456018a0e4c5610391006e175814d003506e66d88d430be206e40fc40b9854a02e2199c8730006258a18cc85f000624820f2c71105a9077e74d819a837b06f47118318835315640f241718822356a028c40102e206a4028832f088210ec02641a983be05c6220805104c606a41998401087605c2199c26308820ccc02841a984c61ba422080510666002c0d44333866621921a5c8b71182000c42b430791e21bd449742f983f21bfc0ea41438286256a173c4f51cc50b961aa82e684c705ac502424598c223a2028c051032b150c6cc4143869623f2028c40100a104062c786710cda14e4322845b048a17340b182f90fc6383a028c26303be014452e88b680a3098c0ef81f9032a241c08089050b1e19d4477832f049a07f457d88f105ca128427985cd11d20864273823b106a29ac07682570efe01441a68142832b098c0ca8a5b07290656139824704c62bec131827302d617e4113833d0bb602dc101819482030af462785870d12146c080426384c613cc47442638372098c03885510a960ec42a28907015624142b488b70cb2342c43e856d197e11b440e88230f8e1f8c1838a2707290c1e32c8675060e03f426188f08adb152c2be45698a8a152c48280ab04c615a42b6857d810205c22b6ccbf1c0d15a62a584e7120e15441d8881d14463174274426382d6) (q (ReplayFast.packedGroup 6 0x2fc310894d00be044c006410d837215940c8818b021a05c20c8c56507d2154c5304171804230ac0b886328317149c43840bf827202fa086c13909a602fe26882a6812f086422c810d017e154c21484d30a4e126c04b8021185605c40c840978a4e126c00e8096817f06742bc839d08b208641da809d041202fc30b84d107de0fa404b833d056a0d8424b40978a4e126c03d80bb0126025c023837102fe0f6a05fc4590c4208cc111894d0a4e126c0a4805f022612b435e80bf06e2062a104c45908c616ac2d384c7022a0a9a0cec3b500fa043404e83b50a2e08ac22c81b902d6065c0bf82d30bb608ba086c16f076a168c03e8219033a04342a985270002281442d410d88b2065c0bf838f00fa188414084d107de0fa419d8047022204340118a75103501f621480eb00fa0e7a0cec3b50466253430a8281095e118c10440238c4206741f7802285d3154c02f42b18b36169210cc1b90069082607585aa83230fa4203838c816f15945f185170a6602dc29040f992de10c425540eb8ad2158c1cf406386d6266201cc6f90072118c5dd83cb0b4e16ac17b82f5044a011c0318b49137a11246fc40638b620f9c30f4039856e03ac34586f9137a00e403186f904660cf419a8109080e051c310837f0aba03e20a3c47b090e34ca07cc3ed0c2e2ad40234039828e1be401c8063041205fc0c880f9008d064611986f9032204244dd419184661be419a414781d61be434586af0072018c104840707b6182c0a340eb80c61be41ac839f07c616c40c840398df2350410c848b01d61be410c848b1a8200e210ccd4105d214bc35a41fd8b3e11940178349075104d637c82b7026907ee16c878714460564185812b0432069c38787f683ef0adc4d1406383ee1a2c37c8233056e018c4de89bb14560cd405b810900ce0dec2ae830c83f304f419e41f78a4a0e7c37c82b70b622e840c8c459170103ee2598237142d039624c808b09a902160428483082903362398a9a803f0e241c1801f07e901a62d9854d00d22e241b040698b6615340f688f9065e01a447e80c9086e23c2034c5b30a9a287c147850d09d201a448281f916ee06940668d7511e2082c0b981630ace065a055c0fb059e07ea034c5b30a9a03942d9854d03fa1514034837709d20dcc21981911cda23e2034c8f10b6615340fe8545065e02ac0fb82b100d209441a888b683fb07f457d88f086a3318425b41fd91fa0cbc0fb85b30a9a07e41bb84a106e60d4447c84330fae0b843f88a5d11a61dfc45b81fd0a4512de32d8a1e83ef314429640698b6615346bd88f1086623e403481f70226354c25b4427884e044c25b43df874e11dc2d583df046e0dc225dc04503722e2457d84bb0a190ac61588b888b6716cc1978b8908620ac21e9c07f07a5028e16c80a2850716ac14185a88b670cbc21e88f08993253426445af8b36169a24ac5990c3d0b061f483e50aca135c08584a9129a2fac23540d981b20b020a8c0d902a1054e06c81528927036424942b381b2125206bc0d901ad00c61598030891312240184133826600c2074c0e9006105060a08030827b04f401842bf857e00c215cc2b900610ad615a803080ff01fc0184083810600c2067c0cf006112ee35b84ba861b1adc18644b78d6e12da1c0c6b7070116b635b85ec89731adc25c40538db6014a2d5c6d100a516a636a80528b4f1b4c02945a58dae014a257c4af00a5151e2a380528a87150c029447788ee014a2d0c5e700a50bf617e805285ff0bfc02942f785ee014a17ac2f500a512c6258805288f311e402942ed85da014a179c2f300a5166e2f180528b33177402943cb8796014a2c7c6cd00a5162636780528b0f1bb402945838dbe014a2bfc6e300a515f636e80528adb1ba4029446388c6014a2b4c69100a5158e34780528967197402942ab8cbe014a154c69300a503ce14b80f2846b0a64155413f853204fa0dec5f50be503e611a81bc809719e4025405b852e016a033c2a900cd02b605680f885e30a8417840338d1a00ca163c2710c99062e22c818a85270a4c1634229847608a2164c4b3059106460c8850c847f000411f44538372114a191c69713c107660b581d880db08cc036432186460c822b0c5590b59157622c863083b725240ed4135837204d227dc68909f50ab623a82ac832b06e42d34045832a01122aac1b91c9d154655e804483d707ac3b8454f8016386a293c1610a4d153600588f6888f157c223452798be240a28dc1b9043913ee2d48ede89e7108c5fe44e7813a07520e7c09d1326164c3228903042a2694588828f055e00c4474823b058a28140b1859112c20fe470687df0fce1e1c1778773109e24640b181d3039e00ac017802d034603cc34285d6863724b40dc892a858f0b1c18d44c3909e06e442644a98952014a255c871037221ba24ec9190372245a135c54d00a50176135805d04d9034e2728e2509f613fc4968539068e034a156c5370d162d22114c2c504b9002e005896080530ab4018400b80520004029800b0bd100a60008053061e256c24e89610372257c114804d15521b742a1829f0956248455883d71006360440f867b00521aaa255c961000207a2253cb150061127624e826310c91276000862b00a511f657c80308853155402943e19a2a1a7211bc4ab00a504861198553046d001611d805b0242) (ReplayFast.packedGroup 6 0x25a452e850d046a231a13fc43f124e306c723422f801623f44cf886b143e256c21d8419086225a2056c00b11fa0adc50f800b11fa1bd413f886b045e02b402682bb0c6e352421e892685771bd415b805103722d243578e8302af055c249427f801626e447e422f801623f4115c07f145502b600588fd083225a437a8051056e02b40268045086221aa0a1c5ab0b4e0bdc72c86a6815b06e424080ac801708bc4c281b913060854000800b053a08ac15d886b024605841948795103e09fc0a1823e84ff06e44c1857d0a860b3c4c341438002002c11789850372260c10a82bb10d608ac4638b5311d20aa420e8161061e050c28682e9055e0b8422781551a820bfc353827f0b550ba6047829d024606e44c1821506521e643dc850d130e303c334853902ba171c2d382c300490aee1178985000214340058045057625a4158830f086612ec49342bb808a06e44c182150a1a294c337857d0a72261c60782cf104a1ee460684be845708ac4b486cb130a00044358a530a8610fc25f422b930a0004286822b10d610d42a1866c845726140dc898300021434005822f008a08ac3ca881f059e261c158c57d0cd90a9e20180810d8908ae4c2822f0372260c10a800b053a01140948ad1064902ee2598237168d002e187800b028608ac05d8001130a0aac078cb891dcd02ee005886b02c2231c1878143045608bc05d8247199600a4471823b058a26140f6815f12d208545b78bc080170c3c11582a70016100c078898480170c3c11580bb0d32002c4c28045097610e449340bb8176261a153c30f070e14344c2422f80a22612115c0830112050a114c46300a508660a582e88243118c0b880eb024107f61e781fc8407175c30086851ac1078611b85a88397075411f821516a5065e0ea89850a8224b20cac3cb0b4d064e1c784630a22147423b856302ef0f44025837082430f2c2c385a6820f0bcc2a3833a817f064c73540bb857e091a05bc0890906282204bc2d901e50186001800a809708dc25985aa801b08dc2598a0e80130ed404e81b90be2041c04b8d6d0af215d42bd80b700120034025892d017e16ac265823712de01840dc8961092e028401480831e5202ea05fc1b9009624b405b85f1096625bc030842f12c1018677484370955012e0dc8107076a025c6b68575016e00341f4806100961692030c2ff0991012e25784c8801b23a405f83e90b0a115c04e81b91332025c2aa8985032a0024481829f0cf61a84414879d103a1ddc05b83b51ada15d42bc8107109e00342f880350aca082426488cd0c42139402084af0c9e08ec1628229041608f418b804b04be05dc18f84ab014201842e840bf8b0a115c04e81b91332025c2aa8985032a0024481829f0cf61a8441187e3016e0ed46b685750af215ac083884f123224b401a8209119a14f42728e250c9e08ec16284f902ca059c02583490bad002605b81b9012e0ed46b68195013a02fc0318008817f0bb41cc4009833a02dc0dc80970aaa26140ca8107076a0274119801b021a23a424b8009143e0cac0e540b7837202da04bc1b9012e02de169819d0241025e2268449020e025c2d285ab037211cc4b084490b1e02dc05f8263014102de226810703720e7404e83b50a2e02dc169847312c2028422480970b4a16ac31c8ee307d20c5c2ab81e0816f06742aa8449012e048405f4009813a06e44cc867b032e24b448c8553001a161422b85f109ca14f43508035103a08cc05b88cd0eee0cec255823b058605c400483a48397154c26582b10bb504860e580b78aa60ed404e8233021a02dc24b81210b46103205bc09d073a02da0e5c1970c8e154c1da858508ae06e40e5804d08e6120c1018675109e15544c2892d1ada00d40ca8a1f09ca14f42b588cd05460a9435088e9103a208c16c823b0f0e1f8c095804b0b9613e2101c09d037226620cbc459032d072e0dc85f1079212aa0cec0970321065e0cb8553012e0ed404e82330322043424b839d040628140114197812e02040c88ee6812f15d41da8609037235b4239804d012e02842ba809d016d025e0dc8609076a15d46b68473009a113404e809710e202de1018a04812f06e42ba8d6d0c161824218896f012e166c2ed81ca814306e42f883130955003600686070c1a02741da85750406065c10282190c12182c04e81b9140a062c20685db021a0f6424b4097837215d46b686070c1a02741018197040a0e041e383bb13c100360dc80a1013a0ed400680b7012e067425e4097876a00340dc809705a61d7c2d24097813a0ed400680b7012e08ac0ceca070a2d025e0ce8097013a0ed4006820304320aec0cb420382de145c0b5419d816e00341da809d0ab2145c13140b7801a08641da809d0372062c2a98233033a176c26886210ab202dc28b82030a1106760c882330aa6027411785170ab205bc01140bf8aa6169417a81710bb615c2006c219076a02740dc839d001a062c2a98233021a02fc24b410d828a0ad419e40bf8432168c0868360801b168c1da8219021a0e7404e800d017e0262006c3b5073a168c10c810d001a183c30881210372017c169892d046e3ba44b7842f0a99048604e812082e30bdc17a8046801b08642d1810d073a0ed404e800d02430484089c2b5017f1b8424b400d820e08642d1810d0372003426383610ff6153428d896e801b))))) (q (q (q (ReplayFast.packedGroup 6 0x8bc147810d04e616742188961009609940b9807708ae11fc09f86a1081a1f8c40e856b0f0e03cc1de892d0436139429e8666810b09e413d81a103d603140b4404b8cf61de43bd8789027e09e42378084801b029c02488e9072a00d4134884f1232151c117828f016a09cc0588961001a0ef41b9804a8163167411d867b00ea11b4350881d1052209c3c3875704f209ec08c81a3034e068428280f30a52036c1a7870f02ce02c438c40b58a8e043204cc013095e1b6404c8359020d02660098099016a0e5411b84af016e25bc05e843112c212a413b80d7014e029454840bd802612bc36c8547028a0ad419c40b78a8e062447440b58132029c2578237014a004c36c84a90a8e0bb405a8395021a035c2188a9112c102d61ca896e813312bc0098547003a184c0a5852d10e100760098171029a00741ca8870811711fc1984085834e03ca038c4630ac611dc2d3405384e6151c0a5821e809700fc23f84731ada158c23b804a807f08dc07d80d109b500c617683268057158c6b640278862032a012c05104c621c2009c02500d2009c00982bd013a09ac015848d057e09c40e582e111d100ae01385910027004c012c0bb04d1004e0188085004e01a4005824d017621c44cc818b0b3a0a7c009841d096608dc07d823f011601ac2148e7915ce085447482a9016e048c0128a3b0586115c029828d0402049a009c24d010a009c03480310176062c4cc887112de00ac1c48069004e00c40058085017621c44cc824d031625bc01581d5007e02642b283e900e20dd40098383058a23a405a861906ce16644a6838d08d612bc207841101aa201a038c3e902ba02f41058b5311d1004e1f4856510e2048c4b7808f053e1674427891906ea0e0c1c5801302221f9c41480d302ca059c038831f04160d9c05ac009058101c6091808f0f261e5c3bb8747178202d431780710d421c6c1c6846f08be15ac2da411187d215943ce8727063e02d4105807106ce18842ba838c817b0aa41f48463079605741b582090b562d841f24099817625bc3868870807f02dc013402b811e194414f800b0b3a213c48c8ae7042a02dc08d81230ef6009451d832905960b34237845f0f2a1dbc40f858b0d3a16e41c8862f00561dac130815b03a100c6018805104d100c6042802700d2093404c841d01f6022c01f88711332062c11f803108520a840918e8f004a110c6fb403f8a8600fa04cc085004e01a4028839910e225bc01882a102460b1c22188e8806300c40448548810b009c1318087133e100c20a8417010a06fc199822d01b205242698316804f0264034854d00061234022826b177600d401389a3055e06f2013c09900d21534001848d008a00d4466831d013a07541358bbb001625bc32889a3055e23a411d82c5043a2bdc0138139022214ec0e780bc822301a42a680030132123413583eb063a011404e81d500160524023823918561af4120808b02220df42d281730b8e09946768de4839f23341358bbb039e16ac10385a8804f008401384cd070e05240108045084607c40bf8949033502f610e809900d21534001848d008a00d4466809d03aa0c744b789a3055e23a4162869906f60a744278919042a002c05e813904520c7c08b80268453139411d865107f2164c3c987950eee0bbc18487e104ba1a1470684f902ea059c3324139808a09ac5dd846303e216ac1a98139074902f6034854d00060264246821d0042011401a88cd013a075418e896f13460abc47482c504761a641bd829d0ca208541358bbb004e045c26584cd063e1ab43c9877704ba097c0b9808b017a0904711838705f5087604c80690a9a000c2468045043a25ba0f8c46304d62eec2d485a7095e0d4a0dec30503e10266034854d0132000c0a3c8710177150c2964099863a153405d8099008a00d204cc099008a266204cc09903aa057c1c48ae3028e0c6a0aec3cb08b2188204cc069053e002c2ce8215008a25bc46683f9013211b41fe842f103a20a4411892d0f961e743f1802104a6009c08b814916620c9447482c30552057429c853b166608a20aec00b07fa20943dc88230fc6085414f859d178605742e3805308c613941ba81bc84a700843288499004e045c2668a3b064a094c20f836907160e1429c86b3084502660228099010630ac10e431d863a01a21a8c3e906a20d9a18ec2630a9a000c0288870862f132c17e85a10b4907c604e826b177612cc11b81f1009616a42428207063a270c278414787d216541ba8317028e1322182c4b3046e012c2d48207063a0c141d2c1110d790e660288999057b2eec13582bd0ae50e36066839f08d611fc20d43898a8639e21a9c47908ee0524023835309c10e1e1ba8384862f010418b41f184d62eec11b804b09b607c42d4437f891a21ca1bdc04513320afe5dd826b09120afc358421b88c6158c1ef406980d2240a0d5c797104606ac63a821304350dae15482fd0b5d0d6617982ab182a176a1a8c00909ad0d2623c8148862f12bc18b421f867a0cdc17b821e865f15dc2ba84c4862705c42d441ad8d163942033c68d00ce06b214ac22505290ba6119810c84ff161c15a813d066e0cf417b8224846b162426e400b8016261202ec2f305560172117c14d1a6902b61188170801706e402880ad130e260c00588fd045e0a94471810110d609fc20c854b0cda) (ReplayFast.packedGroup 6 0xb60af831b04de0c6c21c80199dd21532009c03300520034012800b002600642c9821503d209a4438899904e20bc200cc377053a04a40ea815f093a130c25580a104d200d44cc85270a9a1674045846705e202bc0d58829104a083410988e90fc61e743ab82a90bbe006416185190a52010c3d184e5005a037c07180c300e60a346738711033e05940ba8736805b00b401781c706ae13fa009c03300520094006800b0082164c024854d010e267c20180d90976105c1548999068e0924009808b02c638ba024c02500820854006800b0b2600cc014829d0252102c73182691232213c4cc808b05e220744148823104a275c3ce87e30f720c941278255059a011c2168016808f164c272853b1c1e13e43ee816505ca19e41f04041804200cc0148025001a07542b280470a9a021c4cf80ef141634ec06c8153025e25341548c03163a0acc02083c508d20c8a023c00d00160094019815f13321674014808b10521d5c40e878708ce09a4261849d0252102c03d804711d20aa403f81d50042010469d894c8083057c01a81d50aca00840cd81df0096101401e8041051a054c0734047853a19ec598823b058a09e4149820d0426068c03c8694806700a4012829d001a002c01980470092020c28682b0810709a4438892d04e20242037c40b08720c62024c025001a00a401980470016012443880030a9a01bc4748eb100660124438800301021532037c87104d209c414e88d50f2a1f8400182150b2617c409481cb17a239144b784b301022c1c20b86a911ea0d1c12584fd02c614ec28040498a1a15f46a4404782be0124255826904e2032a019c029004a0a7400681290016011c10a80830066153404385511d6209a449688e9058a189a019c083004a011c0058029001a0224286857d094219ac01988e9087220fc484806f0dca22ea044c4391259020e0128047042a0034005859300520a74094802101061534043899f0aa2100c0778eed141634ec7588269082e1aa447a815311d20d1c12489c3058a058c03883250a762b1a041c00b0816398c1348919109e267c15788e900de01fe772801680df0854094829d058a0c943cc87b90f2a1f843c987870476164c2728e0d0a7613e40b28167199e0d3c2e48202808f0754023807f0a9a021c2018083129a063c08f8093020a01ba03fc047063610e4006404783aa00345dd804902be00d44cf82af008e00a40448223129a3a6c049807e81131594010803503be00f402081531aa9020e043800d03aa01240af8035133e0abc04185b10a6a0d945ae408397761ab40d6808311ea00ec4e185990131020e5dd86ad091623d41f8849480972c9c0ef404788c611641e5804b0b56270c08a894d008e05741d7817f09e60fc203fc0210aca066c0cc894d0482047c082810b021201bc31d85a88053129c012800d001601a403f81d502be266413480350b3a0a7c04180a10956062c2a6812d011202bc47482a90052100c0678a7301360a2425982ff014902be162867b0385026e15480cf0c860a2414582fd0b0206ca041c00d00fe020c04d899f08063ba407780e90829026e0af80830a9a10e418d80211dca389c4b7407f80d20094006800b013609a428680af00fe0224078407f842a164c2a6834b065a0a7c07e84391052208c18c879d0fc609446af82c300fe13dc7338248815f026c1348069001a00940058083097602d4753854d133e00a447480b7125e02bc12440b7887219ec45d8249147a142a04dc069004a002c00685f1049a026c05b80bd09be21c40c580cb886a08fa05ec0890a1a07b45c48a21048e00a447480bd10e625c409682c6817b09342c98bdb15ce20940b087b91562217a05bc09b01120094005859300d200344cf802911d20b1405a8999077e19ec4128d0d0f72045c5588c2b125902d604484030c49026e034800d0a9a000c04d8871087214345c48318813715340348025042a0034041899f005223a404d899908c210e4598892d022e30aa04dcea70016398c5c9871f125e19ec6f084e88133169c2d284b3096900960348025000611042a6408b88ce2a5a02fce830d5e055c358404b88c60652024c57d0b06264a021c10f0085004e27184e508c6190a006c013001a0adc2a3822f02e22eec2a383370136169426586b0803b1abc74185750a1d0036009800d003900fe25981e0803b0e544cc400d8026151c0058099072a00342d2801d013600fc4b78509054a1674474867b086225842b7804903aa012c2ed85a100be022c6b6405f8ad211cc20480cc8097151c2d2809b051e171c19d837909b6017c105845708e60f343508d6d104a01c43dc853b0bfd00fe025801d014e0034005801301320e5401a8547096616a431f8673055215a42b188e91ada0a6c284859d007e2584236843d0d4224b441187e3084a1084024806506de075477f8248807f11fc01f409b866e0cd409d8b42809700340098547028a0ad419b404984660d4200ec00d0016004c04c839504d2151c438814b066e0cec309828f044e167400e896f056a00c4474804912c2021c077837909b6033408940498cf619441fc846d0d42207411e84e508c601c42d4856906f235b200ec14b067608cc5b485e501360eb2006c00b002602641ca8269109e24642a382c305da0bdc0b888e90db2012433d823b003a00344b7808f0ca2)) (q (ReplayFast.packedGroup 6 0x3433a800b0b26173429d843b12ae335c41788330fc2207c3dc80439c1e07143604041801a000401c8068807b003432588250f72208c3f1881d1446275c00c86750016164c2e684e50a76383c63e89a90bfa17ec0f982588077131419783d5040a16b2019c54f009900b6006800100d20ad4641800d000208ac034401b83ee266200cc1d5003206e400d82a712c1008615a8a1e8037006418d843d0075006601981b9003200b44b0401980420fa401985530076029c0dc800d003219d4005859d007a0a8c23680f90d420b242f2881d0c8e0894511826906a2064424c801b0b8e0ee4474403d804200cc2a982e8807700cc0dc88710042052c0dc803b02da258201dc02100760c6c0dc814b02fa2b8a01dc2eb033a01b2019c281001900b60108553013a00341f4819100da06740a7857507ca135c235813b1a7a12e200cc02109ce0062015c681094500961b78a230eee0b640fa8b2d067e0392010c1d500160034012802b05462b2c4148757103a288c3c38021095610d423381250d3206e4261849d00020b74134864b0066258450f82a511d20b64378805b0256038c039802d0e2a139439f823c8067008421d84aa805b192c261849d11d2018c11d81fa8057003400082dd056a06e408e4029856a11f2012c021001a006400082dd056e1be401281b9006a08cc4dd833500ce0424186803d02a1009622981b9004a1a24248402183aa06e4134802100520064151800d08ce19d434f881d144606e400082dd005601ec016804112c100b60dc800d00020b74014801900420a8c23386750d3e2074511802b085a005c21c831a80570034005859d037200ac4b08a1f054a23a414381f51e2625ba015c1b9001610b45f8896f0c3a24b2014c1b9014e003400081f705b90086006800106c60b7200ec5690055004e0b5822704e6142419e82ed02e2076c02a805703b215ec0db400d801a10040094019933206e44ca400d803a0064009800d005a0084019856d005100ce250802990e210fc496843b005100be11d808504c900a64b08871086a25bc72281cd09620f7420b874906b60aca010c0190026010c0538013061e003400c801d0066075401d82750f0a1eec3c1802d0016164c2508183109e09a44cc8a9f11d20b3c014867b0476207441289610f0e1ee40438021125a065c01783d705a2335410782d515da176201dc013003200ec021c56d005225840438041880600841e0403b805a002c01981d50b26004c00e8019001a12840c1884f04d2266454f88e9059e19ec40e88250eee1e1c3dc802912c2021c010892d032e00bc1eb8cd505a2082c2e3803b00e20cec0da848f1cd500ee11d82c302e2021407b825a8053003400c8439125a108c014402d802600b42b68039856a0472019c013003a0064231800d0b0e0f2c22c82330c360ebc0a780eb0a2e04842d583a70076396425a401d8032118c009800d0afe2eec5a482b70072077400e8142804300842118c2b1a761b6405f402980420034205842d12de0dbc54c401980520064009800d001600cc0ea8047008215b443889990546012447482a5008501060208047052e14b4024c53b0b26139448c884f133209a4167867b047620744128de113ae1ee40b2816713520b440f2870f062203142944047856a00b42b682108087287c0e0402d856a00b411886d902e204cc19b40338026161c019804191d20bb40c44033805206e44cc80130b0e08cc01682a3001a119c00c85f10956002c2ce867b0d421394134864f103a08f41fb88230fc6130c21d8961006615a42b18d6d074210fc1d8851f063614e45d440338372002c00685f1003212ac014899904d2004c2c38233005a139432782a308ce167433d86a1103a08f421d896107ee004c2c38233005a06e4006843512de12cc32183b7072e0e741598076805b0ad419a833d028205c2014cbbb00260adc2bf800d045600a4009857f056e017400681b9026a08cc026833502e20bd474d8c0301110096357845306ba14d200cc00b001a004c00c8025005a07540208033008e15b421c8961010e010a023c3d70c9e14ec2c984e5030623a411d8047153e012433d82cf08ce37845e28cd5101a2074412852d02ca059c0dd85c906861e1c0fe884f04f901260808998808f04f415a8337015a0cf2019c92d0ada14b2016c5f10372161c13f80b906362664151846711d2167433d86a110461f8c7128b8b02c6359c026402580260adc2bf8033005a0092019c033066a14ac19b404392c224b42198e450d890106080826880670bdc14a8170805b004c006857f17760adc014ca1f00bd0066005801903aa164c006801306c600a405381f713320b3c41187e3174e383200cc0130042025411985870aca006402581df026e166c30d85070026161c2cd85a5046615941d7861b066a003415b814f0a2e12d42b184b31cb100a62b68afa804b04f42bf82b9066e02b40fc40198466161c2b2804b0675004e0348029004a0a740068129001600cc009802d0b260854017801900de1534020808b08ce0bc441488250f3a1ee41928ab10586217c0b084f709ca14ec04640419cba21ca00cc01909d208542c9829d025210e4497883f1212022c178881d1052208c41289d70f3a1f8c3dc8325008222ec21686ca80830854327824f059a011a017c5f1032e24b44cc83d71b3d) (ReplayFast.packedGroup 6 0xfcc0a484dc807b0244002802504d6004c03b81f1007a01246b686af08ee023c0d88082800b0014481801101262582002c091004a0012020c5470ad212a41f58312804b02441698025007314dc03b82ad009226f2012c02d004a28144384025909e246446682d3010e23a416c806b00ce00b40208273007200444b0899908da0a6c33a80070b0a1a8440e878700b620a43ab864b00ea10c4071896f0166009402b403d84d6118c03b84750952136c1a485aa806f3ad40aa847500f5004e03b803705b50016003806b00ce00b401e83b300ba151c00980051be601c428e405d87961164214807307d20174037807c80e305c403840738132019c1e5842900e603aa04cc46300ce0f2c21481768127000c00a8870812300444b080151851001e0168006805f00bc0ea400583260012047c4fb0009023618a800481170d34002408983520012043c677000902160e48004801f003c67a40838a06001203fc447000901ee1a2800480f3027c002407787860012039c3ab000901be190800480db1584002406b88aa0012003c0070009019e1c7800480c72794002405f8152001202ec1e300090166064800480af206c0024055831a0012025cbe3000901265098004808f296c002404594e20012021c7f9000901065378004807b144c002403b8aae001201bc5b7000900ce2778004805f1564002402d82de0012015c35f0009009e2af80048033156c0024017958a001200aca07000900465188004801f13d40024001800201a2006c44b0017109c2104005801a00040348401002a003400080690032002c0078675000a152c25084e50a76191c01689d7144600447008c5918fa0b0c0f781030bf2062414788e91bc206940518165042e05e2002c00b001e006400680150002005c05588250f72208c3f180050b2607b41b880270a820f5c6c685fb08b611142e383d109c6104a013c00100d2040400dc5c510bd005e0078015001a000400c800b002e15041eb84391086006c460865909d2006400686750016164c2e68647005a2b7466a8cdf1446083c10b8299093e0b8c62c4021887e219200dc01509d2006400780170872210c486800d000200f405182cf07a5005e00c800d001e19d400a80050016164c4908303103a275c511801711761964301842d0586248c62c862c802f002c00c8593001a003c33a8303000a242441f8015007a13a2007c00506c20054007804506fe00cc21e8015001a0004034800f008a0dfc20c8005004e248a007c015001a0014007800100d207b453680c0801f003400a8001000a00cc00b8307001e297445d4017803200541eb84e9001600642c982570019003e00a800d000201a4002892f12120c1c49084a1001e019c47440158032003400b867500160054002892d0be2065c4278919000201a42c982690c96287c01c828f054a1b04474881d10460b6411d878714461f8c1888279025613ac07f8159018e00dc2e58d8103763a1200bc015133200340008a6d00d10056002892d12c2003421c800100d210f42178871060225ba002c005002e0014006800100d20b5c006800100d2005400281010ace094460d8a791af60e6c4b88873048a233a00ac005002a005e274800d0cea0064005802105462bd441287b910461f8c40e8a2313ae001400080690b261734272853b0c8e37840d28c7d002233541a08de709f2085c0dd83a30e82314c16b4015800a0034000806905ae00340028021000201a40808c1b0ace00544b18e0510e500565d182ba801f002c00c800d05b213b40078040800b0014205801b001a19d400c800b00420a8c57a88290ee6207451187870eee213c48c8377000201a42c982690c96005c0158423143e0884152887111d20b64644805b025600544b7808f005e37bc10b817b03a61d840b3870e8057003433a801900162bd441187e30b261734272853b1bc2069466a84f902ce085c0eb401784d2001400d800d0cea0064005802105462bd44278919000201a42c9803d143e0a944748b7d050e12640e6896e800b008400d896108da003433a801900160a8c57a88290eae2074511884f1232000403482690c96005c0158423044221c403a843112de0dbc00288e9054a0054161803b0db212b426c851500d60a44142403b800201a415282c30bf2117402c81170bb6133c06e81af0842030c31f8530802b19d45ff86bb0932171c28a400580ea11b400686750032002c1518af510521d5c40e878710460b6400280b100b6059c1aa80150e4100ae00686750032002c57a881d144637840d28c5902ca059c10b82de802f09a44b0801b001a19d400c800b00420a8c57a884f123210b401e843b002e21c200dc999001a00040348a6d001a26640008069003217c44b082b7003610ec29b85f90586019c474802b03ba20842118537056e003401d80430c7e26f2015c02104d2208400582970032164c1bb841d00561f7c5798e0c8057002c272800d0b9a08ec340864b0f0e275c511802b04f62edc36183fb018a0db423884a48083002c00c853b09ca08ec00686810c96164c62e84ed01da20bc41981750eb61ed41724021801a0004034802105ae0102021c42306de0f741ea8243030e2a62016c00b003214ec00685cd0b261f7c400881d00850086006800100d20084020800d005a000403482b50202306c58c84e90032))) (q (q (ReplayFast.packedGroup 4 0x25a00bc00d002607542a9802d005e0224025823300460064001400d802a000c006802908ce007420081e70b2e005a00ec00d02be09ba006c0131176004c18d80290026021c46b8007009e20ba005c6591a120ffc534800b001a114402a4017904a1ee46c640098466151c0b883ef011a188400482348027011400982d71332000c0098029003a052c00b801f00a6151c0188027054601341ba846d004207542cb88e912de19ec1fc86a110461f1c6158c170049009e0098547029600a411b84b309b60de40208496804b009c5e94021802600a417583e900762a8c10c8449092d00760098011003e151c02688711042007c0098547046e0ef40b8803f0c7a01fc00e401f803e10040018269010e028c474401f80260754001806d0096064400cc2050701004e0108101002621cc00c89630042306c7024019804200643ea801e8027000c0108019037200a40288c1b0faa004c00f867503aa1734167881d1446335c4ab843b10cd007e01580190372007c5c48aa317c1008600a8021002221c44108960804307fc0408084802714342b6866a800f385c001400580422482001c4e9000603840c089d300c5000e008809112c20094002826b007200dc481800310e200f40098049000d004e135801300ee01742318475095216a42d589c308f2) (ReplayFast.packedGroup 3 0x4c18782f9000a165c1c9843b10bd002601a8007802a001c00785470a5a0024438800f001a25bc218801112c10036001802d000e151c11b84b3001a0a0c0198e588013001c00785f10011003e0098017008e003a00bc007002615b4007c0f510e1003600180070966004c1b9863f049201942154009802600bc119805f001236f40c240098b0e08cc02f800d06560022006c0130bc2091a003c007001a022c01c8998801b011400380131332003c53480c0800f00540018029001a19d40098017010e022c474892d119a213c48c823b0536001c29f8835105e20cc3c6881f0f720c2c65f8ebb12c213042cb81a704ce)) (q (ReplayFast.packedGroup 2 0xe00180070012152c52e40038006001c15582f304da01940314003800602540034003800e004c0048003000a31c403c8a5301810016001800900260c3c37a8307087e21ca001c007001229740018009000e004c1b980050016003421f8130801b000c0098373000e0024002800b0035001600180090802) (q (ReplayFast.packedGroup 1 0x1c4b7843700b224b2004c001028e000e0018005002215340308871085a10e476582e6800f000425983ff0b1a0e7c0758042800b000c03440018002) (ReplayFast.packedGroup 0 0xa8001000a000c0038061028d001e00480810006000405d8003019a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478341 : (runProg 6 (evenMask 217) (s2478341,get4 s2478341 0) p2478341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h44 h58 h60 h64 h73 h84 h90 h92 h122
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u7 := Z300
  have u71 := Z301
  have u9 := (R u73 Z387 73)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u90 (R u73 Z1271 73) 90) 121)
  have good : Claims4 f s2478341 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z3826,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,(R u71 Z1171 71),(R u121 Z2096 121),(R Z2883 u64 64)⟩,⟨⟨(R u90 (R u73 Z476 73) 90),Z3970,(R u90 (R u73 Z476 73) 90),(R u90 (R u73 Z476 73) 90)⟩,Z1475,Z2367,(R u57 Z3118 57)⟩,⟨⟨(R u7 Z722 7),Z4075,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1597,(R Z2567 u58 58),Z3309⟩,⟨⟨(R u84 Z952 84),Z4153,(R u84 Z952 84),(R u84 Z952 84)⟩,Z1860,(R u101 Z2745 101),Z3582⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3875,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u84 Z1213 84),(R Z2217 u108 108),Z2910⟩,⟨⟨(R u73 Z535 73),Z4007,(R u73 Z535 73),(R u73 Z535 73)⟩,Z1516,Z2394,(R Z3183 u58 58)⟩,⟨⟨Z769,Z4105,Z769,Z769⟩,(R Z1628 u64 64),Z2619,Z3332⟩,⟨Z1025,Z1905,Z2773,Z3632⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3918,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u90 Z1331 90),(R u37 Z2281 37),(R u121 Z2942 121)⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z4041,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,Z1550,(R u44 Z2442 44),(R Z3236 u64 64)⟩,⟨⟨Z798,Z4121,Z798,Z798⟩,(R u37 (R u1 Z1672 1) 37),Z2659,Z3397⟩,⟨Z1082,(R u37 (R u7 Z1973 7) 37),Z2803,Z3701⟩⟩,⟨⟨⟨(R u71 Z370 71),Z3949,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1365,Z2341,(R u121 Z3039 121)⟩,⟨⟨Z677,Z4058,Z677,Z677⟩,Z1572,(R Z2487 u108 108),Z3293⟩,⟨⟨Z833,(R Z4137 u60 60),Z833,Z833⟩,Z1755,Z2690,Z3500⟩,⟨Z1129,Z2048,Z2839,Z3776⟩⟩⟩,⟨⟨⟨⟨Z61,Z3830,Z61,Z61⟩,Z1177,(R u121 (R u73 Z2109 73) 121),Z2887⟩,⟨⟨(R u90 Z485 90),Z3974,(R u90 Z485 90),(R u90 Z485 90)⟩,(R Z1496 u89 89),Z2371,(R u121 Z3136 121)⟩,⟨⟨(R u71 Z739 71),Z4079,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1602,Z2580,Z3316⟩,⟨⟨(R u84 Z1000 84),Z4157,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R Z1868 u108 108),Z2757,Z3591⟩⟩,⟨⟨⟨Z259,Z3879,Z259,Z259⟩,(R u84 Z1220 84),(R Z2221 u108 108),(R u57 Z2922 57)⟩,⟨⟨(R u44 Z550 44),Z4011,(R u44 Z550 44),(R u44 Z550 44)⟩,Z1530,Z2411,Z3200⟩,⟨⟨Z774,Z4109,Z774,Z774⟩,(R Z1632 u64 64),Z2639,Z3351⟩,⟨(R Z1046 u5 5),Z1931,Z2784,Z3647⟩⟩,⟨⟨⟨Z334,Z3927,Z334,Z334⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),(R u101 Z2304 101),(R u57 Z3011 57)⟩,⟨⟨(R (R Z621 u5 5) u9 9),Z4045,(R (R Z621 u5 5) u9 9),(R (R Z621 u5 5) u9 9)⟩,Z1557,Z2464,Z3247⟩,⟨⟨Z802,Z4125,Z802,Z802⟩,Z1724,Z2678,Z3439⟩,⟨Z1089,(R u101 (R u71 Z1999 71) 101),Z2807,Z3713⟩⟩,⟨⟨⟨(R u73 (R u65 Z422 65) 73),Z3953,(R u73 (R u65 Z422 65) 73),(R u73 (R u65 Z422 65) 73)⟩,(R (R Z1388 u89 89) u92 92),Z2346,(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z694,(R Z4062 u60 60),Z694,Z694⟩,Z1581,(R u57 Z2497 57),Z3297⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z4141,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,Z1765,Z2694,Z3519⟩,⟨(R u7 Z1139 7),Z2054,Z2850,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3837,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1191,Z2161,Z2897⟩,⟨⟨(R Z515 u9 9),Z3978,(R Z515 u9 9),(R Z515 u9 9)⟩,Z1502,Z2375,(R u121 Z3143 121)⟩,⟨⟨(R u71 Z748 71),Z4089,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1607,(R Z2589 u122 122),Z3321⟩,⟨⟨(R u84 Z1009 84),Z4161,(R u84 Z1009 84),(R u84 Z1009 84)⟩,(R u37 (R Z1888 u5 5) 37),Z2765,Z3613⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3883,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u84 Z1225 84),(R u44 Z2227 44),(R u57 Z2926 57)⟩,⟨⟨(R u44 Z564 44),Z4015,(R u44 Z564 44),(R u44 Z564 44)⟩,Z1535,Z2420,(R Z3207 u122 122)⟩,⟨⟨Z780,Z4113,Z780,Z780⟩,Z1648,Z2643,Z3373⟩,⟨(R (R Z1070 u69 69) u81 81),(R u101 Z1936 101),Z2793,Z3665⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3937,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1346,(R u101 Z2316 101),(R u57 Z3015 57)⟩,⟨⟨Z635,Z4049,Z635,Z635⟩,Z1562,Z2476,Z3258⟩,⟨⟨Z806,Z4129,Z806,Z806⟩,Z1730,(R u84 Z2682 84),Z3451⟩,⟨Z1100,Z2023,Z2815,Z3753⟩⟩,⟨⟨⟨Z440,(R Z3957 u60 60),Z440,Z440⟩,Z1400,Z2351,(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨Z703,Z4067,Z703,Z703⟩,Z1585,(R u121 Z2525 121),Z3301⟩,⟨⟨(R u90 Z908 90),Z4145,(R u90 Z908 90),(R u90 Z908 90)⟩,(R (R Z1813 u67 67) u97 97),(R u37 Z2716 37),Z3531⟩,⟨(R u7 Z1148 7),Z2059,Z2859,Z3792⟩⟩⟩,⟨⟨⟨⟨Z159,Z3866,Z159,Z159⟩,Z1202,(R Z2168 u122 122),Z2906⟩,⟨⟨Z525,Z4002,Z525,Z525⟩,Z1509,Z2382,Z3158⟩,⟨⟨Z759,(R Z4097 u60 60),Z759,Z759⟩,Z1614,Z2601,Z3325⟩,⟨⟨(R (R u84 Z1020 84) u92 92),(R Z4165 u60 60),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,(R u101 Z1895 101),Z2769,Z3617⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3901,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1232,(R u44 Z2234 44),(R u121 Z2936 121)⟩,⟨⟨(R Z593 u92 92),Z4036,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1542,Z2434,(R Z3232 u64 64)⟩,⟨⟨Z791,Z4117,Z791,Z791⟩,Z1656,Z2647,Z3386⟩,⟨Z1076,(R u101 Z1941 101),Z2797,Z3675⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3944,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1358,Z2332,(R u121 Z3029 121)⟩,⟨⟨Z652,Z4054,Z652,Z652⟩,Z1566,(R Z2483 u108 108),Z3262⟩,⟨⟨(R u1 Z817 1),Z4133,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1735,(R u84 Z2686 84),Z3469⟩,⟨Z1123,Z2030,Z2832,Z3757⟩⟩,⟨⟨⟨Z458,Z3963,Z458,Z458⟩,Z1469,Z2361,(R u57 Z3111 57)⟩,⟨⟨(R u7 Z714 7),Z4071,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1590,(R Z2562 u58 58),Z3305⟩,⟨⟨(R Z938 u20 20),Z4149,(R Z938 u20 20),(R Z938 u20 20)⟩,Z1819,(R u101 Z2734 101),Z3574⟩,⟨(R u71 Z1163 71),(R u57 Z2067 57),Z2875,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z39 1),Z3827,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1172 71),(R u121 (R u73 Z2100 73) 121),(R Z2884 u64 64)⟩,⟨⟨(R u90 Z478 90),Z3971,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1476,Z2368,(R u57 Z3123 57)⟩,⟨⟨(R u7 Z725 7),(R Z4076 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1598,Z2570,Z3310⟩,⟨⟨(R (R Z969 u67 67) u81 81),Z4154,(R (R Z969 u67 67) u81 81),(R (R Z969 u67 67) u81 81)⟩,(R Z1865 u108 108),Z2748,Z3583⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3876,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u84 Z1215 84),(R Z2218 u108 108),Z2911⟩,⟨⟨Z538,Z4008,Z538,Z538⟩,Z1520,Z2401,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z770,Z4106,Z770,Z770⟩,(R Z1629 u64 64),Z2633,Z3336⟩,⟨Z1028,(R u37 Z1906 37),Z2780,Z3635⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3921,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R u90 (R Z1335 u89 89) 90) u92 92),(R u37 Z2285 37),(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨⟨Z599,Z4042,Z599,Z599⟩,Z1553,(R u44 Z2446 44),Z3237⟩,⟨⟨Z799,Z4122,Z799,Z799⟩,(R u37 (R u1 Z1677 1) 37),Z2674,Z3425⟩,⟨Z1083,(R u37 (R u7 Z1974 7) 37),Z2804,Z3703⟩⟩,⟨⟨⟨Z386,Z3950,Z386,Z386⟩,Z1366,Z2343,(R u121 Z3040 121)⟩,⟨⟨Z678,Z4059,Z678,Z678⟩,Z1574,Z2488,Z3294⟩,⟨⟨Z864,Z4138,Z864,Z864⟩,(R (R Z1760 u66 66) u97 97),(R u84 Z2691 84),Z3501⟩,⟨(R u7 Z1132 7),Z2049,Z2841,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3832,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1182,Z2117,Z2888⟩,⟨⟨Z493,Z3975,Z493,Z493⟩,(R Z1498 u89 89),Z2372,(R u121 Z3137 121)⟩,⟨⟨(R u71 Z740 71),Z4082,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1603,Z2583,Z3317⟩,⟨⟨(R u84 Z1002 84),Z4158,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R Z1869 u108 108),Z2758,Z3593⟩⟩,⟨⟨⟨Z261,Z3880,Z261,Z261⟩,(R u84 Z1221 84),Z2222,(R u57 Z2923 57)⟩,⟨⟨(R u44 Z553 44),Z4012,(R u44 Z553 44),(R u44 Z553 44)⟩,(R u90 Z1531 90),Z2414,Z3204⟩,⟨⟨Z775,Z4110,Z775,Z775⟩,Z1635,Z2640,Z3352⟩,⟨(R Z1049 u5 5),(R u101 Z1932 101),Z2788,Z3651⟩⟩,⟨⟨⟨(R u7 Z337 7),Z3929,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),(R u101 Z2307 101),(R u57 Z3012 57)⟩,⟨⟨(R (R Z625 u5 5) u9 9),Z4046,(R (R Z625 u5 5) u9 9),(R (R Z625 u5 5) u9 9)⟩,Z1558,Z2465,Z3252⟩,⟨⟨Z803,(R Z4126 u60 60),Z803,Z803⟩,Z1726,Z2679,Z3443⟩,⟨Z1092,(R u101 (R u71 Z2000 71) 101),Z2808,Z3716⟩⟩,⟨⟨⟨(R u73 (R u65 Z424 65) 73),Z3954,(R u73 (R u65 Z424 65) 73),(R u73 (R u65 Z424 65) 73)⟩,(R (R Z1389 u89 89) u92 92),Z2347,(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z698,Z4063,Z698,Z698⟩,Z1582,(R u57 Z2503 57),Z3298⟩,⟨⟨(R u90 (R u84 Z901 84) 90),Z4142,(R u90 (R u84 Z901 84) 90),(R u90 (R u84 Z901 84) 90)⟩,Z1773,Z2700,Z3524⟩,⟨(R u7 Z1141 7),Z2055,Z2855,Z3786⟩⟩⟩,⟨⟨⟨⟨Z141,Z3839,Z141,Z141⟩,Z1196,(R (R Z2164 u108 108) u122 122),Z2899⟩,⟨⟨(R u73 Z520 73),Z3979,(R u73 Z520 73),(R u73 Z520 73)⟩,Z1503,Z2377,(R u121 Z3144 121)⟩,⟨⟨(R u71 Z749 71),Z4091,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1608,(R Z2591 u122 122),Z3322⟩,⟨⟨(R u84 Z1012 84),(R Z4162 u60 60),(R u84 Z1012 84),(R u84 Z1012 84)⟩,(R u101 Z1889 101),Z2766,Z3614⟩⟩,⟨⟨⟨Z293,Z3884,Z293,Z293⟩,(R u84 Z1226 84),(R u44 Z2228 44),(R u57 Z2927 57)⟩,⟨⟨(R u44 Z565 44),Z4016,(R u44 Z565 44),(R u44 Z565 44)⟩,(R u90 Z1537 90),Z2427,(R Z3209 u122 122)⟩,⟨⟨Z787,Z4114,Z787,Z787⟩,(R Z1653 u92 92),Z2644,Z3382⟩,⟨(R (R Z1072 u69 69) u81 81),(R u101 Z1937 101),Z2794,Z3666⟩⟩,⟨⟨⟨Z360,Z3939,Z360,Z360⟩,Z1347,(R u101 Z2317 101),(R u121 Z3026 121)⟩,⟨⟨(R u73 Z638 73),Z4050,(R u73 Z638 73),(R u73 Z638 73)⟩,Z1563,Z2477,Z3259⟩,⟨⟨Z808,Z4130,Z808,Z808⟩,Z1731,(R u84 Z2683 84),Z3452⟩,⟨Z1102,Z2025,Z2817,Z3754⟩⟩,⟨⟨⟨Z451,Z3958,Z451,Z451⟩,(R (R (R Z1418 u20 20) u26 26) u60 60),Z2356,Z3105⟩,⟨⟨Z705,Z4068,Z705,Z705⟩,Z1586,(R (R Z2537 u81 81) u97 97),Z3302⟩,⟨⟨Z917,Z4146,Z917,Z917⟩,(R (R Z1814 u67 67) u97 97),Z2722,Z3534⟩,⟨(R u7 Z1149 7),Z2060,Z2862,Z3801⟩⟩⟩,⟨⟨⟨⟨(R Z164 u20 20),Z3868,(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z1205 u20 20),(R (R Z2169 u108 108) u122 122),Z2907⟩,⟨⟨Z526,Z4003,Z526,Z526⟩,Z1510,Z2385,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z761,Z4101,Z761,Z761⟩,Z1617,Z2615,Z3327⟩,⟨⟨(R (R u84 Z1021 84) u92 92),(R Z4166 u60 60),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,(R u101 Z1896 101),Z2770,Z3618⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3905,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1248 57),(R u44 Z2236 44),(R u121 Z2937 121)⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4038,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,(R u90 Z1543 90),Z2435,(R Z3233 u64 64)⟩,⟨⟨Z794,Z4118,Z794,Z794⟩,(R Z1657 u92 92),Z2648,Z3388⟩,⟨Z1077,Z1958,Z2799,Z3677⟩⟩,⟨⟨⟨(R u71 Z367 71),Z3945,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1362,Z2333,(R u121 Z3036 121)⟩,⟨⟨Z654,Z4055,Z654,Z654⟩,Z1568,(R Z2484 u108 108),Z3263⟩,⟨⟨(R u1 Z823 1),Z4134,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1749,Z2687,Z3477⟩,⟨Z1124,Z2031,Z2833,Z3762⟩⟩,⟨⟨⟨(R u90 (R u73 Z469 73) 90),Z3964,(R u90 (R u73 Z469 73) 90),(R u90 (R u73 Z469 73) 90)⟩,Z1470,Z2362,(R u57 Z3112 57)⟩,⟨⟨(R u7 Z716 7),Z4072,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1592,(R Z2563 u58 58),Z3306⟩,⟨⟨(R Z940 u20 20),(R Z4150 u60 60),(R Z940 u20 20),(R Z940 u20 20)⟩,Z1845,(R u101 Z2736 101),Z3575⟩,⟨(R u71 Z1165 71),(R u57 Z2070 57),(R Z2880 u64 64),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z42 1),Z3828,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1174 71),(R u121 Z2102 121),(R Z2885 u64 64)⟩,⟨⟨Z479,Z3972,Z479,Z479⟩,(R Z1494 u89 89),Z2369,(R u57 Z3124 57)⟩,⟨⟨(R u71 Z733 71),Z4077,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1600,Z2573,Z3314⟩,⟨⟨(R u84 Z997 84),(R Z4155 u60 60),(R u84 Z997 84),(R u84 Z997 84)⟩,(R Z1866 u108 108),Z2753,Z3585⟩⟩,⟨⟨⟨Z247,Z3877,Z247,Z247⟩,Z1217,(R Z2219 u108 108),(R u57 Z2919 57)⟩,⟨⟨(R Z544 u67 67),Z4009,(R Z544 u67 67),(R Z544 u67 67)⟩,(R u90 Z1527 90),Z2404,Z3194⟩,⟨⟨Z771,Z4107,Z771,Z771⟩,(R Z1630 u64 64),Z2636,Z3338⟩,⟨Z1030,(R u37 Z1909 37),Z2781,Z3641⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3923,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),(R u37 Z2291 37),Z2999⟩,⟨⟨Z602,Z4043,Z602,Z602⟩,Z1554,(R Z2459 u64 64),Z3241⟩,⟨⟨Z800,Z4123,Z800,Z800⟩,(R u37 (R u1 Z1678 1) 37),Z2675,Z3433⟩,⟨Z1087,(R u101 (R u71 Z1988 71) 101),Z2805,Z3708⟩⟩,⟨⟨⟨(R u73 (R u65 Z415 65) 73),Z3951,(R u73 (R u65 Z415 65) 73),(R u73 (R u65 Z415 65) 73)⟩,Z1367,Z2344,(R u121 Z3041 121)⟩,⟨⟨Z681,Z4060,Z681,Z681⟩,Z1579,(R u57 Z2490 57),Z3295⟩,⟨⟨Z871,Z4139,Z871,Z871⟩,(R (R Z1761 u66 66) u97 97),(R u84 Z2692 84),Z3505⟩,⟨(R u7 Z1135 7),Z2051,Z2843,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3833,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1184,(R Z2142 u58 58),Z2889⟩,⟨⟨Z499,Z3976,Z499,Z499⟩,(R Z1499 u89 89),Z2373,(R u121 Z3138 121)⟩,⟨⟨(R u71 Z745 71),Z4085,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1605,Z2586,Z3318⟩,⟨⟨(R u84 Z1006 84),(R Z4159 u60 60),(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R Z1870 u108 108),Z2762,Z3596⟩⟩,⟨⟨⟨Z264,Z3881,Z264,Z264⟩,Z1222,(R u44 Z2224 44),(R u57 Z2924 57)⟩,⟨⟨(R u44 Z555 44),Z4013,(R u44 Z555 44),(R u44 Z555 44)⟩,(R u90 Z1532 90),Z2415,(R Z3205 u122 122)⟩,⟨⟨Z777,(R Z4111 u60 60),Z777,Z777⟩,Z1636,Z2641,Z3353⟩,⟨Z1058,(R u101 Z1933 101),Z2790,Z3661⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3931,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1341,(R u101 Z2310 101),(R u57 Z3013 57)⟩,⟨⟨(R u73 Z626 73),(R Z4047 u60 60),(R u73 Z626 73),(R u73 Z626 73)⟩,Z1559,Z2470,Z3255⟩,⟨⟨Z804,(R Z4127 u60 60),Z804,Z804⟩,Z1728,(R u84 Z2680 84),Z3446⟩,⟨Z1094,Z2011,Z2811,Z3746⟩⟩,⟨⟨⟨(R u73 (R u65 Z428 65) 73),Z3955,(R u73 (R u65 Z428 65) 73),(R u73 (R u65 Z428 65) 73)⟩,(R (R Z1390 u89 89) u92 92),Z2348,(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨⟨Z699,Z4064,Z699,Z699⟩,Z1583,(R u121 Z2516 121),Z3299⟩,⟨⟨(R u84 Z903 84),Z4143,(R u84 Z903 84),(R u84 Z903 84)⟩,Z1787,(R u37 Z2710 37),Z3525⟩,⟨(R u7 Z1145 7),Z2056,Z2856,Z3787⟩⟩⟩,⟨⟨⟨⟨Z152,Z3854,Z152,Z152⟩,Z1197,(R (R Z2166 u108 108) u122 122),Z2900⟩,⟨⟨(R u73 Z522 73),Z4000,(R u73 Z522 73),(R u73 Z522 73)⟩,Z1504,Z2379,(R u121 Z3149 121)⟩,⟨⟨(R u71 Z751 71),Z4093,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1611,(R Z2592 u122 122),Z3323⟩,⟨⟨(R (R u84 Z1017 84) u92 92),Z4163,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,(R u101 Z1891 101),Z2767,Z3615⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3886,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u84 Z1227 84),(R u44 Z2230 44),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z567,Z4034,Z567,Z567⟩,(R u90 Z1538 90),Z2430,(R Z3210 u122 122)⟩,⟨⟨Z788,Z4115,Z788,Z788⟩,(R Z1654 u92 92),Z2645,Z3384⟩,⟨(R (R Z1074 u69 69) u81 81),(R u101 Z1939 101),Z2795,Z3668⟩⟩,⟨⟨⟨(R u71 Z362 71),Z3941,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1348,Z2325,(R u121 Z3027 121)⟩,⟨⟨Z641,Z4051,Z641,Z641⟩,Z1564,Z2481,Z3260⟩,⟨⟨Z809,Z4131,Z809,Z809⟩,Z1732,Z2684,Z3454⟩,⟨Z1103,Z2027,Z2824,Z3755⟩⟩,⟨⟨⟨Z453,Z3959,Z453,Z453⟩,(R (R (R Z1420 u20 20) u26 26) u60 60),Z2358,(R u57 Z3106 57)⟩,⟨⟨(R u7 Z707 7),Z4069,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1588,Z2541,Z3303⟩,⟨⟨Z932,Z4147,Z932,Z932⟩,(R (R Z1817 u67 67) u97 97),(R u101 Z2729 101),Z3545⟩,⟨(R u71 Z1158 71),Z2061,Z2865,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u84 Z184 84),Z3873,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u84 Z1209 84),Z2170,Z2908⟩,⟨⟨Z529,Z4005,Z529,Z529⟩,Z1514,Z2388,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z764,Z4103,Z764,Z764⟩,Z1623,Z2616,Z3328⟩,⟨⟨(R (R u84 Z1022 84) u92 92),Z4167,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,(R u101 Z1901 101),Z2771,Z3619⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3907,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1250 57),(R u44 Z2238 44),(R u121 Z2939 121)⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4039,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,(R u90 Z1544 90),Z2437,(R Z3234 u64 64)⟩,⟨⟨Z796,Z4119,Z796,Z796⟩,(R Z1658 u92 92),Z2650,Z3390⟩,⟨Z1079,(R u37 (R u7 Z1962 7) 37),Z2801,Z3689⟩⟩,⟨⟨⟨(R u71 Z368 71),Z3946,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1363,Z2335,(R u121 Z3037 121)⟩,⟨⟨Z675,Z4056,Z675,Z675⟩,Z1569,Z2485,Z3291⟩,⟨⟨(R u1 Z827 1),Z4135,(R u1 Z827 1),(R u1 Z827 1)⟩,Z1750,(R u84 Z2688 84),Z3483⟩,⟨Z1126,Z2033,Z2834,Z3763⟩⟩,⟨⟨⟨(R u73 Z470 73),Z3965,(R u73 Z470 73),(R u73 Z470 73)⟩,Z1472,Z2365,(R u57 Z3116 57)⟩,⟨⟨(R u7 Z719 7),Z4073,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1594,(R Z2565 u58 58),Z3307⟩,⟨⟨(R u84 Z948 84),Z4151,(R u84 Z948 84),(R u84 Z948 84)⟩,Z1850,(R u101 Z2738 101),Z3577⟩,⟨(R u71 Z1167 71),(R Z2086 u9 9),(R Z2881 u64 64),Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z45 1),Z3829,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1175 71),(R u121 (R u73 Z2106 73) 121),Z2886⟩,⟨⟨(R u90 Z482 90),Z3973,(R u90 Z482 90),(R u90 Z482 90)⟩,(R Z1495 u89 89),Z2370,(R u121 Z3132 121)⟩,⟨⟨(R u71 Z736 71),Z4078,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1601,Z2579,Z3315⟩,⟨⟨(R u84 Z999 84),Z4156,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1867,Z2755,Z3589⟩⟩,⟨⟨⟨Z258,Z3878,Z258,Z258⟩,(R u84 Z1219 84),(R Z2220 u108 108),(R u57 Z2921 57)⟩,⟨⟨Z546,Z4010,Z546,Z546⟩,Z1528,Z2409,Z3199⟩,⟨⟨Z772,Z4108,Z772,Z772⟩,(R Z1631 u64 64),Z2638,Z3339⟩,⟨Z1032,(R u37 Z1912 37),Z2783,Z3645⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z3925,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R u37 Z2294 37),(R u57 Z3010 57)⟩,⟨⟨Z609,Z4044,Z609,Z609⟩,Z1556,Z2463,Z3245⟩,⟨⟨Z801,Z4124,Z801,Z801⟩,Z1712,(R u84 Z2677 84),Z3434⟩,⟨Z1088,(R u101 (R u71 Z1997 71) 101),Z2806,Z3710⟩⟩,⟨⟨⟨(R u73 (R u65 Z418 65) 73),Z3952,(R u73 (R u65 Z418 65) 73),(R u73 (R u65 Z418 65) 73)⟩,Z1384,Z2345,Z3083⟩,⟨⟨Z688,Z4061,Z688,Z688⟩,Z1580,(R u57 Z2493 57),Z3296⟩,⟨⟨Z883,Z4140,Z883,Z883⟩,(R (R Z1763 u66 66) u97 97),(R u84 Z2693 84),Z3506⟩,⟨(R u7 Z1137 7),Z2053,Z2847,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1186,Z2152,Z2896⟩,⟨⟨Z503,(R Z3977 u60 60),Z503,Z503⟩,Z1500,Z2374,(R u121 Z3142 121)⟩,⟨⟨(R u71 Z746 71),Z4087,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1606,(R Z2588 u122 122),Z3319⟩,⟨⟨(R u84 Z1008 84),Z4160,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u37 Z1885 37),Z2764,Z3610⟩⟩,⟨⟨⟨Z267,Z3882,Z267,Z267⟩,Z1223,(R u44 Z2225 44),(R u57 Z2925 57)⟩,⟨⟨(R u44 Z559 44),(R Z4014 u60 60),(R u44 Z559 44),(R u44 Z559 44)⟩,(R u90 Z1533 90),Z2418,(R Z3206 u122 122)⟩,⟨⟨Z778,Z4112,Z778,Z778⟩,Z1647,Z2642,Z3359⟩,⟨Z1064,(R u101 Z1934 101),Z2791,Z3663⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z3933 u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1342,(R u101 Z2311 101),(R u57 Z3014 57)⟩,⟨⟨(R u73 Z631 73),Z4048,(R u73 Z631 73),(R u73 Z631 73)⟩,Z1560,Z2471,Z3257⟩,⟨⟨Z805,Z4128,Z805,Z805⟩,Z1729,Z2681,Z3449⟩,⟨Z1098,Z2022,Z2813,Z3752⟩⟩,⟨⟨⟨(R (R u73 Z436 73) u89 89),Z3956,(R (R u73 Z436 73) u89 89),(R (R u73 Z436 73) u89 89)⟩,(R (R Z1391 u89 89) u92 92),Z2349,(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨Z701,Z4065,Z701,Z701⟩,Z1584,(R u121 Z2519 121),Z3300⟩,⟨⟨(R u90 (R u84 Z905 84) 90),(R Z4144 u60 60),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,Z1799,(R u37 Z2712 37),Z3528⟩,⟨(R u7 Z1146 7),Z2057,Z2858,Z3789⟩⟩⟩,⟨⟨⟨⟨Z156,Z3861,Z156,Z156⟩,Z1198,(R (R Z2167 u108 108) u122 122),Z2901⟩,⟨⟨(R u73 Z523 73),Z4001,(R u73 Z523 73),(R u73 Z523 73)⟩,Z1508,Z2380,(R u121 Z3150 121)⟩,⟨⟨Z758,Z4095,Z758,Z758⟩,Z1612,Z2594,Z3324⟩,⟨⟨(R (R u84 Z1018 84) u92 92),Z4164,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,(R u101 Z1892 101),Z2768,Z3616⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3895,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1228,(R u44 Z2232 44),(R u121 Z2935 121)⟩,⟨⟨Z583,Z4035,Z583,Z583⟩,(R u90 Z1539 90),Z2432,Z3211⟩,⟨⟨Z790,Z4116,Z790,Z790⟩,(R Z1655 u92 92),Z2646,Z3385⟩,⟨(R (R Z1075 u69 69) u81 81),(R u101 Z1940 101),Z2796,Z3670⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3943,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1355,Z2329,(R u121 Z3028 121)⟩,⟨⟨(R Z649 u69 69),Z4053,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1565,(R Z2482 u108 108),Z3261⟩,⟨⟨(R u1 Z814 1),Z4132,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1734,Z2685,Z3458⟩,⟨Z1117,Z2028,Z2829,Z3756⟩⟩,⟨⟨⟨Z455,Z3961,Z455,Z455⟩,Z1447,Z2359,(R u57 Z3110 57)⟩,⟨⟨(R u7 Z713 7),Z4070,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1589,Z2560,Z3304⟩,⟨⟨Z935,Z4148,Z935,Z935⟩,Z1818,(R u101 Z2732 101),Z3572⟩,⟨(R u71 Z1161 71),Z2064,Z2869,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u84 Z186 84),Z3874,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1210,Z2196,Z2909⟩,⟨⟨(R u73 Z531 73),Z4006,(R u73 Z531 73),(R u73 Z531 73)⟩,Z1515,Z2392,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z768,Z4104,Z768,Z768⟩,Z1627,Z2618,Z3331⟩,⟨Z1023,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2772,Z3620⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3915,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u57 Z1253 57),(R u44 Z2241 44),(R u121 Z2940 121)⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4040,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,(R u90 Z1545 90),(R u44 Z2440 44),(R Z3235 u64 64)⟩,⟨⟨Z797,Z4120,Z797,Z797⟩,(R u37 (R u1 Z1666 1) 37),Z2653,Z3395⟩,⟨Z1080,(R u37 (R u7 Z1971 7) 37),Z2802,Z3691⟩⟩,⟨⟨⟨(R u71 Z369 71),Z3948,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1364,Z2339,(R u121 Z3038 121)⟩,⟨⟨Z676,Z4057,Z676,Z676⟩,Z1571,(R Z2486 u108 108),Z3292⟩,⟨⟨(R u1 Z828 1),Z4136,(R u1 Z828 1),(R u1 Z828 1)⟩,Z1752,(R u84 Z2689 84),Z3495⟩,⟨Z1128,Z2034,Z2837,Z3775⟩⟩,⟨⟨⟨(R u90 (R u73 Z472 73) 90),Z3968,(R u90 (R u73 Z472 73) 90),(R u90 (R u73 Z472 73) 90)⟩,Z1473,Z2366,(R u57 Z3117 57)⟩,⟨⟨(R u7 Z720 7),Z4074,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1595,(R Z2566 u58 58),Z3308⟩,⟨⟨(R u84 Z950 84),Z4152,(R u84 Z950 84),(R u84 Z950 84)⟩,Z1851,(R u101 Z2742 101),Z3579⟩,⟨(R u71 Z1169 71),(R u121 Z2093 121),Z2882,Z3825⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478341 ok2478341)
