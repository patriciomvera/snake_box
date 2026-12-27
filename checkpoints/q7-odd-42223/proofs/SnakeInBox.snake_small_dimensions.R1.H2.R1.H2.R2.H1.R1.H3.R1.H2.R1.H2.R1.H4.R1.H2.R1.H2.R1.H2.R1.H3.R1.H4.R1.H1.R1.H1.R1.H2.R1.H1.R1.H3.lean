import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2313457 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1794259) (lf 3244303) (lf 9518817198302440767492)) (node (lf 32437673631771) (lf 140202833862875) (lf 3449251) (lf 32437673631771)) (node (lf 1053937981860438178) (lf 16040943843) (lf 1695784) (lf 1053937981860438178)) (node (lf 1441187619047604256) (lf 17114816747) (lf 17047249022) (lf 1441187619047604256))) (node (node (lf 73735) (lf 990909030104334484) (lf 3424553) (lf 73735)) (node (lf 12819112095) (lf 9445746396616225063072) (lf 1105992) (lf 12819112095)) (node (lf 1450033) (lf 139104127590605) (lf 131952938975276) (lf 1450033)) (node (lf 125908377182341) (lf 1139548160517701820) (lf 16912449615) (lf 125908377182341))) (node (node (lf 927837191354318982) (lf 1777877) (lf 3522881) (lf 927837191354318982)) (node (lf 2617548835) (lf 1062977070778040516) (lf 1597464) (lf 2617548835)) (node (lf 169328347742228) (lf 1974385) (lf 17046683700) (lf 169328347742228)) (node (lf 1925315) (lf 70927023743073) (lf 131956697071716) (lf 1925315))) (node (node (lf 46731190542357) (lf 139103322218715) (lf 3473761) (lf 46731190542357)) (node (lf 94569074278532) (lf 1908841) (lf 10469572636) (lf 94569074278532)) (node (lf 139100906021037) (lf 137454121795762) (lf 14227767360) (lf 139100906021037)) (node (lf 1712335) (lf 17248952545) (lf 1712335) (lf 1712335)))) (node (node (node (lf 1204359) (lf 12544200349672429617172) (lf 3277079) (lf 1204359)) (node (lf 102815008792731) (lf 9371954918371161129118) (lf 3416479) (lf 102815008792731)) (node (lf 11068532859376786243596) (lf 68727060930605) (lf 15435874344) (lf 11068532859376786243596)) (node (lf 1441222253865205792) (lf 16846119099) (lf 15033172040) (lf 1441222253865205792))) (node (node (lf 1237127) (lf 14967054487) (lf 3309867) (lf 1237127)) (node (lf 1318945) (lf 15772475619) (lf 15033491552) (lf 1318945)) (node (lf 62125695672361) (lf 8855504637150434525356) (lf 524340) (lf 62125695672361)) (node (lf 12027628456416746422278) (lf 1720445434923434078) (lf 123159530176596) (lf 12027628456416746422278))) (node (node (lf 11879587985) (lf 16846135515) (lf 3457353) (lf 11879587985)) (node (lf 8338730055520019054755) (lf 1062977070777794724) (lf 15033171992) (lf 8338730055520019054755)) (node (lf 1564823) (lf 111225898279995991998988336) (lf 13893058618) (lf 1564823)) (node (lf 6241787981) (lf 70926889525313) (lf 138553901154406) (lf 6241787981))) (node (node (lf 117108525670547) (lf 123709890928845) (lf 3359079) (lf 117108525670547)) (node (lf 10847144907794593103878) (lf 57731273269289) (lf 125354795368476) (lf 10847144907794593103878)) (node (lf 1564735) (lf 827477) (lf 16107044928) (lf 1564735)) (node (lf 1712209) (lf 3252619) (lf 1712209) (lf 1712209)))) (node (node (node (lf 1597603) (lf 117112149942421) (lf 3490073) (lf 1597603)) (node (lf 10478164982626875818004) (lf 106390194929471084095537184) (lf 10470088732) (lf 10478164982626875818004)) (node (lf 3288719399) (lf 130307900350637) (lf 11543150636) (lf 3288719399)) (node (lf 1630403) (lf 141304224768221) (lf 16912449608) (lf 1630403))) (node (node (lf 22541666230281) (lf 122060287819926) (lf 3506485) (lf 22541666230281)) (node (lf 53328528777241) (lf 1876069) (lf 16912539772) (lf 53328528777241)) (node (lf 62125695639569) (lf 62129856897071) (lf 647220) (lf 62125695639569)) (node (lf 99135754491495030974873608) (lf 1153061709118554334) (lf 138552693194836) (lf 99135754491495030974873608))) (node (node (lf 10134659219) (lf 14967070875) (lf 3178833) (lf 10134659219)) (node (lf 29140078370853) (lf 1612345848116068390) (lf 16912449560) (lf 29140078370853)) (node (lf 172627486793770) (lf 9445818464107210014928) (lf 126456320278586) (lf 172627486793770)) (node (lf 14832738501) (lf 141304359002353) (lf 139654889193596) (lf 14832738501))) (node (node (lf 1237015) (lf 139103053717709) (lf 3375473) (lf 1237015)) (node (lf 10920940892388331929608) (lf 62129453998121) (lf 139648446742556) (lf 10920940892388331929608)) (node (lf 69823350956063) (lf 2105577) (lf 1597512) (lf 69823350956063)) (node (lf 62127843385361) (lf 3482023) (lf 62127843385361) (lf 62127843385361)))) (node (node (node (lf 13221601413) (lf 121510330671253) (lf 3522845) (lf 13221601413)) (node (lf 8117414157133615939724) (lf 141302345490653) (lf 1105972) (lf 8117414157133615939724)) (node (lf 11745452199) (lf 132507057823917) (lf 11543314476) (lf 11745452199)) (node (lf 55530505183301) (lf 139104127525053) (lf 15301640271) (lf 55530505183301))) (node (node (lf 95118293082253) (lf 53332287332377) (lf 3408193) (lf 95118293082253)) (node (lf 53330676293657) (lf 130307497681093) (lf 11543085080) (lf 53330676293657)) (node (lf 1466531) (lf 140203907735783) (lf 15301640244) (lf 1466531)) (node (lf 1679555) (lf 2105473) (lf 131956428636256) (lf 1679555))) (node (node (lf 1220629) (lf 53332555767885) (lf 3318163) (lf 1220629)) (node (lf 55528894308389) (lf 127008828350631) (lf 102265050841116) (lf 55528894308389)) (node (lf 9224227824150620029098) (lf 2056403) (lf 1597504) (lf 9224227824150620029098)) (node (lf 663631) (lf 141304358904033) (lf 663631) (lf 663631))) (node (node (lf 10330573015638421454868) (lf 1826911) (lf 3482023) (lf 10330573015638421454868)) (node (lf 10994736874783114616866) (lf 1925227) (lf 524328) (lf 10994736874783114616866)) (node (lf 17114325179) (lf 17114833147) (lf 15302418532) (lf 17114325179)) (node (lf 1008921229322190992) (lf 3195149) (lf 1008921229322190992) (lf 1008921229322190992))))) (node (node (node (node (lf 1106053) (lf 1728659) (lf 3260687) (lf 1106053)) (node (lf 32437539397651) (lf 17114603743) (lf 3187075) (lf 32437539397651)) (node (lf 1053944579064422562) (lf 9224444023324234498218) (lf 14227767336) (lf 1053944579064422562)) (node (lf 1441222253865320496) (lf 17114816731) (lf 647240) (lf 1441222253865320496))) (node (node (lf 188423) (lf 990910679573102740) (lf 3457321) (lf 188423)) (node (lf 14966595743) (lf 15504023779) (lf 1695879) (lf 14966595743)) (node (lf 35737416622121) (lf 139104127590573) (lf 138550008840236) (lf 35737416622121)) (node (lf 954875284410613892) (lf 1153060608667254972) (lf 16913129596) (lf 954875284410613892))) (node (node (lf 1140957193) (lf 1843417) (lf 3547567) (lf 1140957193)) (node (lf 12013838499) (lf 1062977070778040484) (lf 589848) (lf 12013838499)) (node (lf 1466535) (lf 70926084186193) (lf 12482773050) (lf 1466535)) (node (lf 1925339) (lf 70927023743041) (lf 138553766936676) (lf 1925339))) (node (node (lf 29138736029701) (lf 139103053766869) (lf 3490145) (lf 29138736029701)) (node (lf 125355399856260) (lf 57731273498697) (lf 13892812828) (lf 125355399856260)) (node (lf 139100906021021) (lf 1024101) (lf 15033172032) (lf 139100906021021)) (node (lf 1695943) (lf 1157564759124345056) (lf 1695943) (lf 1695943)))) (node (node (node (lf 1335431) (lf 119311307530437) (lf 3408153) (lf 1335431)) (node (lf 120409073885339) (lf 1843297) (lf 3359103) (lf 120409073885339)) (node (lf 8707655931444491223180) (lf 132507057873125) (lf 16107044904) (lf 8707655931444491223180)) (node (lf 565315) (lf 2072701) (lf 15301640264) (lf 565315))) (node (node (lf 1368199) (lf 122060287918278) (lf 3391789) (lf 1368199)) (node (lf 18144022470681) (lf 15504007331) (lf 15301927012) (lf 18144022470681)) (node (lf 62126769446957) (lf 1957999) (lf 548916) (lf 62126769446957)) (node (lf 1035941177349128326) (lf 1720445434923434046) (lf 125358553464916) (lf 1035941177349128326))) (node (node (lf 14027071633) (lf 14832853147) (lf 3539273) (lf 14027071633)) (node (lf 1351717) (lf 1892455) (lf 15301640216) (lf 1351717)) (node (lf 1368215) (lf 111225898279995991730552880) (lf 116560715481146) (lf 1368215)) (node (lf 5167947789) (lf 70926889394241) (lf 139653412798566) (lf 5167947789))) (node (node (lf 117108525670533) (lf 139103322218709) (lf 3408231) (lf 117108525670533)) (node (lf 1035923583015338118) (lf 62129454227529) (lf 126454307012636) (lf 1035923583015338118)) (node (lf 35738356244511) (lf 827445) (lf 16912449600) (lf 35738356244511)) (node (lf 62127843418185) (lf 3293443) (lf 62127843418185) (lf 62127843418185)))) (node (node (node (lf 873787397950718084) (lf 121510599237829) (lf 3522841) (lf 873787397950718084)) (node (lf 10478164982626875768844) (lf 106390194929471084095471648) (lf 1105960) (lf 10478164982626875768844)) (node (lf 7449485359) (lf 139104127639725) (lf 102266124582956) (lf 7449485359)) (node (lf 1728707) (lf 139105067049149) (lf 17046683720) (lf 1728707))) (node (node (lf 40134926082057) (lf 122059885166742) (lf 3522869) (lf 40134926082057)) (node (lf 53330676293661) (lf 59930162274341) (lf 17046757502) (lf 53330676293661)) (node (lf 62126769446929) (lf 69826572574767) (lf 1695796) (lf 62126769446929)) (node (lf 99135754527527676485877768) (lf 1153061709118554302) (lf 139652204838996) (lf 99135754527527676485877768))) (node (node (lf 10403094675) (lf 9224371956933029675162) (lf 3211601) (lf 10403094675)) (node (lf 24741763391493) (lf 13208364209916567142438) (lf 17046683672) (lf 24741763391493)) (node (lf 172627486793754) (lf 9445818464107210014896) (lf 131953878499386) (lf 172627486793754)) (node (lf 15906480325) (lf 141304359002337) (lf 15906480325) (lf 15906480325))) (node (node (lf 1252017190627065862) (lf 121510330736797) (lf 3408241) (lf 1252017190627065862)) (node (lf 10920940892388331913224) (lf 15638257893) (lf 11543085096) (lf 10920940892388331913224)) (node (lf 69823216705567) (lf 2105561) (lf 14227767363) (lf 69823216705567)) (node (lf 62128917192721) (lf 3547567) (lf 62128917192721) (lf 62128917192721)))) (node (node (node (lf 11074183301) (lf 990910679573217476) (lf 3227943) (lf 11074183301)) (node (lf 2080595991) (lf 9445746397716005191888) (lf 12483354682) (lf 2080595991)) (node (lf 12819226795) (lf 139104396091597) (lf 116559775957036) (lf 12819226795)) (node (lf 55531042054213) (lf 1153060609606910172) (lf 15302516836) (lf 55531042054213))) (node (node (lf 112711552966797) (lf 48933972287513) (lf 3440961) (lf 112711552966797)) (node (lf 123705863954589) (lf 130307766132933) (lf 426008) (lf 123705863954589)) (node (lf 1466515) (lf 140203907735727) (lf 15435874356) (lf 1466515)) (node (lf 1794253) (lf 70927023841393) (lf 138553498501216) (lf 1794253))) (node (node (lf 29138736029715) (lf 53332555767837) (lf 3375457) (lf 29138736029715)) (node (lf 55528894341157) (lf 1071984270166999238) (lf 10469507100) (lf 55528894341157)) (node (lf 9224227824150620029082) (lf 1859795) (lf 589888) (lf 9224227824150620029082)) (node (lf 647239) (lf 17249050865) (lf 647239) (lf 647239))) (node (node (lf 10330573015638421454856) (lf 69825498701915) (lf 3506545) (lf 10330573015638421454856)) (node (lf 102816082665643) (lf 1630363545496281130) (lf 1597480) (lf 102816082665643)) (node (lf 17114325167) (lf 16980599019) (lf 15436636262) (lf 17114325167)) (node (lf 1745107) (lf 3244301) (lf 1745107) (lf 1745107))))) (node (node (node (node (lf 1335429) (lf 1744981) (lf 3326223) (lf 1335429)) (node (lf 50031738724379) (lf 17114587355) (lf 3219847) (lf 50031738724379)) (node (lf 1417261) (lf 1941613) (lf 15033172008) (lf 1417261)) (node (lf 1441222253865320480) (lf 17114816699) (lf 1695816) (lf 1441222253865320480))) (node (node (lf 319495) (lf 14967054547) (lf 3506473) (lf 319495)) (node (lf 12819095707) (lf 15772459235) (lf 14227767303) (lf 12819095707)) (node (lf 62125695688745) (lf 130307497500845) (lf 139649520484396) (lf 62125695688745)) (node (lf 1026932878448541828) (lf 2089087) (lf 17046683727) (lf 1026932878448541828))) (node (node (lf 3288473613) (lf 15101272277) (lf 3342663) (lf 3288473613)) (node (lf 15235063971) (lf 1044961022799544484) (lf 647192) (lf 15235063971)) (node (lf 1466519) (lf 111225898279995991999184944) (lf 13087752250) (lf 1466519)) (node (lf 1053962173398220994) (lf 70927023611969) (lf 139653278580836) (lf 1053962173398220994))) (node (node (lf 46730922074117) (lf 121510733455517) (lf 3514795) (lf 46730922074117)) (node (lf 1368103) (lf 57731273498665) (lf 116558702215196) (lf 1368103)) (node (lf 139100905906333) (lf 1024085) (lf 15301640256) (lf 139100905906333)) (node (lf 1827023) (lf 3195139) (lf 1827023) (lf 1827023)))) (node (node (node (lf 1335443) (lf 121510330785989) (lf 3424537) (lf 1335443)) (node (lf 981871590655615122) (lf 106390194929471084095537232) (lf 3383707) (lf 981871590655615122)) (node (lf 8707709976289488486540) (lf 139104396091627) (lf 16912449576) (lf 8707709976289488486540)) (node (lf 581699) (lf 1711438235534458972) (lf 15435874376) (lf 581699))) (node (node (lf 1630343) (lf 122060287918230) (lf 3391797) (lf 1630343)) (node (lf 35736342749209) (lf 15772442787) (lf 15436144742) (lf 35736342749209)) (node (lf 35737416572945) (lf 69826572574827) (lf 1597492) (lf 35737416572945)) (node (lf 44535120437257) (lf 1720445434923302974) (lf 126458065109076) (lf 44535120437257))) (node (node (lf 14027202705) (lf 14967070931) (lf 3195211) (lf 14027202705)) (node (lf 24741763391523) (lf 1612349146718330950) (lf 15435874328) (lf 24741763391523)) (node (lf 104465551376534) (lf 111225898279994892218925104) (lf 123157785346106) (lf 104465551376534)) (node (lf 14027432133) (lf 70926084087873) (lf 138554572243056) (lf 14027432133))) (node (node (lf 85771907383428) (lf 123709890928797) (lf 3391851) (lf 85771907383428)) (node (lf 10920688686960707141640) (lf 62129454227497) (lf 131951865233436) (lf 10920688686960707141640)) (node (lf 69823350956091) (lf 696373) (lf 17046683712) (lf 69823350956091)) (node (lf 62128917192781) (lf 3350935) (lf 62128917192781) (lf 62128917192781)))) (node (node (node (lf 1409392645) (lf 121510599237781) (lf 3244315) (lf 1409392645)) (node (lf 121506572230805) (lf 106390194929471083827036192) (lf 11543830572) (lf 121506572230805)) (node (lf 7449468971) (lf 139104396091621) (lf 11543248940) (lf 7449468971)) (node (lf 1859779) (lf 141304224653533) (lf 14227767375) (lf 1859779))) (node (node (lf 9887797112474236461060) (lf 1777753) (lf 3359035) (lf 9887797112474236461060)) (node (lf 35736342700049) (lf 130307766132963) (lf 10469212184) (lf 35736342700049)) (node (lf 132503030833297) (lf 69826438324271) (lf 14227767348) (lf 132503030833297)) (node (lf 99135754527527676485861384) (lf 1153061709118423230) (lf 125359358771296) (lf 99135754527527676485861384))) (node (node (lf 12013707411) (lf 1810525) (lf 3391829) (lf 12013707411)) (node (lf 55528357437477) (lf 128108608643271) (lf 10469310492) (lf 55528357437477)) (node (lf 1414164371814563866) (lf 9445818463007429755056) (lf 138550948364346) (lf 1414164371814563866)) (node (lf 13758931085) (lf 17249067249) (lf 13758931085) (lf 13758931085))) (node (node (lf 1237139) (lf 139103053717661) (lf 3441009) (lf 1237139)) (node (lf 1400875) (lf 16175145191) (lf 426024) (lf 1400875)) (node (lf 12819325103) (lf 1908953) (lf 14228676692) (lf 12819325103)) (node (lf 101553901283135817486237712) (lf 3383707) (lf 101553901283135817486237712) (lf 101553901283135817486237712)))) (node (node (node (lf 13221666949) (lf 990910679573217428) (lf 3375401) (lf 13221666949)) (node (lf 4228112411) (lf 9445746397716005191840) (lf 1105984) (lf 4228112411)) (node (lf 12819226791) (lf 139104396091565) (lf 123156845821996) (lf 12819226791)) (node (lf 125908377247941) (lf 1153060609606910140) (lf 16107044943) (lf 125908377247941))) (node (node (lf 9961593105864873607174) (lf 53332287234073) (lf 3473729) (lf 9961593105864873607174)) (node (lf 123705863938193) (lf 130307766132901) (lf 12482723864) (lf 123705863938193)) (node (lf 12550824099) (lf 140203773485287) (lf 16107044916) (lf 12550824099)) (node (lf 1925325) (lf 70927023841377) (lf 139653010145376) (lf 1925325))) (node (node (lf 46730922074131) (lf 68725987057693) (lf 3408225) (lf 46730922074131)) (node (lf 125905692565667) (lf 1071984270166999206) (lf 10469531676) (lf 125905692565667)) (node (lf 9224218816401005428890) (lf 1859763) (lf 647232) (lf 9224218816401005428890)) (node (lf 778319) (lf 17249050849) (lf 778319) (lf 778319))) (node (node (lf 10330573015638421438472) (lf 69825498701855) (lf 3539313) (lf 10330573015638421438472)) (node (lf 102815948431523) (lf 16040960235) (lf 589864) (lf 102815948431523)) (node (lf 17114325151) (lf 16980599003) (lf 16107724912) (lf 17114325151)) (node (lf 14698586323) (lf 3162383) (lf 14698586323) (lf 14698586323))))) (node (node (node (node (lf 1597573) (lf 51132995510293) (lf 3211543) (lf 1597573)) (node (lf 10404368998033204142098) (lf 17114587295) (lf 3391869) (lf 10404368998033204142098)) (node (lf 11068532859376786292772) (lf 68727060930661) (lf 15301640232) (lf 11068532859376786292772)) (node (lf 11806492703664705503264) (lf 16846250171) (lf 14227767368) (lf 11806492703664705503264))) (node (node (lf 581639) (lf 14967054535) (lf 3522857) (lf 581639)) (node (lf 14966579355) (lf 15369789603) (lf 14228185172) (lf 14966579355)) (node (lf 35737416605737) (lf 139104127393965) (lf 12482723892) (lf 35737416605737)) (node (lf 1630279) (lf 69826438225983) (lf 17047347326) (lf 1630279))) (node (node (lf 3288604689) (lf 14967087323) (lf 3424585) (lf 3288604689)) (node (lf 11476983971) (lf 1062975421309026468) (lf 14227767320) (lf 11476983971)) (node (lf 1564839) (lf 111225344864161882050265136) (lf 12482838586) (lf 1564839)) (node (lf 5436448837) (lf 70926889525345) (lf 131956831289446) (lf 5436448837))) (node (node (lf 46732801155093) (lf 139103053766813) (lf 3539297) (lf 46732801155093)) (node (lf 56628003282983) (lf 62129454243881) (lf 123155772080156) (lf 56628003282983)) (node (lf 103916332482716) (lf 1024053) (lf 15435874368) (lf 103916332482716)) (node (lf 1958095) (lf 3227907) (lf 1958095) (lf 1958095)))) (node (node (node (lf 1597587) (lf 121510330785941) (lf 3473689) (lf 1597587)) (node (lf 1286173) (lf 106389051217826615441096736) (lf 1105944) (lf 1286173)) (node (lf 8707709974640019669132) (lf 139104127639781) (lf 17046683688) (lf 8707709974640019669132)) (node (lf 1614019) (lf 141304224768237) (lf 16107044936) (lf 1614019))) (node (node (lf 40133852209157) (lf 118761350283414) (lf 3473717) (lf 40133852209157)) (node (lf 35736342732825) (lf 8634112179769926238370) (lf 16107233392) (lf 35736342732825)) (node (lf 62126769446953) (lf 69826572574823) (lf 589876) (lf 62126769446953)) (node (lf 99135754527527676485877828) (lf 14093889002892771967038) (lf 131955623329876) (lf 99135754527527676485877828))) (node (node (lf 1812127763) (lf 16846151899) (lf 3244363) (lf 1812127763)) (node (lf 29139809902627) (lf 1612349146718330918) (lf 16107044888) (lf 29139809902627)) (node (lf 1531963) (lf 132507192107217) (lf 125356808634426) (lf 1531963)) (node (lf 14832771277) (lf 17249067261) (lf 139654083887216) (lf 14832771277))) (node (node (lf 116558232961156) (lf 139103322218653) (lf 3285391) (lf 116558232961156)) (node (lf 10920940892388331929636) (lf 57731139051561) (lf 138548935098396) (lf 10920940892388331929636)) (node (lf 69823350956079) (lf 17248887001) (lf 589891) (lf 69823350956079)) (node (lf 62128917192777) (lf 3416479) (lf 62128917192777) (lf 62128917192777)))) (node (node (node (lf 4630618117) (lf 119311307415701) (lf 3391773) (lf 4630618117)) (node (lf 103914654638229) (lf 106390194929469984315408416) (lf 425991) (lf 103914654638229)) (node (lf 12819243183) (lf 132507057823949) (lf 13087637548) (lf 12819243183)) (node (lf 1613893) (lf 141304224653501) (lf 14228774996) (lf 1613893))) (node (node (lf 9887797121270329483268) (lf 53332287332425) (lf 3375425) (lf 9887797121270329483268)) (node (lf 53328528744465) (lf 128108474425541) (lf 327704) (lf 53328528744465)) (node (lf 1532083) (lf 140203907735787) (lf 15033172020) (lf 1532083)) (node (lf 12175328519692063703106) (lf 1153061708313116862) (lf 126458870415456) (lf 12175328519692063703106))) (node (node (lf 14161191059) (lf 53332555817045) (lf 3539285) (lf 14161191059)) (node (lf 29139809902597) (lf 131407277777095) (lf 10469408796) (lf 29139809902597)) (node (lf 138001528610971) (lf 2056419) (lf 139650460008506) (lf 138001528610971)) (node (lf 15906611405) (lf 17249067233) (lf 15906611405) (lf 15906611405))) (node (node (lf 1302679) (lf 139103053652125) (lf 3457393) (lf 1302679)) (node (lf 32438613270563) (lf 16175145189) (lf 12482723880) (lf 32438613270563)) (node (lf 12819325087) (lf 17181769944) (lf 15033983072) (lf 12819325087)) (node (lf 132505178579089) (lf 3178765) (lf 132505178579089) (lf 132505178579089)))) (node (node (node (lf 13221798021) (lf 972894631594852500) (lf 3408169) (lf 13221798021)) (node (lf 6375596055) (lf 9445746397716005126304) (lf 1597575) (lf 6375596055)) (node (lf 16040583343) (lf 132507057627309) (lf 125355869110316) (lf 16040583343)) (node (lf 117111747289221) (lf 1153060609606779068) (lf 16107823216) (lf 117111747289221))) (node (node (lf 1433745) (lf 15101272277) (lf 3506497) (lf 1433745)) (node (lf 88521290514576) (lf 128108474179749) (lf 524312) (lf 88521290514576)) (node (lf 12550824083) (lf 8855513644349823500462) (lf 16912449588) (lf 12550824083)) (node (lf 1794243) (lf 70927023841345) (lf 126459138850916) (lf 1794243))) (node (node (lf 29139004497941) (lf 123709890978005) (lf 3440993) (lf 29139004497941)) (node (lf 125905692565637) (lf 1071984270166769830) (lf 13087506460) (lf 125905692565637)) (node (lf 103916399599773) (lf 1728691) (lf 1695808) (lf 103916399599773)) (node (lf 909391) (lf 141304224686305) (lf 909391) (lf 909391))) (node (node (lf 1269787) (lf 15101321435) (lf 3252619) (lf 1269787)) (node (lf 129205167038635) (lf 15906726059) (lf 647208) (lf 129205167038635)) (node (lf 70922862583857) (lf 16980598971) (lf 16913031292) (lf 70922862583857)) (node (lf 14295916691) (lf 3211535) (lf 14295916691) (lf 14295916691))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1020e0c1c10025 0x10b205dc0bd0176 0x11fc22740bd8912 0x113e00081b707ce) (w 0x59a22ac48908a9 0x9c40e245d382f2 0xfcc22045d584c6 0x175e10082328883)) (q (w 0x41f3c3e907cd 0x1766240843a87d3 0x121a234c48d08d1 0x10e2243c4390912) (w 0xe402045db8912 0xf41f684048bbb 0x122420543ed888a 0x7ec1154405885a))) (q (q (w 0x10ce1f98432888b 0xd822efc48d086d 0x67416045e183fa 0xe822f1c38f038a) (w 0xa8c16e45e584ea 0xdec1be85e28bcf 0x4ec00945e386ae 0x7ec1b045e98186)) (q (w 0xb0400f85e90bd7 0x17a625085710586 0x94c24582790751 0x71421b805307ea) (w 0x740ce81890026 0x163410d821d065e 0xa9415382a30baa 0x16142b885e906b6)))) (q (q (q (w 0x10b40a040538942 0x10e402c83ef87de 0x3440fe8189043a 0xc8c1908519038a) (w 0x4bc0298395061e 0x178c26184fd0172 0x163c2c985890ab6 0xf3c1ee837106e6)) (q (w 0xdb42c5858707b6 0xee42c2857106d6 0xfd6057818880a7 0xd82029c0530a5d) (w 0x1234245442d86fe 0x96c05982908b0b 0x122e2ef848a8bc7 0x161423845df8756))) (q (q (w 0x8ba238c3450752 0xd9c29745e983f6 0x118a029c0530b22 0x17b621f846388ca) (w 0x8722f7c241043d 0x90410e45f184d6 0x17d613a839e8be7 0xdda2f8c2450be1)) (q (w 0x9b410e45f785ee 0x7ec0cb821e8bf3 0xffc242844c8bf7 0x116a2fec03d036e) (w 0xbcc1bb45ff8b0a 0x16a41eb85b28c03 0x151424d80128c07 0x129c2cb80408a8b))))) (q (q (q (q (w 0x15d62ba80128c0b 0x10e22edc5db082d 0xe72303c141017a 0x122421546098646) (w 0x182e18e839c8857 0x10ba20cc3f30831 0x284020460d87e2 0xdb42d540a1822e)) (q (w 0xde41cd411786d6 0x74c0e8839a8c1f 0xa8405180be8c23 0x122420b40a38536) (w 0x105e19182c2817f 0x14e2309c2a30581 0x45c29a861586d2 0xdb41b385b08c2f))) (q (q (w 0x186e1e783768c33 0xdec30ec37d0389 0x18860b1839e8c3f 0x188e13a81fb0439) (w 0xed2312c0fd02b9 0x18a61e986278506 0xe7a315c6070311 0x5d40ac462d879e)) (q (w 0x6de22681b682eb 0x56a07dc0fb02e9 0x104044c08902ee 0x944144417581f6) (w 0xc6c30e40a7814e 0x5de1d1839f061a 0x4ce09981f30699 0xeca128c48507c9)))) (q (q (q (w 0xa94160444d86ae 0x86a317c30b0c3b 0x804115463183fa 0xc341a8427f84fe) (w 0x92c0464633866e 0xe740e8861e811b 0x7bc0d9417782ee 0x3fc087424b85e2)) (q (w 0x1764206463582c2 0x104623284108c6f 0x1f2232c19d058d 0x18ee11d86398066) (w 0x18e231ec24306ed 0x66c10446398162 0x190612d863f846e 0xde4321c36d0a81))) (q (q (w 0x108c23c840e8c8b 0x4bc01980f300fa 0x2bc0c246478172 0x192e0f782968c93) (w 0x61c326c5d9088d 0x193e0f780b9036a 0x61c2ecc5d90841 0xf742de465181e6)) (q (w 0x195603086388ca7 0x3ca210c4810841 0xfc421146578bb2 0x196601d810e87e3) (w 0xd6415081cd0435 0x196e12083768543 0x10160a0840500f9 0xd6432ec2410435)))))) (q (q (q (q (q (w 0x19142d9837b0baa 0x17561bc85810b4e 0x171432fc36b0a81 0x187c2ea819d0cc3) (w 0x19142d985810b4e 0xffc01e45d586f2 0xfce1f9841287ff 0x1032209c36b0b89)) (q (w 0x8f431c440d8902 0x18e611e864a8c3f 0x622211c60d0845 0x87a306c07b0c6e) (w 0x11a420e466383f6 0x1996121822c883b 0xeb2333c33905b5 0x9e411643bd877a))) (q (q (w 0xd32335c0710cd3 0x5f4020466d83de 0x344283417d82f6 0x1134333466f81b6) (w 0x11bc201444d8672 0x11be195834a8807 0xeca333c33d0765 0x1702338c38705fa)) (q (w 0xcdc1d9467381b2 0xe1c07f81588ceb 0x19da33cc1370cef 0xed233dc13702be) (w 0x8aa124c249048e 0xf9c20a467d84f2 0x562043c0870002 0x3f40ac43e7870e)))) (q (q (q (w 0x28602480a0882b 0x221ac48d0869 0x94420343e587ca 0x100c01e42518002) (w 0x1236141829c8807 0x6aa053c1e5014d 0x65415741ab8322 0x6960c781a4855f)) (q (w 0xcfa144c1e50511 0xac07541e783ce 0x3ae0f081f88057 0x1ca0d1c18f0345) (w 0x9c0d440738046 0x7860ec81f48353 0x3ea074c02501d1 0xf4431940fb826e))) (q (q (w 0x7e6189863483eb 0xa82099c3cd0265 0x63c0bb42a184d2 0xcfe11b865482ef) (w 0x191a0bac13702e9 0xfac000463385e2 0xfae200803c8003 0xbea01ec3fd0079)) (q (w 0x11e422442fb88da 0x100623c847687fb 0x111a17dc48905f5 0x110c21344478902) (w 0xf6241803c884f 0xf921fcc48507f1 0x12140db43e5890a 0x106e23f841a836f))))) (q (q (q (q (w 0x4a000c4590001 0x63c0094195832a 0x6e60dc8012831f 0x4a0c9c1930025) (w 0x6fc00941918322 0x110e2b88012837f 0x4a224c5170025 0x1604009445989f6)) (q (w 0x11de2bc801288db 0x4a23cc4df0025 0x14b4009447f8af6 0x120e2ac80128903) (w 0x4a242c4c10025 0x15dc00944898afe 0x4e2be80128983 0x712007c00f0389))) (q (q (w 0x440e24007800e 0x71624f81c48023 0x6360ed818d0351 0x6420d4c1e30355) (w 0x128c0e24191805a 0x71625084428357 0x1162221c4950891 0x12cc23644498926)) (q (w 0x11b6255847688b3 0x11fa23bc49108f1 0x129c2ba4479895a 0x120624c848088ff) (w 0x1212241c49d0905 0x12c42444485891e 0x124625484c08913 0x5d2009c4af0025)))) (q (q (q (w 0x8f4319417582be 0x12560c782208927 0x13a224fc00f08fd 0x572250c4d501b2) (w 0x4f40df415d827a 0xa941b044a3827e 0x4fc33b800e894f 0x3f41f38010827f)) (q (w 0xcf415483028953 0x12ae1ac821c8607 0x3ca256c33d05b5 0xbd41bb44af81aa) (w 0x68a259c3db0963 0xa8c16282c303a6 0x4424f44c185e6 0xcc11e824a893f))) (q (q (w 0x4400784768497 0x44007854488ef 0xdec1be832709bf 0x60a27dc39f0746) (w 0x81c14b4517824e 0xbc40f7863b036a 0x2e4103c2390066 0x111c23182068a5b)) (q (w 0xdf41938006840f 0x15661cf83a306f6 0x6000842901f1 0x6d207cc55909f5) (w 0xd5c1d841b58c9a 0x4bc178864e8853 0x152407c44fb8066 0x3c003848281f3))))))) (q (q (q (q (q (q (w 0x1c24045598022 0xdf42b8c011001e 0xe8c1cf830d0636 0x3c23645758a66) (w 0xcc17880f288db 0xc405b807c8aef 0x137e00384de8af3 0x6ba2bdc32f0755)) (q (w 0xb0416d8197034e 0xd341a583050656 0x6be15183fd0802 0xa7a16dc32d036d) (w 0xbcc20b457d83d2 0x122c2bd44178546 0x15fe0b681830917 0x1606182832b0689))) (q (q (w 0x14b2319c36d0975 0x118c21d8447081a 0xbcc1614447887e 0x118c23d452d8546) (w 0x1dc144822a8c6b 0x11ec1f982068513 0x7bc1a5847d08ea 0x2e42238186840f)) (q (w 0x2bc2734475825e 0x14cc2b8447b8172 0x191e190830f0ae3 0xcfc20584550c7d) (w 0x18aa31fc06104b6 0x16141d7464f81a2 0xa241174655886e 0x19de31e854c8513)))) (q (q (q (w 0x156223bc00708ed 0x1c40a645598abe 0x15dc2c3455f81ca 0x16aa340c12f0cff) (w 0x5b43244417882e 0x127e003849e8c93 0x1a0e1bd830f0741 0x11c6173832f08e1)) (q (w 0xeb2212c4630849 0xcbc1d4417382e6 0x1a161b6853e8753 0x4bc05c84470311) (w 0x15ee0b6857a888f 0x1c008800f0891 0x1a1e19582dc8893 0xb6a224c5010891))) (q (q (w 0xb6e1a6834503da 0x1ca0b9c27d02e5 0xc8c1d0425184a2 0x7640ee8294868b) (w 0x64c0ca83608a03 0x1a2e19185c08d13 0x71e0e481c70411 0x726011802100f5)) (q (w 0x612346c2570521 0x7cc1ff468f8166 0x3ba16dc34d05b6 0x1452348c0e50196) (w 0x15c2349c129025e 0x147a34ac37b06fa 0x1a2a34bc521062a 0xc5429c468b863a))))) (q (q (q (q (w 0x1c23646998a7a 0x17042cd831b0022 0x1c007801288db 0xc54190859f0022) (w 0xe6a236c46d0027 0x165c24f459b862a 0x167e0978182893f 0x2e40c2469b82da)) (q (w 0x1a7e13c83ac8d3b 0x44003800f0911 0x157c07845a38b46 0x1a8606580f28abf) (w 0xb72074c0e901e1 0x30407846918d22 0x157c03d40c181e6 0xfae05a83ea8abf))) (q (q (w 0x2d609680b50311 0x60a19ac3350755 0xec2351c12302de 0x242352c3370702) (w 0xfd2040c0810156 0x90c24640ab825e 0x2bc31d43f587ae 0x103422f448d80c2)) (q (w 0x1aa614184448d4f 0x1aae09c813b031d 0x874356c01d0349 0xfb40c646af8436) (w 0x39e16782cd01ce 0x27401b83f907fd 0x2aa04ec0910126 0x636246840d0876)))) (q (q (q (w 0x4021f6c3c50d39 0x4f420a40c7818e 0x31e08c80c68203 0x10f208cc2410889) (w 0x9c426f43f98802 0x1a762ea859a882b 0x137a32bc6570311 0x1ac62a4830f0642)) (q (w 0x17ba359c36f0735 0xb742a846b583f6 0xd2c072832b065e 0x10f4210840101de) (w 0xbc409781890876 0x2cc27b854d03de 0xf6c2a185570aa6 0x15541bb83b9079e))) (q (q (w 0x3be065854d06ce 0x150c2a9849309ed 0x12f41cd805f07b6 0x151c26c80ef0426) (w 0xd9c2aa837b0d62 0x67426f82a50a4e 0xafc065854d0a92 0x3bc13a85f281df)) (q (w 0xd9c2aa85f10d6a 0x1acc10e40ef8a4e 0x118c33e82928d67 0x4bc0598189087e) (w 0x150c2a681ef079a 0x84c13a867d89b2 0x154c27b86b304aa 0xb0c29682f70352)))))) (q (q (q (q (q (w 0x151c24d85f101de 0xd9c2aa837b0d62 0x67426f82a50a4e 0x3be0fd85490d6a) (w 0x3bc0fe82630be5 0x3be29383670aaa 0x1ace2a7836b0a4d 0x4bc2bb40ef81de)) (q (w 0xff61fe84608d6b 0x60227dc23d09f5 0xf3c1d946b78876 0xcbc2ab86450d73) (w 0x11d410381690656 0xb9c09783cd0172 0x1aee1ab82c0840f 0x5de18a839d02ee))) (q (q (w 0x1af62a5836d0a4d 0x98c20a40ef81de 0x14411744158a92 0x86c0d4801d032a) (w 0xa8c153835b0936 0x1afe152841501de 0xdec358846509bd 0x149a232c54906fa)) (q (w 0xf74360c55506ce 0x1b0e11e854d0c7a 0x149c1ed83670aa9 0x1b0c2a346c586ee) (w 0x1bc12086c48d87 0x1be002800d01de 0x153c2a881af081d 0x7bc10382f10c76)))) (q (q (q (w 0x151c1e680b906d2 0x18f4120854d0a96 0x4bc077805906ee 0xe9c14a420789ee) (w 0x10ec22f834b030e 0x1f4207840d0802 0x4bc01981ef05e2 0x155c2a383a78172)) (q (w 0xee41ee83cf0a9a 0x3bc02c8543040e 0x1bc2a986c309ee 0x1052037c4bd0d82) (w 0x81e1ce83a306f6 0x117e03782f70d65 0xc3c2328415073d 0x150a15ec207057a))) (q (q (w 0x150e2a684938926 0x86c0688245097a 0x1ac419181fd0a26 0x3bc02c83990576) (w 0xdac2a7854709ee 0x19722a8c06f0a4e 0xe6c1ac8465057e 0xb1c0618360857f)) (q (w 0xafc10782190726 0x153c15382bd0aa2 0x1bc077852706d6 0x30e35e845f0aa6) (w 0x1be061837100dd 0x1b02061c2790231 0x6c164406f80de 0x85c35f42198342))))) (q (q (q (q (w 0x155407782c30592 0x149c1b5854f06ce 0x104430f8676857b 0xaf406581410862) (w 0x8642a2806909b2 0x153c1ed82f7062a 0x149c1b3836b0aaa 0x13dc03780ef00b2)) (q (w 0xdc62a384bd0d7a 0x6741be837b09bd 0x15542a482c106c2 0x151402a805706ce) (w 0x152c1b5854f0432 0x15e077806f06da 0x9142a684930a8d 0xaf406580570d7e))) (q (q (w 0x12f427b80ef00b2 0xd9c2aa83710aa6 0xdac2a7836d0a96 0x90435f40578a4e) (w 0xdb42a583670aaa 0xb1210cc36b0a9e 0x1542a281a10036 0x7f41be821906c2)) (q (w 0x1bc07780570d62 0xdb42a583670aaa 0x15e293836b0a9e 0x8662bb83ef083d) (w 0x154c07780590252 0x151c27b84bd06e2 0xf742a142bd8a4e 0x12f427b80ef00b2)))) (q (q (q (w 0xd9c2aa83710aa6 0x19f21c9c5270a8e 0x954107826b042a 0xe4c10382bf02ca) (w 0x3bc15e85130646 0x15541b8855309ee 0x151c1b6854b06ce 0x15c179849b0352)) (q (w 0x81e293836b0a9e 0x8442a2805506c1 0x144c19182c7003a 0x81c06580d108ca) (w 0x155403784f701de 0x153c1b6854b06ce 0x86a02ac52706d6 0xadc20a839b06de))) (q (q (w 0xd5c1ad82b5054a 0x152c2a7805700aa 0xd9c1b6836b0aaa 0xf7431e40558a4e) (w 0x40c071810a80af 0x59c01f8049001a 0xfe04b80a300da 0x79a024c4230aed)) (q (w 0x2e40c3406f823e 0x38e22081888147 0x3e428940ef88fa 0x7bc178834a81f3) (w 0x42e2f681868207 0xecc13c8169052a 0x7c0d1411f8762 0x68e02f861e803f)))))))) (q (q (q (q (q (q (q (w 0xb020f3c1fb0435 0xc3c296801f803e 0xa52103c2a3037a 0x846231811904f2) (w 0x119a10ac5ed0529 0x7bc14a40e381c6 0xafe12a821a857b 0xdbe0c2863700f5)) (q (w 0x17f21b8c5850779 0xd2a196c333065a 0xf92198c2e70662 0x18f2032c05d00ca) (w 0x17fc148433387c2 0x1a9c03d4393875a 0xd34200840e877b 0x4c605b813100f6))) (q (q (w 0xe821f2c1fb0be5 0xb3a208c2770636 0x8aa088c1130222 0x47406441138506) (w 0xe242d140c98236 0x8f403e411b86fe 0xf0c2bf411d8066 0x8fc13586ae859f)) (q (w 0x138c23b441583f6 0x10c609c81908847 0xed222fc48d0a5d 0x1f2232c2810706) (w 0x472017c063005e 0xd8c29c40638172 0x15aa23bc36708cf 0x146a249c56907b6)))) (q (q (q (w 0x149224dc5610256 0x16ba26cc523079e 0xd8226fc5b107b6 0x7440d243018602) (w 0xeca271c21f043a 0x131a27bc38502f2 0x91c35745138482 0x150e08c82890376)) (q (w 0x87400e80510329 0x91c14441958436 0x151e21d81868a8b 0x169c008800f08b1) (w 0x97c13480108a93 0xe361e3838c8a97 0x15222a6c3db0c15 0x6a22a4c5a7000e))) (q (q (w 0xe1c08d41a9805a 0xaa615484ac8237 0x1a5a181c3810605 0xc3c00944ad8d16) (w 0x153e1e1857a8027 0x12a2092c1250661 0xf0c34d4331827a 0x111e1e684468953)) (q (w 0x65223ac3cd08e9 0xf3427d419586b6 0xe9e1e683a689f7 0x4c2196c1df0659) (w 0xf0416d413183e6 0xf060fd85f085b7 0x4c21d3c23d074d 0x98c1cd41318062))))) (q (q (q (q (w 0xdac2e145518baa 0x12be17784ae8aa7 0x168a2abc4210d6d 0x10da185c3170616) (w 0x1ca1b8c3ed06e2 0xe72201c4030812 0xbfc1f34409861a 0xe24045815a85ff)) (q (w 0x5761c3815c87cf 0x1ea2bdc3810ce9 0xfa2018c0b70062 0x1cc018407b81ee) (w 0x1ce02c83e48063 0x2de1378645073d 0x22c1c484a30c49 0x75c1cf40f782be))) (q (q (w 0xf3c1bc81d7873a 0x17c057862a87d3 0x14a41b3856a8947 0x1704177858e8aff) (w 0xbb4178858a8b4f 0x154c29f45a78b4e 0x86c0ce85c388ee 0x404198837f04e6)) (q (w 0x2c00280f702be 0x2640ab83608663 0x196408680c50142 0x6940e981d103aa) (w 0x57c09e800b000a 0x574008409981fa 0x26410d8273012a 0x1407b815f09c6)))) (q (q (q (w 0x25619880fd0016 0xb1c13983110021 0x26615380dd0436 0x57408780a50bb9) (w 0x2640ce80110622 0x25406e82a70192 0x3dc0af813d0662 0x25607e800b000a)) (q (w 0x5d204cc3250021 0xec01c8011070e 0xee005800501ee 0x141a04cc3110131) (w 0x2861a085a705d6 0x2560fd82410129 0x14f4297857709e9 0x7bc2c940a58976))) (q (q (w 0x14f409784f48193 0x37404c810e821b 0x3761bf85f48133 0x14f2087c3670a81) (w 0x185a0abc50b0ce6 0x25400280f70132 0x57c07e800b0076 0x2661b485ae8077)) (q (w 0x3de1e483bb0ad9 0x167a04cc0990b81 0xefc2b440fd8bbe 0xdda07bc0f70b9e) (w 0xd6c119415d848a 0x49c068810682eb 0x74608c8596820f 0x742119c0d10281)))))) (q (q (q (q (q (w 0x14cc0f181e506da 0x78e1fc834a83a3 0x3f20f2c0d10945 0x38c15e40fd865e) (w 0x61a192c0b9025e 0x5b40c241e383c6 0x98c13884228663 0x9942d1435b84ea)) (q (w 0x9962d884ef04e6 0xe821ddc2410c45 0xd142d543c986fe 0xf942d644238a36) (w 0xcce17b833289c7 0x13be11c823b0b11 0x86c10e86110d59 0x86c00e821c8a67))) (q (q (w 0x3760b180dc803b 0x806100837d04a5 0x19e409f80070d11 0x67c111413f83a2) (w 0x74405d406b80d6 0x1060e880408177 0x420bec1d102f9 0x744007401183a2)) (q (w 0x1e0e88006801f 0x2520bbc1d102ed 0x7442a5409583a2 0xee0e8803a833f) (w 0x7410d83270349 0x7460b282750742 0x88c129c2bb0735 0x152e12a82928447)))) (q (q (q (w 0x165e1bc81650be9 0xb7a2eec0d90d69 0x11362268339028e 0x6122efc1490bd1) (w 0x1a2210ac0b9042a 0xa9400781ab000e 0xb2416080c506ba 0xb942c640c58426)) (q (w 0xb8c28442e585de 0x14ca171c2e509fa 0x9c42ac42e584d6 0x17c60a4823086bb) (w 0xde42f9c1650c11 0x17d62d8851b09ca 0x8c41ac81490c4d 0x6222ffc2830456))) (q (q (w 0x4ac304c0b9079a 0x175e14285d68c17 0x187e2d983cf0b61 0x18961e783d70b75) (w 0x189631286530ba1 0x127a31dc3cd0c95 0x9bc272464b84ce 0xcec02046538b52)) (q (w 0x5f41da83b3050e 0xa4016822e8083 0x19661218112850f 0x1732339c3d10b35) (w 0x1b21ecc3d307b2 0xe7c14e8051012e 0x9ac1e0822d003a 0xde414181fb047e))))) (q (q (q (q (w 0x9cc035409787a6 0x9c4190860e80d7 0x3c008818e84e7 0x6760d0819d0356) (w 0x1242070c01101c1 0x19d600780070022 0x19de11f819d03cd 0x1c00781910889)) (q (w 0x646134823f033e 0x56a0cfc13b0861 0xd6c132443182c6 0x4dc0a64265840a) (w 0x9c433a435b82f2 0x19f61e8839e8ceb 0xb1a345c381094d 0x97c0c84697861e))) (q (q (w 0xde41e983b08323 0x1ab614283b48d37 0x742357c19d0c25 0x4bc08141d183f6) (w 0xf5c0d485fe8d63 0xe0c0ce45ff8486 0xd4402683528d67 0x1ae61bc86b88d6f)) (q (w 0x121235ec1610739 0x37c16346bf801e 0xe0433340df8342 0x4fe0d5813e8ccf) (w 0x1afe00380110d7d 0x15c2327c1270c9d 0xdfc35e46c18636 0x12560c984948d7b)))) (q (q (q (w 0xd72346c27b0d19 0x4bc167435d84c6 0x1b160b085108d87 0xb4a363c1ef0b0d) (w 0x12ac11142d3883a 0x1af220ec2750447 0x9dc34a44ab8646 0x6600c81a48d2b)) (q (w 0xaf20d2c2f702ed 0x19d2085c12f0216 0xf6c0d2467584c6 0x99c1868570834b) (w 0xf6c208839f073a 0x1b260b285108823 0x14bc17982f1035d 0x1a542ba46cb8a76))) (q (q (w 0x14f41ed854d0aeb 0x127a34ac6c90a22 0x75c1ce8267061a 0xf6c2fb46cd873e) (w 0xcbc32a81868d9f 0x11a40734655825e 0x78c21b81ef03e6 0x4bc13e83c5030e)) (q (w 0x18d431d46d1865e 0x18d609782370206 0x1a3a369c2370c75 0x10b2245c3c50916) (w 0x1a3c26b413d827a 0x1b5e0e983288dab 0x56403580ff000d 0xd640fe81ff0326))))))) (q (q (q (q (q (q (w 0x1ae04a815f06be 0xf940d485450231 0x77c0ee83ae812b 0x57e152869681ff) (w 0x9dc0ffc3270741 0x17f419682fa86bf 0x9dc13386be85f7 0xf9613e832c875f)) (q (w 0x19ec218808b027d 0xdfc1af803b026e 0x10840688680827f 0x146c2d4860b0876) (w 0xdb426385458a06 0x19ee17386d08bfb 0x3640fc864b0845 0x1a041bf81050196))) (q (q (w 0x3ec04486050072 0xdfc1af8503026e 0xfb421d84210bfa 0xe61b684c70b52) (w 0xcc421d84210d01 0x2262d480b9078a 0x3ee06580d9082d 0x16142a785ad0112)) (q (w 0x2e41e28331086e 0x154044c5030b52 0x17f41b684c70072 0x5b409f80548073) (w 0xe62fe803902d2 0x7e628d864f0a05 0x139420bc05f0172 0x19ec32a454f878a)))) (q (q (q (w 0x165425280fb0b5a 0x5042a78503078a 0x2e43478439017a 0x3ee272805f078a) (w 0x36404882550845 0x4bc21c84a3017e 0x414281805f0156 0x4dc0ad807f082e)) (q (w 0x2e41bf80fb02d2 0x13942d483c5098e 0x1c12a820081f7 0x81c190823d0c76) (w 0x32c29685870982 0xeb40a0807f04f2 0x161405e846302a6 0x10fc2d682f3086a))) (q (q (w 0x122c30b84370872 0x3ec02a816d0d1e 0x2e401c84e500be 0xdb42d483c5098e) (w 0x128c06885028073 0x58c28d849b09ca 0x151207dc3c502c2 0x59a100c4c702ca)) (q (w 0x3ec02a82010112 0xdb42d484c70072 0xdfc0b186cc8073 0x2e42a681f88113) (w 0x139402f837f078a 0x5840fc40fb8112 0x224272805f01f6 0x3ee2d483c50172))))) (q (q (q (q (w 0x9540e686bb0b35 0x7a4026829701d6 0xddc1a88353046a 0xcac08b82f7062a) (w 0x10fc2c284630756 0x1540b68331086e 0xe426f85af01f6 0x131c2d480b9078a)) (q (w 0xe630c838b06da 0x1361d583e50759 0x1582075c37f0c41 0xe601c80fb86da) (w 0x12ea08bc3210741 0x15d420841f98072 0x11d4297420187b6 0x109436942078a7a))) (q (q (w 0x14f4086852f014a 0x7e429b80b906a3 0x11ca1a9c0390402 0xbb409882db05f6) (w 0x191c0a6853900e2 0x56404580f5018e 0x4dc18282ff0862 0x1541bf813f0792)) (q (w 0x5a40b6817102de 0x95412c8257040e 0x804086853d06a6 0xf14298852b092e) (w 0x7e401c85370472 0x14e431f852e818f 0x135c12d8351034a 0xe429b80b9018e)))) (q (q (q (w 0x179c29d40c783f2 0xb84174853901ca 0xcc07984af01da 0x10841d5832b0a5e) (w 0x145c21b843b0b0a 0x1b2402a812702da 0x272076c3c502c6 0x2d400b81cb024e)) (q (w 0x8240c481850d46 0x2fc22a843b0126 0x276030840b081a 0x3b426b825b08be) (w 0x8e41e28531092e 0x111c29740b58172 0x14dc05a80c681db 0x14ba05ac1f90072))) (q (q (w 0x2d427a40c78c76 0xcd401e40b58072 0x7842298451036e 0x3e2026c1ad009a) (w 0x24207cc39f06fe 0x132098c1890bb6 0x1f410481c70316 0x103411c81c901fe)) (q (w 0x10e421d858508aa 0x8e414b868d086e 0xf1413e8392809b 0x4b4206854681ff) (w 0x132096c0b90af2 0x2e411c83c501fe 0x45a026c43f08c6 0x1d411640ff84ee)))))) (q (q (q (q (q (w 0xd9429f41178406 0x62e17b853882b3 0x5620d6c0230805 0x2d61028039016a) (w 0x1b2a018c03107fd 0x7bc31a8461065e 0x6de1e2852f0da6 0x14f403083a70a5d)) (q (w 0x144409f854d09ae 0x5a40b6852706fe 0x18412d8130838f 0x9540db41c98172) (w 0x135c04586470792 0x14e40d2853d0392 0x1fc0e3812701aa 0x8e405c83c502b6))) (q (q (w 0x149c09b837f02d2 0x13c0d6407f82da 0x4c42bc8079009f 0x18412d809d024e) (w 0x58c0b084d70a22 0x14c424b83c500fe 0x5c40b782390172 0x12ec27a816d0a4e)) (q (w 0x1b54096804c80ff 0xf14047806104b6 0x804103404d8472 0x2d403f804d09ae) (w 0xe41b2853f0976 0x454018408b840a 0x194043840702aa 0x14ba018c23900ba)))) (q (q (q (w 0x5cc3468031023a 0x161420684630756 0x10dc21d843f086a 0x34c06683ed00aa) (w 0x135c04586c902c6 0x14ac24b83c5009a 0x12ec11c80b90a62 0x2d41b2853f00fe)) (q (w 0xe427a82050072 0xe429b4031840a 0x1732018c031040a 0x3c2026c3bf0786) (w 0x9c010802505a6 0x1761b384f48043 0x130a032c3650d09 0x1a44296407f85e2))) (q (q (w 0x14ba043c2f30546 0x160416e408b85e2 0x304074408f8a5a 0x2b605683ea813b) (w 0x3aa05ac2610ae1 0x34e26b80cd84de 0x3e40eb83130169 0x14440a7837f0d7a)) (q (w 0x3a61218600816b 0x3e624686370c91 0x15208ac2050c2d 0xf74167818d01a6) (w 0x14f4086853b0786 0x454297833301d2 0x18cc018806507ba 0xdb427a403186da))))) (q (q (q (q (w 0x1b1405a40318062 0x34e18e86bc816b 0x1e6057806100f1 0xc2a00cc1d50031) (w 0x9ac33a4115862a 0x4c60148194825b 0xd7a0aac3790cf9 0xf34358417182ca)) (q (w 0x22606e808882e7 0xc9209fc163027d 0x1a220c6c23d079a 0x2b20cac0070022) (w 0x2762af809d0836 0x13d2056c3dd0169 0x26c02740b588be 0x9c01282d0809f))) (q (q (w 0x9e1f386be804b 0x132a04dc0310a25 0xf842fb41a586d6 0x91c1538130835b) (w 0xa24127814506c2 0x6de0fd84450bd2 0xd9c25d41c78352 0x7562f086be8393)) (q (w 0xe6c15a8321061e 0x1b0c25e813706fe 0x6b417984cf099a 0xf741358377034a) (w 0x130a0f0c031098e 0x3fc01341f98206 0x12d4013c1630d06 0x167c0c481690166)))) (q (q (q (w 0xdfc0fc847d0882 0xcbc36184bd026e 0x75207fc3c5025e 0xe3c190830f0286) (w 0x7e4195808705ba 0x10ec21082a305e6 0x1fe03f843d0802 0x1b3c267812f0312)) (q (w 0xdfc01341438c02 0x167c25e8169026e 0x2cc25a807f0952 0x3fc26686010286) (w 0x4bc0f084c9078a 0xc426386cf099e 0x21c2664027834a 0x5cc178832b065e))) (q (q (w 0x10f421084010986 0xc3c05981890876 0x98c13a86bf096a 0x133c097802704e2) (w 0x13241e281a50d9e 0x134401884c703c2 0x12dc25d809b0392 0x1fe1f084b0804f)) (q (w 0x9ac043c1fb0a65 0x3fe0ce821a8137 0x50e1ac83870712 0x150a0e4c0310a69) (w 0x1fa0eac24103f6 0x19ac1b7407f848a 0x1a40c741e186e2 0x17e4034c21b003a))))))))) (q (q (q (q (q (q (q (q (w 0xff40d941f984da 0x19340514201852a 0x7e2101c12f0496 0xefc0f0403b8076) (w 0x49c32b41e18172 0x81e233853e83f3 0x2bc02f86070309 0xee035803a8497)) (q (w 0x81a035c31f06a9 0x1a410e420786ce 0x81e103855280d3 0x2ac2c385d90aed) (w 0x722127c031025e 0xe40e4425786ce 0xc24061847084b3 0x30c1d44261877e))) (q (q (w 0x135c05584370b0a 0x14ec13085110076 0x126412283bf0352 0x50c13485708077) (w 0x3f2130c3870712 0xefc29d803b02d2 0xec15185ea8077 0x13d429e810d04c2)) (q (w 0x9c12281ad026e 0x23a01dc2570b86 0x23e07880cb01ca 0xa8c2108401014a) (w 0x14ec21d843d05e6 0xcc36182f10306 0x14bc27a853d021a 0xefc2e18027035a)))) (q (q (q (w 0x1540b68257048a 0x23c35a403b8076 0xa8c179803305e2 0x129c33b408f825e) (w 0x50c052c1fb04fe 0x50c14c819081cb 0x18040fd8361070e 0xd9c01d40f18546)) (q (w 0x3f612082568077 0x741b082a7031d 0x144123838903ce 0x2542f481190512) (w 0x7ec14381370352 0xc6400d80e0812b 0x184c10f82c5062e 0xf8c1c38389033a))) (q (q (w 0xbcc151860106c2 0xe9409b81fb012a 0x14dc01981e081c3 0xd9c0b684f50a5e) (w 0x8f429b414383f6 0x50c1b381e18a5e 0x9c07e80e100aa 0xee01d82570b86)) (q (w 0x10f42108401011d 0x60c2e4808f8876 0x386097816d0d86 0x9a42d1811b094d) (w 0x3960fd827f01ca 0x4dc07280f10351 0x1342e680e100aa 0x16442e18027035a))))) (q (q (q (q (w 0xec01885b1048a 0x252026c03b0a1a 0xe9401885b10482 0xe2408a86ae81c3) (w 0xddc1b083e3070e 0xc42d8824103f6 0x4dc07082f30546 0x7ec33440e1874a)) (q (w 0x14fc01c83ad0482 0xdbc21b80710b0a 0x8f41e280b9030a 0x5b42c880330b76) (w 0x9c28680e100aa 0xee01d804d0b86 0x135a026c0d503f1 0xf7402680cd015e))) (q (q (w 0x14e429b82ef0066 0xcc02640d589ea 0x38627a853905de 0x141c27481270945) (w 0x382072c36b0cde 0x138206ac0d50172 0x5842a640f18946 0x93c02680990a36)) (q (w 0xb8406c8033015e 0x15c2d5850309ca 0xe401883dd019a 0x78207ec37f0392) (w 0x1034210809d015a 0x43416580ab0876 0x19e415784d70a7a 0x10b4080813f0a9a)))) (q (q (q (w 0xcc17785110d8a 0x14c424b80d5026e 0x2761bf84f50a72 0x2b609e82ad0dad) (w 0x1a41d081e707b6 0x39413a80dd02c6 0x7ec143837f020a 0x17c03140d58482)) (q (w 0x364250840d0b6a 0x11ec0c486570876 0xf7417240dd8066 0x28409780dc81cb) (w 0x1dc04681308143 0xb64053814d022e 0x404216815b0352 0x13cc09b81d502c2))) (q (q (w 0xdfc12081fb01ca 0x2361b585c080ef 0xb540d440a787b6 0xddc09b81d5085a) (w 0xdfc12081fb01ca 0x1dc05080a681bb 0xdfc12081fb01ca 0x2b40f3407781ba)) (q (w 0x7440b180690742 0x7ec143837f04ea 0x27406a807680d3 0x3741ed806903f6) (w 0x5a407e8241074a 0x17c1f7407782de 0x33407984e5083e 0x16a406c82ef0066)))))) (q (q (q (q (q (w 0xc429a85ab0a06 0xee41e2817f01ba 0x3c203bc3a500ee 0xf6c2c78069025e) (w 0x161c12080dd0772 0x14bc2c580d90062 0x1a61d2807709fa 0xf0c057805f0c9d)) (q (w 0x12ac2d784e50a36 0xe41ee8333019a 0x1de01885030a6a 0x6a404a826b0149) (w 0xdfc09b842d0546 0x1dc04ac1fb0482 0x5b402a8069074a 0x26a034c0270076))) (q (q (w 0x26e1ee824506fe 0x2761e283c30b71 0x12ba052c05f0809 0x14f2053c1270aae) (w 0x1a5426b40ad811a 0x35601c8534819b 0x1012070c0e10199 0x1b0c2d640e581a2)) (q (w 0x40612281ac81e7 0xd641bd837d01fd 0x456109861c81ff 0x26208bc0310b0d) (w 0x37408b80fd0786 0xe8a06ec3dd074a 0x74c00c81cd007e 0x7410d81bd0542)))) (q (q (q (w 0xf0420a826b0a66 0x37430b801983f6 0xec01383dd0486 0x9ec099832c807f) (w 0x664159840104fa 0x10f4328810b03c6 0x2e411e81ef09f6 0x12942b985a90146)) (q (w 0xcc018812f0b56 0x2742d381170132 0x28605085368133 0x80c15e81a70185) (w 0x10fc23180a1047a 0x28623d812f030e 0xe9c29b836b0b69 0x904050862300b2))) (q (q (w 0x14bc1b5858a8143 0x27405680990142 0x9c034803b007e 0x185c04d8018807f) (w 0xec01f83db0486 0x16d41b485a88033 0x2641e280fc8133 0xdb4070409b822e)) (q (w 0x26c02a80d501f2 0x45c04c80b9078a 0xfc1a0803b004e 0x6a40ea40998032) (w 0x6404c82410966 0x6601d83a5007e 0x13d401fc36b0a0d 0x3cc2d740198032))))) (q (q (q (q (w 0x9641ee80e90062 0x26419982588133 0xec013807700aa 0x3fc12940778032) (w 0xf7402b826b03ce 0x23c25440578482 0x161434f822c811f 0xcc41b7843700e2)) (q (w 0x23c2dc80b9047a 0x14c367809d0066 0x6dc02a81a90c02 0x9040fd8057012a) (w 0xec01383a500ee 0x1a1a029c01900d2 0x161411683ab0296 0xbcc151843704f2))) (q (q (w 0x1540d48331042a 0x8f40f78095036e 0x141404e850b0172 0x9040fd80570d9e) (w 0x14c27e80310a06 0xec01383a50032 0xcc053401980d2 0x7e00f82c2804f)) (q (w 0x1aa018c3d70c4d 0x155201dc1f7026a 0x189a029c379070a 0xb22034c05307b2) (w 0x14e41f882f70d42 0x49c19f863f081e 0x18440b186c509ae 0x15c417483e90636)))) (q (q (q (w 0xcdc27a80330a76 0x14dc29782850672 0xf541da83b30a7e 0xd94029816900aa) (w 0x5a41b280690a7a 0xe74338857080d3 0x178a035c3cf07d2 0x1b1426b860b0bda)) (q (w 0x9e4142806b02c6 0x14dc1e683cf076a 0x5a41b2853f0c52 0x1a41b280530a4e) (w 0x1ae01885ba80d3 0x8e403586290a6d 0xd940b4805300d2 0x1a6007819480a7))) (q (q (w 0xea035c6a70521 0x135c0b3863f0316 0x183c29784f504ee 0x15c418d83d107d2) (w 0xed41d98285066e 0x53c29e83d10082 0x191431485370932 0x13d203bc1690032)) (q (w 0x14dc03b808f81da 0x564322862900a6 0x2da029c1690032 0x6ac034407787a6) (w 0x75c1ce82fd00d3 0x2561d9839f0492 0x26618d82770c1d 0x1992029c36d00a5))))))) (q (q (q (q (q (q (w 0xc84309409b8506 0x10c027409d8c22 0x106403c80910126 0x1f403080af07e6) (w 0x190a021c06107e6 0x10a2027c01900a6 0xce416f82dd044e 0x14e1ea84b105ea)) (q (w 0x8c41ac81490061 0xc612182830cb2 0x170203ec2f50899 0x246009846d061a) (w 0xcec1a780bb053d 0xc342b882810d36 0x9bc30784990132 0x2ec2be83468143))) (q (q (w 0x119434d817b0656 0x1852051c26f0502 0x13d404580a30c8e 0xc1424c843d0802) (w 0x14f4095826f0c1e 0x6403b86c90142 0x60405483f48117 0x4ac137804f0116)) (q (w 0x1dc36480a10a7a 0x1de26b80650032 0x22e1a4832b023d 0x183c34c80270a5d) (w 0x14e2050c4f5009e 0x7d429782f7004e 0x1a9413c828f03d2 0x28412a82670ae2)))) (q (q (q (w 0x49c0c0843f08c6 0x14f404c80cd09ea 0x2e426b8065009e 0x23c03b85370472) (w 0x1941e780770a6e 0x18dc246402786da 0x20401e40778302 0x4bc03b403d80aa)) (q (w 0x18f416b869a80ef 0x2bc02780768103 0xc4141808080ef 0xc61eb85ff00ca) (w 0x10e088804308ad 0x162428280770b71 0x1de1b6853680cb 0xbdc28380430c81))) (q (q (w 0x96c03080af05c2 0x9e40ba408189fe 0x7a40e7828f003e 0x23e34e831506aa) (w 0x141c32082e30085 0x13fc2848081011e 0x1840578205091a 0x48412d81a90032)) (q (w 0x1e4038845d08d6 0xdb429740438816 0x12ac01e40438086 0xdc29c851107ee) (w 0x72c0cd81270246 0x14bc27a8045002e 0x24c10484970a62 0x10c05f845506da))))) (q (q (q (q (w 0x5e12d8061015e 0x10ec1b6840d0169 0xd9434280170302 0x13c1ea84ef00ee) (w 0x5e0188027015e 0x5c0188065004d 0x118c063853c806f 0x43201ec43f06da)) (q (w 0x13c01e818106da 0xf612d8239015e 0x5e0138017006e 0xce41138147076d) (w 0xf5403e84b100a6 0xdc01e8064806f 0x5e0188027002e 0x190a013c3f90305))) (q (q (w 0x1aa200bc019002e 0xde43394031847e 0x10e200808a807b 0x1161ea82410bed) (w 0x86a027c05d0a19 0x14e122815d0576 0x7bc11e80430879 0x141405c83cd0c16)) (q (w 0x4ac0fe84fd00a6 0x9cc187850b0892 0x5c28183a50d3a 0xde41e7839b060a) (w 0x13cc27a8275007e 0x10e00b804f0a06 0xc2430584870719 0xf42a880c480a7)))) (q (q (q (w 0x9cc1bc83a5062a 0x8f4237811e807b 0x14a030c3cd03de 0x5c281405384ba) (w 0x112419b86b880cb 0x17a413882630292 0xdc2fb81a90a66 0xde1bc81fb0482)) (q (w 0x10f4200806109f9 0xdc285812b0c16 0x14341bc80970a0a 0x13cc17080af00ba) (w 0x10c120837709aa 0x14c285403780ca 0x1354279850d0a0a 0xdc1e783d707aa))) (q (q (w 0xf542fb40378086 0x17a40a284a68087 0x9cc2a881a90892 0xde41d283230c02) (w 0xfc1e781fb0482 0x13c00b850309ea 0x1acc1b0403f806e 0x1452027c2210d16)) (q (w 0x8fc0f340538032 0x19612081e680bb 0x1e60dd81c30651 0x14a203ec3630ad5) (w 0xc3c2ac408186d6 0xe7c1ce81d704c6 0x23e1b385288117 0x124a049c36b0ac9)))))) (q (q (q (q (q (w 0x9d426d408f811e 0x286033805f0ac2 0x642d9801709a5 0x176135805c8147) (w 0xc842ac81fd0cb9 0x1012053c399061e 0x32c05884f90066 0xd7413a815f09b6)) (q (w 0x8f4053839b0142 0x22c2ad805d0ac6 0x286140869a80bb 0x1192053c0b30311) (w 0x182037c0a100de 0xe42b640618172 0x23e04783768073 0x14a4047824101f5))) (q (q (w 0x13c15c860e811f 0xf3c10b82130416 0xd84106860e809f 0x13c30d82b70576) (w 0x127402e81a10d56 0x13e1e784bf06f2 0xf617b803d0bed 0x17612082430071)) (q (w 0x23a050c33709ed 0xdac2b2856905ee 0xe4407f408f8a52 0x18040e340a987c6) (w 0x2a604783410152 0x740d083950581 0x2a41f18361033e 0x180415182f3036e)))) (q (q (q (w 0x23c1a080810aca 0x71c040c24103f6 0x71a02bc61b00ae 0x14a2054c05705e6) (w 0x18c42ac404f809e 0x2b618782bb0732 0x2b2027c04f0151 0x3fc1cd808b0642)) (q (w 0x15c027826b07ba 0x15e1d2805c809f 0x86a02ec03f0a1d 0x1c007818f0326) (w 0x642045c1ab0022 0xa0c31381e70702 0xc041d940a987ae 0xde431640ad8702))) (q (q (w 0x6401f85ca816b 0x2ee1e8860e816f 0x2fe2d680170999 0xf4061c3670b91) (w 0xf5429d836b0b7e 0x2fe05f80190b96 0x29611e80330149 0x14ea05fc0bf0acd)) (q (w 0x18dc03140c586ce 0x171c2b380b70156 0x4bc30440b7817e 0x33609c8360818f) (w 0x14423c80d5854e 0x16fc07f81a9045e 0x741b3836b0b92 0x14629d824103f6))))) (q (q (q (q (w 0x159a06ec3cd0acd 0x16b4070c4cd002e 0x4bc053405180a2 0x3b60b285e481d3) (w 0x38e1e680e30c75 0x14602880e109c5 0x13ac02f80b70b19 0x159c00b85ad04ea)) (q (w 0x1722028c0510a76 0x171c06e8051018a 0x172a028c4cd017e 0x5c00c85ad012e) (w 0x133402885b70ace 0x1ba028c53b0186 0x64241406f8386 0xa412085e8816f))) (q (q (w 0x5c2474029805a 0x24014847f0906 0x142001c00b0006 0xb2c0d4400985ea) (w 0xa615180508017 0xaa016c33900a1 0xbcc028402b8596 0x30e1558050817f)) (q (w 0x142062c33d00a1 0x12cc02840dd8c02 0x3ce0d7805081c3 0x14207cc2a900a1) (w 0x14b402840fd8606 0x44630980508217 0x14208bc66700a1 0x12c4028407f80fe)))) (q (q (q (w 0x27604e80508237 0x1ba028c08100a1 0x99424a406f8596 0xc0e0805900be) (w 0x2e407284428103 0x71424885970066 0x125411a824500da 0xfc23f80810116)) (q (w 0x12041e78483002e 0xe2c0dc81bf0382 0xd9c24040818006 0x9d403685ee81cb) (w 0x63c00c84590102 0x11fc07284890326 0x942040c003002e 0xc0be40238046))) (q (q (w 0x106001804081cb 0x6da001c0030329 0x1ad42c4411f8482 0x344119842f07e2) (w 0x1cc0a0412180be 0x107c27380bd04ea 0xf42dc85770242 0x49c2c4836b0b6a)) (q (w 0x14742b1803701a2 0x16f42dd86250992 0x17a40a2868a806f 0x2c120807383f6) (w 0x2fc11380f88243 0x183c096812101ba 0x3e61b585b50646 0x4b4062800b0231)))))))) (q (q (q (q (q (q (q (w 0xec42da83230c1e 0x175401b80f906d6 0xde2dd85bd0c4a 0xde01b80190ac5) (w 0xde01b80770b51 0x39203bc30f0c1d 0x332062c3b30d6e 0xb41d840c38186)) (q (w 0xde01b8536819b 0xda07cc00b023d 0x1b201bc53706ce 0x24a002c00d000a) (w 0x15b402b800d809e 0x90400640578072 0x15e02b807c801b 0x159401c80f900a1))) (q (q (w 0x193c02e403980ae 0x17c05c8019079a 0x84c317854880a3 0x1a7417b827104c6) (w 0x3440fc40578d9e 0x2c15881d480db 0x1f408f85c480fb 0xe400580190146)) (q (w 0x6841ca811080fb 0x17ac09d8459003a 0x17540fd80bf0052 0x104c00c80a30482) (w 0x28c0fd85d50186 0xe400c85d100fa 0x4bc06c8656803b 0xcc2e785c5079a)))) (q (q (q (w 0x17407080dd0b4e 0x642c980b90482 0xdc26985d1003a 0x1f401c80190146) (w 0xb3201cc367003b 0x3fa03ec1db03be 0x2e426240938482 0xe2061c5010aba)) (q (w 0xe9400e40e1879e 0xddc170807c803b 0x168414580e10482 0x1f6061845b08d2) (w 0x22a061c0190ab9 0x404139807700de 0x1be13583dd048a 0x1694037836b0b31))) (q (q (w 0x168403e80370186 0x1694005803080df 0x7403ec0c30063 0x5240568068803b) (w 0xf42998271028a 0xa142ae83cd0b3a 0x904005822f0232 0x742d285d503f6)) (q (w 0x1bc1dc807d006e 0x5c262401d8b42 0x7600e85950aba 0x25c037c0c30b49) (w 0x8f411d80370b2a 0x168400e8583098a 0x640188594803b 0xc6262855d002e))))) (q (q (q (q (w 0x802037c3d700dd 0x76411e82e90066 0xfc2c181dd03b6 0x157401c83cb0172) (w 0x742628031006e 0xc60898036803b 0xe203ec243006d 0x6342c1409787aa)) (q (w 0xdc27f81dd0aba 0x1bc04b859d098a 0x16742ee859880df 0x57403f8097817e) (w 0xfcc2138063006e 0x5c2ca858309fe 0x1bc00e84c50aba 0x2b605f865a80ff))) (q (q (w 0x26a061c0170b2a 0xdc05481fb0292 0x6c411a823d032e 0x30c2cc82ef0366) (w 0x76c0ec807f0896 0x160c01980190b4a 0x742ae80170b2a 0x1fe26284ff00de)) (q (w 0x6cc0d882350bf5 0x196a04dc1db03b2 0x196c2ca40a985c2 0x1bc262855d002e) (w 0x30c00480968187 0x2a404d844b084e 0x160c019807f00b2 0x1bc2ae80170b2a)))) (q (q (q (w 0x7600e84ff098a 0xe61e883df0071 0xda037c3d7006d 0x91401b407f87ba) (w 0x26e1e98036812f 0xda054c26b006d 0x9a401b40c384da 0x3e6141803681c3)) (q (w 0xda07fc281006d 0xa6c01b410184be 0xde14e80368223 0x262089c0a90ca5) (w 0xf6c01e409987a2 0xec202bc057007b 0x74298411f81f2 0xdc0258110803b))) (q (q (w 0x91c126821a806f 0x12e400b85148097 0x34402482328243 0x1c05b40498252) (w 0xb1c190800f0022 0x1c13882208247 0xdf41bd83590036 0x3c00880b68037)) (q (w 0xdf40ce801b0baa 0x9c4049401b86f6 0xd5c0ce81230036 0x6e2ea837d06f6) (w 0xdb42ea80190a51 0x175400c801b0ac2 0x24e00e80e68037 0x14a200ec01d089d)))))) (q (q (q (q (q (w 0x4541ae40b786da 0x13c1b983750736 0x12fa073c0fb0036 0x12427c406780ce) (w 0xc8c28a8067011e 0x14a425f855b01ce 0x1584120804e80cf 0xfc292404f80ce)) (q (w 0x19e00c812f0256 0xee41e6809706ed 0x3ee00c805c81cf 0x6421385770b25) (w 0x164c02c8218822b 0x39c05480970446 0x11f41a683b9079a 0x16cc29280d1022a))) (q (q (w 0x3ec03380170032 0xcac1e6811e81cf 0x19c00d8347069a 0x19fa08ac0e7079e) (w 0x19c00b851b01a2 0x1cc0a28068823f 0x90408c85e9050a 0x109c08f82730016)) (q (w 0x39c1e7811508fa 0x1a6027801b01f6 0x1dc08880ff0115 0x7bc054809700ef) (w 0x136429282730a32 0x1da045c1e90716 0x107203bc2730152 0x193c25184e100b2)))) (q (q (q (w 0x1dc05c83cd03de 0xf3c06881e90c36 0x12c2a440778482 0xddc190830f0576) (w 0x2a404b81110736 0x7a400d859303de 0x326064807e8097 0x6404580770096)) (q (w 0x12e00c805d00ce 0x3ac1fd807b00a9 0x16c08984e5006a 0x4240a0801500be) (w 0x107c21580bd020e 0x7ac0f781f10aee 0x146c01f80d10b0e 0x16cc25285730c3e))) (q (q (w 0x641c580690096 0x560278067002e 0x34425186c70225 0x187c28d803f0c1e) (w 0x5c00c838b0b66 0xd61a1830500ce 0x2a406881ef01e1 0xfc307808b04ea)) (q (w 0x12e0338019079e 0x9d4054805109e1 0x149406480518736 0x6c1a180350096) (w 0x14201ac3050032 0x842025c0190036 0x164c005843f047a 0xee403f80b90c12))))) (q (q (q (q (w 0x19c00c85250096 0xa4a025c035060a 0xed421f827908c6 0x174c05c83cd0c12) (w 0xe7412a82750152 0x6c02583cf0c1e 0x5401a830500ce 0xf343364015809e)) (q (w 0x12602f8048806b 0x104a025c0a30ad9 0x12c2e7803900ae 0x12e07c83b48073) (w 0x222027c0a509c9 0x21400e405187a2 0x1f4115401d8106 0x2a41cd406781f2))) (q (q (w 0x15041a0803880d3 0x1de1e3866c8073 0x1ee04b80a9010d 0x1ea042c12f01dd) (w 0x17442ea82b100fe 0x22607283b4810f 0xc2045c10502cd 0x1502018c09703f6)) (q (w 0xdac28f40a98032 0x14e02984d8817b 0x14ca064c2630c61 0x396131837d03fa) (w 0x39e06e800b0061 0x48428d80970a3e 0x145400c852500de 0xac405e851081d7)))) (q (q (q (w 0x110406340eb81d6 0xbc4077c06108fa 0x2432d40f18d26 0x148402b80bc81f7) (w 0x48428d80eb01e2 0x14c00c85d50a4a 0x12e428a84f30716 0x1da029c5190a22)) (q (w 0xd9c2884077810a 0x9ca029c0530a46 0x25c10e40bd8136 0xb406240eb83f6) (w 0xee01d8052805b 0xf3c29480190cbd 0x9c01a40f18a7e 0x9e1e6860f060a))) (q (q (w 0xf54054c0a90a51 0x42603780a8820f 0x2e427a810d00ed 0x14f418382eb0772) (w 0x12ec29480f1020e 0x1de084852f0a72 0x12ec00b807b0a69 0x14fc29480190baa)) (q (w 0x13203dc0f10562 0xc9c29e8053079a 0x1504138860f0636 0x214030404d8032) (w 0x2e429e810d079a 0x177a030c4f505de 0x15c419b83b30482 0x41e12080e4810b))))))) (q (q (q (q (q (q (w 0xac405c804d010a 0xcc177853f06f2 0x14a407880fb0016 0x21600b8528809b) (w 0x13d402680f18a6a 0x14e401e80f0809b 0x136026852e807b 0x1a4072830d0d81)) (q (w 0x1340428535012e 0x14fc1bc803d0562 0x40401b8088807b 0xf5408d403781fe) (w 0x14d400b84ba809b 0x22629480858482 0x11dc25d83d50079 0x1ea01ec0890086))) (q (q (w 0x14fa021c53908ee 0x10c030837906c6 0x14bc294803d0a72 0x67415f80e28087) (w 0x3bc1ac83810706 0x5c29a823d0172 0x2fc005803105e2 0x14d429e83770086)) (q (w 0x14a408684f5002e 0xaf2021c52f007a 0x17a413c8071077a 0x14d429e800b0232) (w 0x13d4019803d002e 0x18605c852f047a 0x2fc079843d018d 0x1bc11e81ef00c2)))) (q (q (q (w 0xbc402183b900ee 0x43427a853d0a5e 0x14a4042803d0a52 0x2fc04e801e807b) (w 0xf425d40298052 0x10e03e8376807b 0x38a030c03d0151 0x1c611e80b9025e)) (q (w 0x13b203bc0170995 0x37203dc4e105e2 0x642b2408580fa 0x6404740898b8a) (w 0x9c405d409d8b9e 0xa94187801e8153 0x5e4356401f837a 0x6c1cd83210d7e))) (q (q (w 0x38c26140bb879e 0x10e11a80430166 0x3541ad833b0055 0x89411484cf0052) (w 0x2541da80430732 0x49c27b813702f2 0x95430d801b096e 0x12ac029801f0176)) (q (w 0x7e25a84bf079e 0x14a014c36d00c1 0x10241d7402b868a 0x131a021c15507a2) (w 0xa61d280570052 0x256265836b00c1 0x6425f40298052 0x17c402540bb89a6))))) (q (q (q (q (w 0x134c06e800b01f2 0x12fc03f80190baa 0x12e25d81a500fa 0x8d411b85e9098d) (w 0xcac1d88279051a 0x95420084630206 0x60c013843d087e 0x4bc1e681690292)) (q (w 0x642ea84d3096e 0x9e02581ef097e 0x8cc26380590775 0x12d42f9805306da) (w 0x11f42208433014e 0x9c35c832b02e6 0x12c1e682e70016 0x12ec26784b7025e))) (q (q (w 0x12fc00c85d509a6 0x134c01480950986 0x2ea013c4bf0032 0x9e42a54029879e) (w 0xcac18283b10736 0x10042318173006a 0x2cc074843d087e 0x7bc178812f079a)) (q (w 0xdac05684ca806b 0x131a013c029004e 0x9e25d802706da 0x7cc1a580470525) (w 0x11e05880a48053 0x14a025c16100a5 0xc9c02940958646 0x2b60b28052814f)))) (q (q (q (w 0x14a058c31100a5 0x19e402940bb8626 0x3560b88052817f 0x14a076c0ed00a5) (w 0x37c02940d381a6 0x14e0ff805281bf 0x1e200ac1050029 0x1dc2b24079820a)) (q (w 0x1c040848480ef 0x1a9c08e4007801e 0x1dc2d5400f8c72 0x1e008800680ef) (w 0x4626180170b0d 0xf2026c07d0099 0xc403b40ef86d6 0x2c03e85f701de))) (q (q (w 0x16c2018c3d5009a 0x1a026c4d1002e 0x334186831b050a 0x23c1ea8009005a) (w 0x1a004c3790682 0xb61d285510152 0x1d4138857b0005 0x39429981450292)) (q (w 0xde40fd8241045e 0x3ec00583a500ae 0x524124400387aa 0x26404540758bae) (w 0xcdc03a849f0076 0x5dc18a80c50082 0x2c30b82f70b36 0x9c00b80030012)))))) (q (q (q (w 0xd0404783d5029e 0x344027400386f2 0x7c02e80b9002e 0xbdc0bb803d02c6) (w 0x1540698031074a 0x23c00883d50006 0x5c02740098682 0x9a00fc0270172)) (q (w 0xf406d801f007e 0xc02a80d30062 0xd04047801107aa 0x10a004c00900ee) (w 0xde40b18051002e 0x1541ea80a08023 0xc6c003401f8006 0x241ea801f005a))) (q (q (w 0x23c00180550022 0x2402b81070682 0xe9400180550022 0xe1a0808f07aa) (w 0xc02282070079 0x461b384d08013 0xc00483650099 0x14d200fc341011e)) (w 0xc004801f0c32 0x7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2150098839976533167854894152990724),(1,2089201),(2,10940022933),(3,128657491853377),(5,1630311),(6,139102515626037),(7,2596428233036137965557010344910868),(8,16911867928),(9,1139541013222342768),(10,5132016670641334648495209938526233),(11,5704785945),(12,1040449),(13,16980599013),(14,2150123604822501335320604474130436),(16,4058752127205418278919),(17,2435123356611209478148),(18,196819561537543),(19,2072600),(20,61151627531233421811777941763680600081),(21,9335178527112722612268),(23,84628054328772927114387461),(26,42540468506039461020409315859175383069),(27,77380661420834176915644512),(28,139654957244542),(31,140192094945305),(35,29319144589002841736323097),(36,34154847867463557793947673),(37,139100906020908),(41,9335178522163913654316),(42,1523770),(48,52),(49,84628386370172851560062996),(50,14765695172),(51,140201827024992),(52,9445872513899808071776),(53,84931761631311416244502560),(54,316944084526682775836973858824),(55,17249067104),(56,34155733486834876093374489),(57,9408897949412882030790),(60,1080994217999425581),(61,1080949679522652188),(62,1777760),(63,17249050720),(64,729663412841750553),(66,140752857120864),(67,9371905325442637013088),(68,17047519332),(70,131956697071669),(71,917568),(72,1139541012483276900),(73,7261375016351812458974851650158598),(74,139104127590444),(75,14564368480),(77,141304359002208),(78,17047617648),(81,17047388225),(82,240182432473111279504160170009),(83,139104127393836),(85,96718788444595698394177561),(86,139100905775148),(88,130307900350508),(90,140204712886460),(91,696384),(93,139104127639596),(94,9408979014205973307488),(95,1058450378654703660),(96,10920940892388331905032),(97,121510330343520),(99,11806425167262682259481),(100,1139531116745236676),(106,1139548158436810796),(110,140752858054758),(111,8707894651364685422636),(112,121510330736736),(113,279803768724218863350991683616),(115,9445881509552848543840),(116,96718788444613292190933021),(117,120960574455904),(118,9335178530960543293484),(123,139654083911805),(124,17114587232),(126,1148547663123529830),(128,121510733455456),(133,129757741351014),(135,17046683773),(139,1153061708111528038),(146,111225898279992141828972585),(171,131956697071653),(198,34155733495842075348115481),(209,84628386370166254490329113),(218,97020134343202075430125576),(242,316932297057197157435354357785),(259,16913301557),(281,1387137825308483604),(293,38688024583650032203571225),(477,139102516387988),(504,3481897),(512,3481969),(518,3449113),(528,3449129),(538,3383611),(561,3514721),(564,3383655),(593,38688024543114886778167321),(598,1139541005369638956),(680,9445872506202085826686),(703,2064448),(721,1135035763589218428),(760,122060287819967),(762,633902377584678750413574733852),(769,1157541660923265108),(774,316939248823381792174238777352),(775,1153061709319864540),(779,1867988),(783,1157541660923494484),(786,141295700901984),(789,38688024543114886778191892),(807,38688024543113237846294548),(815,17046683749),(816,17047519358),(817,118761551593620),(837,1148547112965390514),(839,11806492721257092988957),(858,89464679944441726964629529)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2313457,get4 s2313457 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2313457 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x182004c0d1008d 0x6401c85d106ce 0xe0018341011e 0x7e278801909b5) (w 0xbc02d809f0045 0x634031860d0182 0x138403d8033047a 0x2e41e6812f09ba)) (q (w 0x31c21d8421081a 0x18426a800309da 0x39a011c4b509b6 0x7c011806f012e) (w 0x12d426d801709ca 0x7c1b584e8803f 0x26c034401f80c2 0xb6059864e8047))) (q (q (w 0x10342c981a309a5 0x52017c0e90876 0x37404a84d305c2 0x150403f806906ee) (w 0x5600d80030b9e 0xc2e78541005e 0x79404a402f8146 0xbc1b9839b09a6)) (q (w 0x173c09785410036 0x134a017c2550006 0x1714018c0d90946 0x4bc2a085d1005e) (w 0x1502017c0030b9e 0xc2e7812f0062 0x5400785928063 0x134c051805f015e)))) (q (q (q (w 0x15042e880030b9e 0x3e01885c5005e 0x2bc04b80e30b25 0x3c11a84d30146) (w 0xc2e7812f005e 0xaa007c10f0ada 0x6e056801b04ea 0x6c015c3670ba1)) (q (w 0x5c2d98541003e 0x25c00a401b8cc2 0xcc178806d0172 0x16cc00185cf0b26) (w 0xac2698541002e 0x134c00d865f0b8a 0x3e2a0800f0ada 0x25c00a80870b89))) (q (q (w 0x3dc1e685d10146 0x3c2b68003013a 0x56061801e801f 0x1a007c00f0a1d) (w 0xaec064401b8176 0xc267402b86ee 0x17c00a80ea805f 0x2c406f401580b2)) (q (w 0xe605a80888063 0xfa01dc179017d 0x6400784c70d6a 0x131a01ec0030b5e) (w 0x10600185af018e 0x10ec210803d0b0d 0x140c29a80d10082 0x3c30f85f4807b))))) (q (q (q (q (w 0x1041bc80348083 0x3c30b85b10c3e 0xf400185af0032 0x14d41b385870a06) (w 0xd642f883b4806b 0x2c03e806701f2 0x6400780350c06 0xd43018617010a)) (q (w 0xec00740358032 0x35400d403b8032 0x9c4029401b81da 0xf401d8006807b) (w 0xf3c007403b8096 0xa4049403d8032 0x10fc234840108c6 0xb9c0108437087a))) (q (q (w 0xfc2c7812f018e 0x1aa010c019001e 0xcac01081a3047a 0x45c1da83b304f2) (w 0xfc059816902d6 0x492010c019001e 0x15bc000801d03da 0x163c07e82e7004a)) (q (w 0x54c0d180f50106 0x11a4206840102a2 0x10dc21d843d086a 0x92c34780cf01ae) (w 0x3c01f80bb05f2 0xf401040018032 0x9541e7839a803b 0x400e8019001e)))) (q (q (q (w 0x2ec00c800f0046 0x600f80270006 0x55c085800b00e5 0x9042c780a50196) (w 0xfc001802f0176 0x2cc00083cd005e 0x15400c800f0046 0xec00d801f0176)) (q (w 0x9c401e839a8003 0x60008007014e 0x162a005c097006d 0x10ec206800b0346) (w 0x2b41cb801f0156 0x98c1b58039095a 0x64007803f0002 0x2a00dc095004e))) (q (q (w 0x6400784ad079a 0x400d836b0772 0x6c1e785508037 0xde40008019001e) (w 0xd2000c017006a 0x20200dc01700ca 0xa94018868b0276 0x7c00285a30092)) (q (w 0x1c406180e10202 0x173400c800f007e 0xd410782550006 0x1600d8591002e) (w 0x164403880970cc5 0xfc00d8255000a 0x5c01a8019001e 0x39a002c0030b9a)))))) (q (q (q (q (w 0x6e00780970c4a 0x31c11e81ef0369 0x164400d803305e2 0x3c01f8005032e) (w 0x173400c8017006a 0x2a002c2070006 0xd9c002400b8706 0xf34001858e800b)) (q (w 0x7c02f802d0012 0x3c01f80050002 0xdac04840098032 0xc03c401b800a) (w 0x3c00280010036 0x3c30783cd0032 0x141dc82750032 0x6e0048017006a))) (q (q (w 0x6c00982410055 0x3c1dc83cd0c1e 0x1400482750032 0x22009c017006a) (w 0x16400b80350776 0x4c09380d10c56 0x3c0028001007e 0x232004c0b90032)) (q (w 0x5411940038006 0x1400b80350002 0x64007803f0012 0xfc435a858a8027) (w 0x3441b58013085e 0x640078001007e 0x1a000c003000a 0x405e830f0016)))) (q (w 0xde400480230136 0xd400c800f000a 0x440138001802e 0xd42b040018002) (w 0xc00685288007 0x182001c57f016e 0x30002 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h30 h58 h91 h92 h100 h107 h122 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u90 := (R u124 (R u92 (R u91 Z1424 91) 92) 124)
  have u96 := (R u124 (R u92 (R u91 Z1427 91) 92) 124)
  have u84 := (R u124 (R u92 (R u91 Z1429 91) 92) 124)
  have u76 := (R u124 (R u92 (R u91 Z1430 91) 92) 124)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2313457 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 (R u107 Z2102 107) 121),Z3385,(R (R u1 Z18 1) u5 5)⟩,⟨Z602,Z2411,Z3861,Z602⟩,⟨(R Z1072 u69 69),(R u101 Z2738 101),(R Z3989 u84 84),(R Z1072 u69 69)⟩,⟨(R (R Z1627 u28 28) u30 30),(R u121 Z3142 121),Z4102,(R (R Z1627 u28 28) u30 30)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z2168 u122 122),Z3510,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z739 71),Z2487,(R Z3916 u100 100),(R u71 Z739 71)⟩,⟨Z1182,Z2796,Z4013,Z1182⟩,⟨Z1758,(R Z3209 u122 122),Z4128,Z1758⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u124 (R u107 Z2252 107) 124),Z3619,(R u71 (R Z333 u69 69) 71)⟩,⟨(R u1 Z814 1),(R Z2588 u122 122),(R Z3947 u76 76),(R u1 Z814 1)⟩,⟨(R (R (R Z1309 u25 25) u28 28) u30 30),Z2859,(R Z4033 u90 90),(R (R (R Z1309 u25 25) u28 28) u30 30)⟩,⟨(R u101 Z1899 101),Z3272,Z4154,(R u101 Z1899 101)⟩⟩,⟨⟨Z453,Z2358,Z3761,Z453⟩,⟨(R (R Z911 u84 84) u90 90),Z2647,(R Z3968 u100 100),(R (R Z911 u84 84) u90 90)⟩,⟨Z1535,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z4070 u96 96),Z1535⟩,⟨(R u101 (R u71 Z1988 71) 101),(R u124 Z3307 124),(R u101 (R u71 Z1988 71) 101),(R u101 (R u71 Z1988 71) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z2139 u41 41),Z3427,(R u65 Z25 65)⟩,⟨Z628,Z2432,Z3875,Z628⟩,⟨(R Z1102 u30 30),Z2768,(R Z3994 u84 84),(R Z1102 u30 30)⟩,⟨(R (R Z1632 u28 28) u30 30),(R u121 Z3150 121),(R Z4107 u100 100),(R (R Z1632 u28 28) u30 30)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u107 Z2203 107),Z3524,(R u71 (R u65 Z125 65) 71)⟩,⟨Z758,(R u121 Z2525 121),Z3926,Z758⟩,⟨Z1195,Z2802,(R (R Z4019 u90 90) u96 96),Z1195⟩,⟨(R Z1787 u43 43),(R (R Z3232 u59 59) u61 61),Z4133,(R Z1787 u43 43)⟩⟩,⟨⟨(R u71 Z368 71),(R u101 Z2310 101),Z3656,(R u71 Z368 71)⟩,⟨Z859,(R Z2593 u122 122),(R Z3953 u76 76),Z859⟩,⟨(R u92 (R u91 Z1373 91) 92),Z2883,Z4055,(R u92 (R u91 Z1373 91) 92)⟩,⟨(R u37 Z1907 37),Z3279,Z4160,(R u37 Z1907 37)⟩⟩,⟨⟨Z473,Z2366,Z3784,Z473⟩,⟨(R Z943 u27 27),Z2657,Z3974,(R Z943 u27 27)⟩,⟨Z1553,(R u58 (R u57 Z2954 57) 58),(R Z4075 u96 96),Z1553⟩,⟨Z2011,Z3322,Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2152,Z3437,(R u65 Z33 65)⟩,⟨(R Z675 u30 30),Z2458,Z3898,(R Z675 u30 30)⟩,⟨(R u7 Z1135 7),Z2786,(R Z3999 u90 90),(R u7 Z1135 7)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3187,(R Z4112 u100 100),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z158,(R (R u107 Z2221 107) u123 123),Z3569,Z158⟩,⟨Z771,Z2541,Z3936,Z771⟩,⟨Z1201,Z2813,(R Z4023 u90 90),Z1201⟩,⟨Z1841,(R Z3258 u123 123),Z4138,Z1841⟩⟩,⟨⟨(R u65 Z415 65),(R u101 Z2317 101),Z3689,(R u65 Z415 65)⟩,⟨Z875,(R (R Z2618 u49 49) u59 59),(R Z3958 u76 76),Z875⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z2906,Z4060,(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨(R u101 Z1936 101),Z3292,Z4167,(R u101 Z1936 101)⟩⟩,⟨⟨Z493,Z2372,Z3826,Z493⟩,⟨(R Z995 u28 28),Z2666,Z3979,(R Z995 u28 28)⟩,⟨Z1563,(R u124 (R u92 Z3096 92) 124),(R Z4080 u100 100),Z1563⟩,⟨Z2030,Z3335,Z2030,Z2030⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2161,Z3458,(R u65 Z68 65)⟩,⟨Z702,Z2464,(R Z3904 u90 90),Z702⟩,⟨(R u71 Z1167 71),Z2792,(R Z4005 u100 100),(R u71 Z1167 71)⟩,⟨Z1724,Z3204,Z4120,Z1724⟩⟩,⟨⟨Z287,Z2236,Z3615,Z287⟩,⟨Z777,Z2573,(R Z3941 u76 76),Z777⟩,⟨(R u121 (R u91 Z1276 91) 121),Z2837,(R Z4028 u90 90),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u101 Z1890 101),Z3264,Z4149,(R u101 Z1890 101)⟩⟩,⟨⟨Z440,Z2340,Z3756,Z440⟩,⟨Z879,Z2636,Z3964,Z879⟩,⟨Z1495,(R u121 Z2940 121),(R Z4066 u96 96),Z1495⟩,⟨(R u37 (R u7 Z1962 7) 37),Z3298,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩⟩,⟨⟨(R Z569 u28 28),Z2382,Z3830,(R Z569 u28 28)⟩,⟨(R Z1046 u5 5),Z2700,(R (R Z3984 u84 84) u96 96),(R Z1046 u5 5)⟩,⟨(R u91 Z1592 91),(R u121 Z3132 121),Z4092,(R u91 Z1592 91)⟩,⟨(R Z2059 u100 100),Z3373,(R Z2059 u100 100),(R Z2059 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 (R u107 Z2106 107) 121),Z3386,(R u65 Z19 65)⟩,⟨Z605,(R u107 Z2414 107),Z3866,Z605⟩,⟨(R Z1075 u69 69),Z2748,(R Z3990 u84 84),(R Z1075 u69 69)⟩,⟨(R (R Z1628 u28 28) u30 30),(R u121 Z3143 121),(R Z4103 u100 100),(R (R Z1628 u28 28) u30 30)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R Z2169 u122 122),Z3512,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z740 71),(R u121 Z2516 121),Z3920,(R u71 Z740 71)⟩,⟨Z1187,Z2797,Z4015,Z1187⟩,⟨(R Z1760 u100 100),(R Z3210 u122 122),Z4129,(R Z1760 u100 100)⟩⟩,⟨⟨(R u7 Z335 7),(R u124 (R u107 Z2255 107) 124),Z3620,(R u7 Z335 7)⟩,⟨(R u65 Z845 65),(R Z2589 u122 122),(R (R Z3948 u76 76) u100 100),(R u65 Z845 65)⟩,⟨(R u92 (R u91 Z1369 91) 92),Z2873,(R Z4050 u96 96),(R u92 (R u91 Z1369 91) 92)⟩,⟨(R u101 Z1901 101),Z3273,Z4156,(R u101 Z1901 101)⟩⟩,⟨⟨Z454,Z2361,Z3762,Z454⟩,⟨(R (R Z914 u84 84) u90 90),Z2650,Z3970,(R (R Z914 u84 84) u90 90)⟩,⟨Z1536,(R u58 (R u57 Z2951 57) 58),(R Z4072 u96 96),Z1536⟩,⟨(R u101 (R u71 Z1997 71) 101),(R Z3314 u96 96),(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z2145,Z3433,(R u65 Z26 65)⟩,⟨Z635,Z2435,Z3880,Z635⟩,⟨Z1125,Z2780,(R Z3995 u84 84),Z1125⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3158,(R Z4108 u100 100),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R u107 Z2217 107) u123 123),Z3528,(R u71 (R u65 Z126 65) 71)⟩,⟨Z759,(R u121 Z2529 121),Z3928,Z759⟩,⟨Z1197,Z2806,(R Z4020 u90 90),Z1197⟩,⟨(R Z1814 u100 100),(R (R Z3233 u59 59) u61 61),Z4134,(R Z1814 u100 100)⟩⟩,⟨⟨(R u71 Z369 71),(R u101 Z2311 101),Z3660,(R u71 Z369 71)⟩,⟨Z864,Z2594,(R Z3954 u76 76),Z864⟩,⟨(R u92 (R u91 Z1375 91) 92),Z2884,Z4056,(R u92 (R u91 Z1375 91) 92)⟩,⟨(R u37 Z1912 37),Z3280,Z4161,(R u37 Z1912 37)⟩⟩,⟨⟨Z484,Z2367,Z3786,Z484⟩,⟨(R Z966 u84 84),Z2659,Z3975,(R Z966 u84 84)⟩,⟨Z1556,(R u58 (R u57 Z2955 57) 58),(R Z4077 u96 96),Z1556⟩,⟨Z2023,Z3325,Z2023,Z2023⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2154,Z3439,(R (R u65 Z34 65) u69 69)⟩,⟨(R Z678 u30 30),Z2459,(R Z3900 u84 84),(R Z678 u30 30)⟩,⟨(R u7 Z1139 7),Z2788,Z4001,(R u7 Z1139 7)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3194,(R Z4113 u100 100),(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨Z161,(R (R u107 Z2222 107) u123 123),Z3570,Z161⟩,⟨Z774,Z2560,Z3938,Z774⟩,⟨Z1202,Z2815,(R Z4024 u90 90),Z1202⟩,⟨Z1843,(R Z3259 u123 123),Z4139,Z1843⟩⟩,⟨⟨(R u65 Z418 65),Z2325,Z3690,(R u65 Z418 65)⟩,⟨Z876,(R Z2619 u59 59),(R Z3959 u76 76),Z876⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z2907,Z4061,(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨(R u101 Z1937 101),Z3293,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z2373,Z3827,(R (R Z519 u27 27) u43 43)⟩,⟨(R Z996 u28 28),(R u124 Z2675 124),(R Z3980 u84 84),(R Z996 u28 28)⟩,⟨Z1569,(R u124 (R u92 Z3097 92) 124),Z4085,Z1569⟩,⟨Z2031,Z3339,Z2031,Z2031⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z2164 u122 122),Z3501,(R u65 Z69 65)⟩,⟨(R u7 Z716 7),Z2482,Z3908,(R u7 Z716 7)⟩,⟨(R u71 Z1169 71),Z2793,Z4008,(R u71 Z1169 71)⟩,⟨Z1726,(R Z3205 u122 122),Z4121,Z1726⟩⟩,⟨⟨Z293,Z2238,Z3616,Z293⟩,⟨Z788,Z2579,(R (R Z3942 u76 76) u90 90),Z788⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2841,(R Z4029 u90 90),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u101 Z1891 101),Z3266,Z4151,(R u101 Z1891 101)⟩⟩,⟨⟨Z443,Z2342,Z3758,Z443⟩,⟨Z882,(R Z2641 u123 123),(R Z3965 u96 96),Z882⟩,⟨Z1496,(R u121 Z2942 121),(R (R Z4067 u96 96) u100 100),Z1496⟩,⟨(R u37 (R u7 Z1971 7) 37),(R u124 Z3301 124),(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩⟩,⟨⟨(R Z571 u28 28),Z2385,Z3831,(R Z571 u28 28)⟩,⟨Z1051,(R (R Z2722 u49 49) u61 61),(R Z3986 u84 84),Z1051⟩,⟨(R u91 Z1597 91),(R u121 Z3136 121),Z4094,(R u91 Z1597 91)⟩,⟨(R u121 (R u107 Z2093 107) 121),Z3375,(R u121 (R u107 Z2093 107) 121),(R u121 (R u107 Z2093 107) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2117,Z3390,(R u65 Z22 65)⟩,⟨Z609,(R u107 Z2420 107),Z3868,Z609⟩,⟨Z1076,Z2753,(R Z3992 u84 84),Z1076⟩,⟨(R (R Z1629 u28 28) u30 30),(R u121 Z3144 121),(R Z4104 u100 100),(R (R Z1629 u28 28) u30 30)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u107 Z2197 107),Z3514,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z745 71),(R u121 Z2519 121),Z3921,(R u71 Z745 71)⟩,⟨Z1189,Z2798,Z4016,Z1189⟩,⟨(R Z1761 u100 100),Z3211,Z4130,(R Z1761 u100 100)⟩⟩,⟨⟨(R u7 Z337 7),(R u124 Z2261 124),Z3651,(R u7 Z337 7)⟩,⟨(R u65 Z847 65),(R Z2591 u122 122),(R Z3949 u76 76),(R u65 Z847 65)⟩,⟨(R u92 (R u91 Z1370 91) 92),Z2881,Z4052,(R u92 (R u91 Z1370 91) 92)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z3274,Z4157,(R u101 (R Z1904 u69 69) 101)⟩⟩,⟨⟨Z455,Z2362,Z3763,Z455⟩,⟨Z917,Z2651,Z3971,Z917⟩,⟨Z1546,(R u58 (R u57 Z2952 57) 58),(R Z4073 u96 96),Z1546⟩,⟨(R u101 (R u71 Z1999 71) 101),Z3319,(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2148,Z3434,(R u65 Z31 65)⟩,⟨(R Z647 u69 69),Z2456,Z3881,(R Z647 u69 69)⟩,⟨Z1126,Z2781,(R Z3997 u84 84),Z1126⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z3182 u30 30) u61 61),(R Z4109 u100 100),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R u107 Z2219 107) u123 123),Z3564,(R u71 (R u65 Z127 65) 71)⟩,⟨Z764,(R u121 Z2532 121),Z3930,Z764⟩,⟨Z1199,Z2808,(R Z4021 u90 90),Z1199⟩,⟨Z1831,(R (R Z3234 u59 59) u61 61),Z4135,Z1831⟩⟩,⟨⟨(R u71 Z370 71),(R u101 Z2313 101),Z3663,(R u71 Z370 71)⟩,⟨Z865,(R (R Z2615 u49 49) u59 59),(R Z3955 u76 76),Z865⟩,⟨(R (R u91 Z1393 91) u123 123),Z2885,Z4058,(R (R u91 Z1393 91) u123 123)⟩,⟨(R u101 Z1932 101),Z3284,Z4163,(R u101 Z1932 101)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z2368,Z3803,(R (R Z487 u76 76) u90 90)⟩,⟨(R Z991 u28 28),Z2660,Z3976,(R Z991 u28 28)⟩,⟨Z1557,(R u58 (R u57 Z2956 57) 58),(R Z4078 u96 96),Z1557⟩,⟨Z2025,Z3328,Z2025,Z2025⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2156,Z3445,(R u1 Z40 1)⟩,⟨Z685,Z2460,Z3902,Z685⟩,⟨(R u7 Z1145 7),Z2790,(R Z4002 u96 96),(R u7 Z1145 7)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3198,Z4114,(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨(R Z269 u5 5),Z2223,Z3589,(R Z269 u5 5)⟩,⟨Z775,Z2568,(R Z3939 u76 76),Z775⟩,⟨Z1224,Z2821,(R Z4025 u90 90),Z1224⟩,⟨Z1844,(R Z3260 u123 123),Z4147,Z1844⟩⟩,⟨⟨(R u65 Z421 65),Z2329,Z3708,(R u65 Z421 65)⟩,⟨Z877,Z2623,(R Z3960 u84 84),Z877⟩,⟨(R (R Z1471 u30 30) u61 61),Z2911,Z4063,(R (R Z1471 u30 30) u61 61)⟩,⟨(R u101 Z1938 101),(R u124 Z3295 124),(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z2374,Z3828,(R u107 (R u91 Z535 91) 107)⟩,⟨Z1023,(R u124 Z2678 124),(R (R Z3981 u84 84) u90 90),Z1023⟩,⟨(R u91 Z1590 91),(R u124 (R u92 Z3098 92) 124),Z4086,(R u91 Z1590 91)⟩,⟨Z2034,Z3341,Z2034,Z2034⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z2166 u122 122),Z3508,(R u65 Z70 65)⟩,⟨(R u7 Z719 7),Z2484,(R Z3910 u96 96),(R u7 Z719 7)⟩,⟨(R u71 Z1172 71),Z2794,Z4010,(R u71 Z1172 71)⟩,⟨Z1755,(R Z3206 u122 122),Z4124,Z1755⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z2241,Z3617,(R u7 (R Z317 u5 5) 7)⟩,⟨Z799,Z2580,(R Z3944 u76 76),Z799⟩,⟨(R u121 Z1279 121),Z2843,(R Z4030 u90 90),(R u121 Z1279 121)⟩,⟨(R u101 Z1892 101),Z3267,Z4152,(R u101 Z1892 101)⟩⟩,⟨⟨Z444,Z2345,Z3759,Z444⟩,⟨Z897,(R Z2642 u123 123),Z3966,Z897⟩,⟨Z1498,(R u121 Z2943 121),(R Z4068 u96 96),Z1498⟩,⟨(R u37 (R u7 Z1973 7) 37),(R u124 Z3302 124),(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩⟩,⟨⟨(R Z572 u28 28),Z2392,Z3832,(R Z572 u28 28)⟩,⟨Z1054,(R u101 Z2729 101),(R (R Z3987 u84 84) u100 100),Z1054⟩,⟨(R u91 Z1598 91),(R u121 Z3137 121),Z4096,(R u91 Z1598 91)⟩,⟨(R u121 Z2096 121),Z3382,(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2135,Z3424,(R u65 Z23 65)⟩,⟨(R Z621 u5 5),(R u107 Z2427 107),Z3874,(R Z621 u5 5)⟩,⟨(R Z1098 u30 30),Z2764,(R Z3993 u84 84),(R Z1098 u30 30)⟩,⟨(R Z1631 u28 28),(R u121 Z3149 121),(R Z4105 u100 100),(R Z1631 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u107 Z2201 107),Z3515,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z746 71),(R u121 Z2523 121),Z3922,(R u71 Z746 71)⟩,⟨Z1193,Z2799,(R Z4018 u90 90),Z1193⟩,⟨Z1765,Z3231,Z4131,Z1765⟩⟩,⟨⟨(R u7 Z342 7),(R u101 Z2304 101),Z3654,(R u7 Z342 7)⟩,⟨(R u65 Z849 65),(R Z2592 u122 122),(R Z3951 u76 76),(R u65 Z849 65)⟩,⟨(R u92 (R u91 Z1372 91) 92),Z2882,(R Z4053 u100 100),(R u92 (R u91 Z1372 91) 92)⟩,⟨(R u37 Z1906 37),Z3278,Z4158,(R u37 Z1906 37)⟩⟩,⟨⟨Z456,Z2365,Z3764,Z456⟩,⟨Z924,Z2654,Z3973,Z924⟩,⟨(R (R Z1547 u90 90) u96 96),(R u58 (R u57 Z2953 57) 58),(R Z4074 u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z3321,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2150,Z3436,(R u65 Z32 65)⟩,⟨Z652,Z2457,(R Z3896 u76 76),Z652⟩,⟨Z1127,Z2784,(R Z3998 u84 84),Z1127⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3186,(R Z4110 u100 100),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z156,(R (R u107 Z2220 107) u123 123),Z3568,Z156⟩,⟨Z770,Z2537,Z3932,Z770⟩,⟨Z1200,Z2811,(R (R Z4022 u90 90) u100 100),Z1200⟩,⟨Z1839,(R Z3236 u59 59),Z4136,Z1839⟩⟩,⟨⟨(R u1 Z398 1),(R u101 Z2316 101),Z3665,(R u1 Z398 1)⟩,⟨Z866,(R (R Z2616 u49 49) u59 59),(R Z3956 u76 76),Z866⟩,⟨Z1447,Z2888,Z4059,Z1447⟩,⟨(R u101 Z1933 101),(R u124 Z3291 124),Z4164,(R u101 Z1933 101)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z2371,Z3823,(R (R Z490 u76 76) u90 90)⟩,⟨(R Z992 u28 28),Z2663,Z3978,(R Z992 u28 28)⟩,⟨Z1562,(R u124 Z3095 124),(R Z4079 u100 100),Z1562⟩,⟨Z2028,Z3331,Z2028,Z2028⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2158,Z3452,(R u1 Z42 1)⟩,⟨Z690,Z2461,(R Z3903 u90 90),Z690⟩,⟨(R u71 Z1163 71),Z2791,Z4004,(R u71 Z1163 71)⟩,⟨Z1712,Z3199,Z4115,Z1712⟩⟩,⟨⟨(R Z270 u5 5),Z2234,Z3614,(R Z270 u5 5)⟩,⟨Z776,Z2570,(R (R Z3940 u76 76) u84 84),Z776⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2834,(R Z4027 u90 90),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R Z3262 u123 123),Z4148,(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨(R u65 Z422 65),Z2330,Z3715,(R u65 Z422 65)⟩,⟨Z878,Z2626,(R Z3962 u90 90),Z878⟩,⟨Z1489,(R u121 Z2939 121),Z4064,Z1489⟩,⟨(R u101 Z1939 101),(R u124 Z3296 124),(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z2375,Z3829,(R u107 (R u91 Z538 91) 107)⟩,⟨Z1028,(R u124 Z2684 124),(R Z3983 u84 84),Z1028⟩,⟨(R u91 Z1591 91),(R u124 (R (R Z3099 u122 122) u123 123) 124),Z4090,(R u91 Z1591 91)⟩,⟨Z2053,Z3372,Z2053,Z2053⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z2167 u122 122),Z3509,(R u65 Z71 65)⟩,⟨(R u7 Z723 7),Z2485,Z3914,(R u7 Z723 7)⟩,⟨(R u71 Z1175 71),Z2795,Z4011,(R u71 Z1175 71)⟩,⟨Z1756,(R Z3207 u122 122),Z4125,Z1756⟩⟩,⟨⟨(R u71 Z321 71),(R u107 Z2250 107),Z3618,(R u71 Z321 71)⟩,⟨(R (R Z805 u76 76) u96 96),Z2583,(R (R Z3945 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u121 Z1280 121),Z2855,(R Z4032 u90 90),(R u121 Z1280 121)⟩,⟨(R u101 Z1898 101),Z3268,Z4153,(R u101 Z1898 101)⟩⟩,⟨⟨Z452,Z2356,Z3760,Z452⟩,⟨Z909,(R Z2645 u123 123),Z3967,Z909⟩,⟨Z1534,(R u121 Z2944 121),(R Z4069 u96 96),Z1534⟩,⟨(R u37 (R u7 Z1974 7) 37),Z3304,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩⟩,⟨⟨Z599,(R u107 Z2409 107),Z3854,Z599⟩,⟨Z1058,(R u101 Z2736 101),(R Z3988 u84 84),Z1058⟩,⟨Z1615,(R u121 Z3138 121),Z4100,Z1615⟩,⟨(R u121 Z2100 121),Z3384,(R u121 Z2100 121),(R u121 Z2100 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
