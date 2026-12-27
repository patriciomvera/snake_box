import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2368967 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3440993) (lf 286725) (lf 286725)) (lf 6644080675) (lf 1153027620231119024) (lf 8389501005)) (node (node (lf 14026940553) (lf 1572928) (lf 14026940553) (lf 14026940553)) (lf 1062946280693858444) (lf 1728595) (lf 7986667575)) (node (lf 118207768879251) (lf 1098977826827436180) (lf 14564368537) (lf 141304358772929)) (node (lf 121506572181645) (lf 35738221912093) (lf 69825364418591) (lf 3309867))) (node (node (node (lf 9463472261) (lf 3424633) (lf 9463472261) (lf 9463472261)) (lf 12148056227) (lf 14295801989) (lf 17114718443)) (node (node (lf 1220629) (lf 102266661453876) (lf 1220629) (lf 1220629)) (lf 12819226795) (lf 51133264076821) (lf 8523833403)) (node (lf 31337759301641) (lf 9076653869361651826838) (lf 14698569883) (lf 3350935)) (node (lf 12819112095) (lf 69823350956087) (lf 53332690051105) (lf 3195197))) (node (node (node (lf 83572548509828) (lf 3383707) (lf 83572548509828) (lf 83572548509828)) (lf 58827831877675) (lf 1925339) (lf 1007735)) (node (node (lf 86321931657363) (lf 117660227125306) (lf 86321931657363) (lf 86321931657363)) (lf 1466419) (lf 103367511432038939215151126) (lf 1711436586065690684)) (node (lf 7969822190145161576584) (lf 105565532897460) (lf 68725718556749) (lf 3293455)) (node (lf 35736342732817) (lf 106115691372703) (lf 8302034753247350751392) (lf 3211591))) (node (node (node (lf 1433745) (lf 139648178307096) (lf 1433745) (lf 1433745)) (lf 90673421184014633310388236) (lf 15906480325) (lf 2056403)) (node (node (lf 6641530511650192507012) (lf 139653010145376) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12550824083) (lf 48934106603545) (lf 14093884496544902529086)) (node (lf 1286173) (lf 1126004372998013082) (lf 139103322218653) (lf 3490073)) (node (lf 88521223381137) (lf 35738356260921) (lf 135255903748262) (lf 3408215)))) (node (node (node (node (lf 1335429) (lf 3359083) (lf 1335429) (lf 1335429)) (lf 11208532131) (lf 1153027619828400288) (lf 16980484331)) (node (node (lf 1812111379) (lf 2064508) (lf 1812111379) (lf 1812111379)) (lf 4228259887) (lf 6107619411) (lf 2023639)) (node (lf 100615985488019) (lf 34638307680279) (lf 6241869851) (lf 141304291655872)) (node (lf 990878240020267148) (lf 68723570810925) (lf 140202833862875) (lf 3424565))) (node (node (node (lf 11074117765) (lf 3539321) (lf 11074117765) (lf 11074117765)) (lf 12148056197) (lf 14564253893) (lf 139654017663150)) (node (node (lf 46732801122323) (lf 123157382692916) (lf 46732801122323) (lf 46732801122323)) (lf 16040583343) (lf 12544200348022960848916) (lf 17114833147)) (node (lf 84628054252200188107210760) (lf 31339772813337) (lf 53332555817045) (lf 3547567)) (node (lf 12819095703) (lf 69823216705591) (lf 53332555735073) (lf 3277119))) (node (node (node (lf 86321394720901) (lf 3539327) (lf 86321394720901) (lf 86321394720901)) (lf 102815948431523) (lf 6241787981) (lf 1007699)) (node (node (lf 117108525670547) (lf 116561118134336) (lf 117108525670547) (lf 117108525670547)) (lf 3557187603) (lf 122610110881991) (lf 141304224768237)) (node (lf 10404369013426501156891) (lf 1531963) (lf 105181121531399715726917660) (lf 3195157)) (node (lf 53328528744465) (lf 105015911309487) (lf 9445746396616225063072) (lf 3162443))) (node (node (node (lf 1140957193) (lf 100066027552796) (lf 1140957193) (lf 1140957193)) (lf 97318390292621) (lf 15906480269) (lf 2072821)) (node (lf 1237015) (lf 31339638464533) (lf 6510288981) (lf 141304358887647)) (node (lf 85835946946058649289785356) (lf 35738222026797) (lf 139103053652125) (lf 3326235)) (node (lf 123705863938193) (lf 35738356162593) (lf 7315742763) (lf 3440987)))) (node (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (lf 12013854883) (lf 1679557) (lf 16980484269)) (node (node (lf 82814444134824463330082835) (lf 102266124582956) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 7449468971) (lf 14295916691) (lf 206716105588792)) (node (lf 963857191877664914) (lf 93696104730989123407855638) (lf 104576584825608357357961242) (lf 3195139)) (node (lf 4228128799) (lf 95509714816837451367415836) (lf 140202699612375) (lf 3408183))) (node (node (node (lf 13221798021) (lf 3375485) (lf 13221798021) (lf 13221798021)) (lf 161631296610338) (lf 972891882010476680) (lf 909393)) (node (node (lf 46730922074117) (lf 105565330604086) (lf 46730922074117) (lf 46730922074117)) (lf 3288719405) (lf 9003002018649834406036) (lf 17114816747)) (node (lf 119307280507029) (lf 35737953542169) (lf 51133398294557) (lf 3178765)) (node (lf 1318945) (lf 69823216672799) (lf 12986944727638820388896) (lf 3440961))) (node (node (node (lf 112710479093893) (lf 98966247473176) (lf 112710479093893) (lf 112710479093893)) (lf 1053937981860438178) (lf 7315497029) (lf 13651140118577370775602)) (node (node (lf 117108525703317) (lf 139650862661696) (lf 117108525703317) (lf 117108525703317)) (lf 12282405043) (lf 8191327264458147414166) (lf 1153060609606975724)) (node (lf 102814874558611) (lf 94905178124557991190806554) (lf 139103053766869) (lf 3211543)) (node (lf 87046200935750735069642768) (lf 140200551866527) (lf 16376496292) (lf 3342667))) (node (node (node (lf 3288473609) (lf 117658213859356) (lf 3288473609) (lf 3288473609)) (lf 130303739125901) (lf 53331750395921) (lf 2007221)) (node (lf 47832447000599) (lf 11363446580124630417428) (lf 123709622509781) (lf 9445881521099734106334)) (node (lf 85837127663780156267462668) (lf 33539064504349) (lf 9298154428528259072156) (lf 3178785)) (node (lf 123708011454617) (lf 11806208975238511067168) (lf 16040960235) (lf 3162463)))) (node (node (node (node (lf 2483134469) (lf 3424627) (lf 2483134469) (lf 2483134469)) (lf 29140078338053) (lf 1613957) (lf 1957999)) (node (node (lf 14161191059) (lf 123156845821996) (lf 14161191059) (lf 14161191059)) (lf 11879702695) (lf 981902380739747986) (lf 8389615707)) (node (lf 13745439023113) (lf 7010591510958326464662) (lf 14832853147) (lf 3285391)) (node (lf 4228112407) (lf 35738356244511) (lf 1144037465621479582) (lf 3359035))) (node (node (node (lf 84122371432581) (lf 3473789) (lf 84122371432581) (lf 84122371432581)) (lf 100067236438178) (lf 118761216049288) (lf 892977)) (node (node (lf 46732801122309) (lf 138550679928886) (lf 46732801122309) (lf 46732801122309)) (lf 4362477585) (lf 1761367) (lf 16846119099)) (node (lf 6789122479188201341064) (lf 106115288719541) (lf 53332555767837) (lf 3162383)) (node (lf 53330676293663) (lf 106115691405487) (lf 141302345490593) (lf 3178821))) (node (node (node (lf 253969) (lf 116558433779736) (lf 253969) (lf 253969)) (lf 26941055082509) (lf 14027432133) (lf 2007219)) (node (node (lf 99516339626117) (lf 139652204838996) (lf 99516339626117) (lf 99516339626117)) (lf 12550856883) (lf 9076798001593970114710) (lf 1153060609204256988)) (node (lf 120409073868947) (lf 138001260044443) (lf 139103322218709) (lf 3326231)) (node (lf 123705863954589) (lf 9371810785588751548574) (lf 16510730438) (lf 3424597))) (node (node (node (lf 5436219409) (lf 1409068) (lf 5436219409) (lf 5436219409)) (lf 792728653582860428) (lf 14027432081) (lf 974935)) (node (lf 10256777031044749778962) (lf 828761849185206420) (lf 123709622509721) (lf 9445881518900173848766)) (node (lf 121506572230805) (lf 68723570860061) (lf 69825498701915) (lf 3211559)) (node (lf 8265006124671490523280) (lf 141300197744817) (lf 1126030764565946538) (lf 3318163))))) (node (node (node (node (node (lf 286739) (lf 3490145) (lf 286739) (lf 286739)) (lf 2886000675) (lf 1153027620231119008) (lf 8389500973)) (node (node (lf 7674638256168252833928) (lf 1736788) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1433647) (lf 5839167571) (lf 2089207)) (node (lf 100615985504407) (lf 1098979476296204436) (lf 15101272217) (lf 141304224555201)) (node (lf 720662262378037388) (lf 68723839311917) (lf 12913153249393756520478) (lf 3522861))) (node (node (node (lf 10000343173) (lf 3449251) (lf 10000343173) (lf 10000343173)) (lf 99517413499013) (lf 1630279) (lf 16040943791)) (node (node (lf 29138736029715) (lf 105565196386356) (lf 29138736029715) (lf 29138736029715)) (lf 16040452267) (lf 12544200349672429731908) (lf 8255266875)) (node (lf 31338296188949) (lf 9076653868811560468630) (lf 16846119067) (lf 3416479)) (node (lf 10671579287) (lf 69823350956079) (lf 53332690018337) (lf 3244349))) (node (node (node (lf 1155085) (lf 3408255) (lf 1155085) (lf 1155085)) (lf 10994520702001000833058) (lf 15705260236) (lf 974947)) (node (node (lf 99516071190675) (lf 123157785346106) (lf 99516071190675) (lf 99516071190675)) (lf 3691421747) (lf 103367511405016791359471638) (lf 1711436586065559612)) (node (lf 7969822190145161560200) (lf 101717040857240) (lf 51132995575837) (lf 3326223)) (node (lf 53328528777233) (lf 140200686117047) (lf 9445746397716005191840) (lf 3227975))) (node (node (node (lf 1433759) (lf 1277980) (lf 1433759) (lf 1433759)) (lf 90673421238059478307651596) (lf 13758931085) (lf 2056371)) (node (node (lf 7822122132367603810436) (lf 139654889193596) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 6863008549520194945170) (lf 6510288983) (lf 14093884496544902398014)) (node (lf 18143888236565) (lf 1126002723126591642) (lf 139103053717709) (lf 3522841)) (node (lf 106113677893785) (lf 35738356260913) (lf 1925227) (lf 3424599)))) (node (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (lf 11476967587) (lf 1613893) (lf 15906726061)) (node (node (lf 5570207763) (lf 2080894) (lf 5570207763) (lf 5570207763)) (lf 7449485359) (lf 5839151123) (lf 2023607)) (node (lf 118209782145171) (lf 34638307581975) (lf 8255168603) (lf 141304157438144)) (node (lf 990879889489035404) (lf 68723570810909) (lf 140202833862871) (lf 3506485))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (lf 810742502000967812) (lf 14027382921) (lf 909421)) (node (node (lf 29139004497941) (lf 138550545711156) (lf 29139004497941) (lf 29139004497941)) (lf 8781505959783715651750) (lf 12544200349672429617172) (lf 16980599019)) (node (lf 84628054252200188107194376) (lf 3825655861) (lf 68725987057755) (lf 3178761)) (node (lf 14966579351) (lf 69823216705583) (lf 12986944728738600517712) (lf 3350935))) (node (node (node (lf 95117487743109) (lf 85772107743256) (lf 95117487743109) (lf 95117487743109)) (lf 129204227498147) (lf 7315529805) (lf 1007667)) (node (node (lf 117110136283283) (lf 117660629778496) (lf 117110136283283) (lf 117110136283283)) (lf 3959873587) (lf 122609976631447) (lf 141304224719069)) (node (lf 10404369013426501148690) (lf 67624059232283) (lf 123709890978005) (lf 3227925)) (node (lf 53330676293657) (lf 105015911309471) (lf 194620672466978) (lf 3195211))) (node (node (node (lf 2214731789) (lf 102265050841116) (lf 2214731789) (lf 2214731789)) (lf 130304007577771) (lf 8707854109071898083468) (lf 16980549845)) (node (lf 30238247673875) (lf 33538661720085) (lf 53332287332377) (lf 141304358887615)) (node (lf 85837127537679366701088780) (lf 35738222026781) (lf 9298167940976811344076) (lf 3391773)) (node (lf 123708011454621) (lf 35738222010401) (lf 7449960547) (lf 3178845)))) (node (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (lf 801734203301724323) (lf 13758931077) (lf 15906480301)) (node (node (lf 10134659219) (lf 105564659515436) (lf 10134659219) (lf 10134659219)) (lf 4228243495) (lf 14698602707) (lf 2056315)) (node (lf 963870386419851410) (lf 93696104703966975552176150) (lf 14967087323) (lf 3227907)) (node (lf 6375612447) (lf 1564735) (lf 140202699579551) (lf 3424567))) (node (node (node (lf 7231862348606289805445) (lf 3391869) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11745419427) (lf 114362498449544) (lf 909361)) (node (node (lf 46732801155093) (lf 116560447045686) (lf 46732801155093) (lf 46732801155093)) (lf 4362477615) (lf 9002984002601856041108) (lf 17114816731)) (node (lf 101715094446217) (lf 4362543157) (lf 68725718605853) (lf 3195149)) (node (lf 18144022470681) (lf 96111964126363120197550110) (lf 123710025212121) (lf 3506497))) (node (node (node (lf 112711552966797) (lf 100065759117336) (lf 112711552966797) (lf 112711552966797)) (lf 1053944579064422562) (lf 5167947789) (lf 2023669)) (node (node (lf 99516071190661) (lf 117661971955796) (lf 99516071190661) (lf 99516071190661)) (lf 12550840499) (lf 9076798002144061571222) (lf 1153060609606975708)) (node (lf 120407060603027) (lf 105015911276699) (lf 121510733455517) (lf 3227927)) (node (lf 87046201075363972919820304) (lf 140200551833775) (lf 15839297700) (lf 3244369))) (node (node (node (lf 5435957257) (lf 123155772080156) (lf 5435957257) (lf 5435957257)) (lf 97318390243469) (lf 6510223377) (lf 16443416757)) (node (lf 47832446984211) (lf 11363464594523139899412) (lf 14564384981) (lf 9445881521099734106302)) (node (lf 88521223397517) (lf 68723570860085) (lf 9298167940976408625308) (lf 3522851)) (node (lf 123708011454609) (lf 11806208974138999439392) (lf 15906726059) (lf 3211615)))) (node (node (node (node (lf 2483200005) (lf 3252619) (lf 2483200005) (lf 2483200005)) (lf 1315075282931302404) (lf 14295867589) (lf 8523735147)) (node (node (lf 10403111059) (lf 138550008840236) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 1744981) (lf 8389615675)) (node (lf 31337759301653) (lf 9076653869361651925158) (lf 14967070931) (lf 3293443)) (node (lf 6375596055) (lf 69823350956091) (lf 1144036915530088606) (lf 3391803))) (node (node (node (lf 9731907717) (lf 3506557) (lf 9731907717) (lf 9731907717)) (lf 1400875) (lf 181426532859980) (lf 7315529777)) (node (node (lf 83417800140907063963435012) (lf 139650191573046) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106114751783085) (lf 52232775720983) (lf 2072701)) (node (lf 7969714099905612644488) (lf 101717107974297) (lf 68725987057741) (lf 3211535)) (node (lf 18143888220177) (lf 106115691405471) (lf 141302345474265) (lf 3195205))) (node (node (node (lf 385041) (lf 117657945423896) (lf 385041) (lf 385041)) (lf 59926672416805) (lf 14832771277) (lf 2056439)) (node (node (lf 117108525670533) (lf 123159664394326) (lf 117108525670533) (lf 117108525670533)) (lf 12282388643) (lf 1777753) (lf 2089087)) (node (lf 981871590655615122) (lf 855786745484361882) (lf 123709890928797) (lf 3375385)) (node (lf 106113677910169) (lf 9371810785588483047582) (lf 16510730406) (lf 3490133))) (node (node (node (lf 10805715085) (lf 1474612) (lf 10805715085) (lf 10805715085)) (lf 1062946280693907620) (lf 123709085556881) (lf 974903)) (node (lf 10256777044239291965458) (lf 1098979476296319140) (lf 14564384921) (lf 9408965512754617893054)) (node (lf 121506572230797) (lf 35738221977645) (lf 69825498701911) (lf 3227943)) (node (lf 1335331) (lf 141300197695665) (lf 1941613) (lf 3342687))))) (node (node (node (node (node (lf 141839281831940) (lf 3514795) (lf 141839281831940) (lf 141839281831940)) (lf 6644097059) (lf 1153027620231053472) (lf 7315497005)) (node (node (lf 1204243) (lf 1753174) (lf 1204243) (lf 1204243)) (lf 3288719403) (lf 6107603027) (lf 17114783959)) (node (lf 118208171548823) (lf 1499191) (lf 1794139) (lf 141304291885280)) (node (lf 990879889489084564) (lf 68723839311901) (lf 12913288357932669026334) (lf 3375413))) (node (node (node (lf 11074084997) (lf 3473785) (lf 11074084997) (lf 11074084997)) (lf 12148121765) (lf 2670663) (lf 140203773485231)) (node (node (lf 46730922074131) (lf 116560312827956) (lf 46730922074131) (lf 46730922074131)) (lf 12819226791) (lf 12544200349672429731860) (lf 8255135803)) (node (lf 84628054252200188107210772) (lf 1515577) (lf 9224371956933029675162) (lf 3449251)) (node (lf 12819095707) (lf 69823350956063) (lf 53332689952801) (lf 3277117))) (node (node (node (lf 9887797112474236461060) (lf 3441023) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 10994736874783114616866) (lf 1679437) (lf 974931)) (node (node (lf 117108257235091) (lf 138550948364346) (lf 117108257235091) (lf 117108257235091)) (lf 3959857203) (lf 103367511432038939215052822) (lf 14020088513050138345532)) (node (lf 1269787) (lf 105565532897432) (lf 68725718556701) (lf 3358995)) (node (lf 53330676293661) (lf 140200686117039) (lf 9445746397716005126304) (lf 3260743))) (node (node (node (lf 11678236816) (lf 94568469331996) (lf 11678236816) (lf 11678236816)) (lf 90673421238057828838834188) (lf 15906611405) (lf 1728691)) (node (lf 7822230218758660702340) (lf 1482805) (lf 53332287348761) (lf 14093884496544365527102)) (node (lf 33537319477269) (lf 9224227823600260169882) (lf 121510330736797) (lf 3195163)) (node (lf 123705863938201) (lf 35738356260897) (lf 7449976939) (lf 3490135)))) (node (node (node (node (lf 10872832132) (lf 3408241) (lf 10872832132) (lf 10872832132)) (lf 12013838499) (lf 178125984538628) (lf 139104127639725)) (node (node (lf 1812127763) (lf 98967589650476) (lf 1812127763) (lf 1812127763)) (lf 3154468903) (lf 14430150867) (lf 16577650871)) (node (lf 118209782210711) (lf 93694038668630720082395158) (lf 6376087579) (lf 3162371)) (node (lf 2214846491) (lf 68723570745373) (lf 123710025162911) (lf 3522869))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (lf 1368103) (lf 14564237449) (lf 7449976913)) (node (node (lf 46731190542357) (lf 139650057355316) (lf 46731190542357) (lf 46731190542357)) (lf 1450033) (lf 9003002018649834406084) (lf 16980599003)) (node (lf 88520954929301) (lf 4362543159) (lf 53332555816989) (lf 3227913)) (node (lf 14966841503) (lf 69823216705567) (lf 12986944728738600517664) (lf 3375425))) (node (node (node (lf 95118293082253) (lf 1245208) (lf 95118293082253) (lf 95118293082253)) (lf 129205167038635) (lf 5436448781) (lf 811091)) (node (node (lf 86321931657349) (lf 123158187999296) (lf 86321931657349) (lf 86321931657349)) (lf 3691405347) (lf 122609976533143) (lf 141304224653533)) (node (lf 87421711769747) (lf 94905178124558541550665770) (lf 139103322218715) (lf 3326229)) (node (lf 53330676293649) (lf 140200551866551) (lf 15906414757) (lf 3244363))) (node (node (node (lf 5435957261) (lf 105563585773596) (lf 5435957261) (lf 5435957261)) (lf 95119232770189) (lf 1712209) (lf 16980549813)) (node (lf 30238650343447) (lf 11363464596172608782372) (lf 5973385241) (lf 141304358756543)) (node (lf 85837127663781805736280084) (lf 68723839311931) (lf 8265136760400524181660) (lf 3440925)) (node (lf 106113677861009) (lf 11806208975238779568176) (lf 7449960491) (lf 3244381)))) (node (node (node (node (lf 2483101701) (lf 3359091) (lf 2483101701) (lf 2483101701)) (lf 1351717) (lf 1745093) (lf 139104127393965)) (node (node (lf 10403094675) (lf 116559775957036) (lf 10403094675) (lf 10403094675)) (lf 7449468967) (lf 14430134419) (lf 8523849851)) (node (lf 1253401) (lf 93696104730989123407757334) (lf 14832853203) (lf 3252619)) (node (lf 2080595991) (lf 35738356244535) (lf 1144037465621479638) (lf 3506487))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (lf 12282290339) (lf 118760544960648) (lf 7449747505)) (node (node (lf 29139004465157) (lf 117659958689846) (lf 29139004465157) (lf 29139004465157)) (lf 35737416605713) (lf 9003002017000365523092) (lf 17114816699)) (node (lf 119309428007061) (lf 3825639449) (lf 53332555767885) (lf 3244301)) (node (lf 35736342749213) (lf 96114251522628260181950494) (lf 123710025212113) (lf 3522881))) (node (node (node (lf 918820095555379332) (lf 102264782405656) (lf 918820095555379332) (lf 918820095555379332)) (lf 1417261) (lf 7315628109) (lf 2056437)) (node (node (lf 117108257235077) (lf 123159530176596) (lf 117108257235077) (lf 117108257235077)) (lf 12148170915) (lf 9076770979996205891734) (lf 1153060609606910172)) (node (lf 120409073885339) (lf 105015911211163) (lf 139103053766813) (lf 3277079)) (node (lf 88521357631641) (lf 140200551833759) (lf 16376168612) (lf 3375445))) (node (node (node (lf 3288604689) (lf 138548935098396) (lf 3288604689) (lf 3288604689)) (lf 130304007577765) (lf 1513262256791060496) (lf 2023543)) (node (lf 47832447049751) (lf 11363464596172608667668) (lf 119311441764505) (lf 9445881521099733975230)) (node (lf 121506840682651) (lf 33539064438813) (lf 1826911) (lf 3178789)) (node (lf 8265006124671624773784) (lf 106115691389105) (lf 16846282987) (lf 3277151)))) (node (node (node (node (lf 4630683653) (lf 3375481) (lf 4630683653) (lf 4630683653)) (lf 99517413499043) (lf 117111747289221) (lf 8523735087)) (node (node (lf 14161240211) (lf 139649520484396) (lf 14161240211) (lf 14161240211)) (lf 16040468655) (lf 48933972369429) (lf 8523833451)) (node (lf 18143619768329) (lf 9076653869361651925142) (lf 16846151899) (lf 3318163)) (node (lf 6375858207) (lf 35738356211759) (lf 1843297) (lf 3440955))) (node (node (node (lf 10268778629) (lf 3539325) (lf 10268778629) (lf 10268778629)) (lf 32438613270563) (lf 1794253) (lf 663601)) (node (node (lf 83418980732527781374738436) (lf 105565599039546) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 106114751766673) (lf 47834326425623) (lf 68726792364093)) (node (lf 7969822190145161576596) (lf 106115288719513) (lf 53332555702301) (lf 3244303)) (node (lf 35736342732825) (lf 140200686117051) (lf 141302345474257) (lf 3342661))) (node (node (node (lf 148437157003280) (lf 123155503644696) (lf 148437157003280) (lf 148437157003280)) (lf 90671650296583557193433100) (lf 15906513101) (lf 2023635)) (node (node (lf 117110136348821) (lf 138552827412566) (lf 117110136348821) (lf 117110136348821)) (lf 12282388627) (lf 53332287348821) (lf 69827243663423)) (node (lf 981886983818403986) (lf 1126004372998078634) (lf 139103322218701) (lf 3408153)) (node (lf 123705863954585) (lf 9371806279240076607646) (lf 15973531814) (lf 3539285))) (node (node (node (lf 10805715081) (lf 1490998) (lf 10805715081) (lf 10805715081)) (lf 1062946280693907596) (lf 15101206673) (lf 8523800663)) (node (lf 87421443301523) (lf 1098979476296319124) (lf 15101272277) (lf 141304359002337)) (node (lf 121506840682645) (lf 35738221977629) (lf 53332690001951) (lf 3309863)) (node (lf 2617548835) (lf 141300197695649) (lf 8389501035) (lf 3375457))))) (node (node (node (node (node (lf 1204357) (lf 3342691) (lf 1204357) (lf 1204357)) (lf 87650737709102135901454371) (lf 9445602264933327044768) (lf 68726792233005)) (node (node (lf 1543675923) (lf 1835104) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 5704933395) (lf 17114783927)) (node (lf 118209782161559) (lf 34638441930775) (lf 6376104027) (lf 141304291885248)) (node (lf 990879889489084556) (lf 33538661785629) (lf 12913288357382577635358) (lf 3391797))) (node (node (node (lf 13221568645) (lf 3506553) (lf 13221568645) (lf 13221568645)) (lf 11611185285) (lf 1761479) (lf 17114718383)) (node (node (lf 29139004465171) (lf 117659824472116) (lf 29139004465171) (lf 29139004465171)) (lf 16040452263) (lf 12544182333624451366932) (lf 114248139091603012690067514)) (node (lf 84628054252196339615170568) (lf 35737953558581) (lf 1810525) (lf 3514795)) (node (lf 14966579355) (lf 34638576148511) (lf 53332555800609) (lf 3326269))) (node (node (node (lf 9887797121270329483268) (lf 3506559) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 102816082665643) (lf 5436448837) (lf 974899)) (node (node (lf 99516339626131) (lf 139650460008506) (lf 99516339626131) (lf 99516339626131)) (lf 3557187619) (lf 122610110882003) (lf 1711436585126035516)) (node (lf 10404368998033204142098) (lf 105565532881048) (lf 68725718491165) (lf 3178773)) (node (lf 35736342700049) (lf 140200686117023) (lf 9445746397715736690848) (lf 3342663))) (node (node (node (lf 1187857) (lf 98966515908636) (lf 1187857) (lf 1187857)) (lf 97318390292645) (lf 14832738445) (lf 1126035163149123762)) (node (lf 7822230220957683957892) (lf 33538930286629) (lf 5973401625) (lf 14093884494345342271550)) (node (lf 51131384569877) (lf 35738222026805) (lf 139103053717661) (lf 3277083)) (node (lf 106113677893777) (lf 35738356228129) (lf 7315742819) (lf 3539287)))) (node (node (node (node (lf 1089541) (lf 3441009) (lf 1089541) (lf 1089541)) (lf 11476983971) (lf 14295867589) (lf 16980484301)) (node (node (lf 3422740499) (lf 100067101294636) (lf 3422740499) (lf 3422740499)) (lf 4228243499) (lf 14698586323) (lf 729145)) (node (lf 819742003801809042) (lf 93696104730989123407855654) (lf 6107586587) (lf 3187075)) (node (lf 2214846487) (lf 95507501207548606221221916) (lf 140202833862815) (lf 3359031))) (node (node (node (lf 13221666949) (lf 3277179) (lf 13221666949) (lf 13221666949)) (lf 30239724199971) (lf 118761216065732) (lf 7449976881)) (node (node (lf 29138736029701) (lf 102266795671606) (lf 29138736029701) (lf 29138736029701)) (lf 35737416622125) (lf 8117540287063797563540) (lf 16980598971)) (node (lf 101715094462613) (lf 3825655833) (lf 68725718605909) (lf 3326217)) (node (lf 8191210140627843104918) (lf 69823216672815) (lf 12986944728738332016672) (lf 3408193))) (node (node (node (lf 95118293049477) (lf 94568200896536) (lf 95118293049477) (lf 95118293049477)) (lf 129205167055019) (lf 6241755205) (lf 679987)) (node (node (lf 99516339658901) (lf 138551351017536) (lf 99516339658901) (lf 99516339658901)) (lf 3691405331) (lf 9076798002144061571270) (lf 9445872513900345131228)) (node (lf 102815008792731) (lf 94905178124558541550665754) (lf 123709890977949) (lf 3162391)) (node (lf 87045020344130017658339344) (lf 140200551866543) (lf 16376496324) (lf 3260747))) (node (node (node (lf 2214731785) (lf 116558702215196) (lf 2214731785) (lf 2214731785)) (lf 130303739125925) (lf 6510223437) (lf 2007253)) (node (lf 47830836387863) (lf 11363464596172608782356) (lf 6510288921) (lf 140203773386943)) (node (lf 85837127663781805736280076) (lf 33539064504365) (lf 9298167940976811344028) (lf 3522845)) (node (lf 123705863905425) (lf 11806208975238779568160) (lf 109412288176133265261609002) (lf 3277149)))) (node (node (node (node (lf 4630585349) (lf 3391859) (lf 4630585349) (lf 4630585349)) (lf 29140078338083) (lf 14295801989) (lf 1135037413930401964)) (node (node (lf 12013707411) (lf 117659287601196) (lf 12013707411) (lf 12013707411)) (lf 7449600047) (lf 14698569875) (lf 8389615723)) (node (lf 18143619768341) (lf 101717107859607) (lf 16846135515) (lf 3260675)) (node (lf 6375596059) (lf 35738356244527) (lf 1008928926708973726) (lf 3522871))) (node (node (node (lf 145136608681988) (lf 3441021) (lf 145136608681988) (lf 145136608681988)) (lf 12282355879) (lf 118761216065672) (lf 893009)) (node (node (lf 46732801187861) (lf 123157516910646) (lf 46732801187861) (lf 46732801187861)) (lf 4362477613) (lf 9003002018649834291348) (lf 16846250171)) (node (lf 119309428072601) (lf 4362543129) (lf 68725987057749) (lf 3326221)) (node (lf 35736342749209) (lf 106115691405495) (lf 141302345490653) (lf 3547567))) (node (node (node (lf 918828891648401540) (lf 105563317338136) (lf 918828891648401540) (lf 918828891648401540)) (lf 33538393350181) (lf 7315496973) (lf 2007251)) (node (node (lf 117110136316053) (lf 138552693194836) (lf 117110136316053) (lf 117110136316053)) (lf 12148170899) (lf 9076798002144061472918) (lf 1139548161054703836)) (node (lf 120409073901723) (lf 102816351084699) (lf 123709890928845) (lf 3293463)) (node (lf 106113677910173) (lf 9371810785588751548590) (lf 134156257886372) (lf 3391829))) (node (node (node (lf 5436088337) (lf 139648446742556) (lf 5436088337) (lf 5436088337)) (lf 130303739076749) (lf 15101206733) (lf 1040503)) (node (lf 10256632915856673923090) (lf 101716973625493) (lf 15101272279) (lf 9445881521099197104318)) (node (lf 86322065875085) (lf 68723570860077) (lf 53332690034775) (lf 3195173)) (node (lf 8265006124671624741008) (lf 141300197744825) (lf 16040943787) (lf 3293535)))) (node (node (node (node (lf 4630814725) (lf 3408249) (lf 4630814725) (lf 4630814725)) (lf 11611185315) (lf 13758931077) (lf 69826438324271)) (node (node (lf 7748434236364146507923) (lf 100067638165556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11745452199) (lf 51132995624981) (lf 8523833435)) (node (lf 31338296188951) (lf 9076626847213796245654) (lf 14967070875) (lf 3326211)) (node (lf 10805829783) (lf 35738356211743) (lf 53332690051161) (lf 3522875))) (node (node (node (lf 10268844169) (lf 3359103) (lf 10268844169) (lf 10268844169)) (lf 58826892337187) (lf 1925325) (lf 1657385143260282928)) (node (node (lf 83418980840616371454885892) (lf 116560715481146) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 97318457409680) (lf 103367511432038939215151174) (lf 1711436586065690716)) (node (lf 7969822186296669536392) (lf 106115288703129) (lf 68725987057693) (lf 3260687)) (node (lf 53328528777241) (lf 106115691372719) (lf 141302345474209) (lf 3162439))) (node (node (node (lf 1302673) (lf 138548666662936) (lf 1302673) (lf 1302673)) (lf 90673421238059478307651620) (lf 14832738501) (lf 2023603)) (node (node (lf 117110136283269) (lf 138553498501216) (lf 117110136283269) (lf 117110136283269)) (lf 12550824099) (lf 5973401685) (lf 14093884496544902529118)) (node (lf 981886983952621714) (lf 1126004372998078618) (lf 123709890863261) (lf 3424537)) (node (lf 123708011454623) (lf 1581121) (lf 16510402726) (lf 3359063))) (node (node (node (lf 11879456905) (lf 1523770) (lf 11879456905) (lf 11879456905)) (lf 1062944631225090188) (lf 123159329734800) (lf 8523800631)) (node (lf 100615582834835) (lf 9002839869819446395028) (lf 123709622493337) (lf 141304359002305)) (node (lf 121506840682637) (lf 68723839311925) (lf 69825498701855) (lf 3326247)) (node (lf 2885984291) (lf 869299194036617376) (lf 68726792478765) (lf 3408225))))))
set_option maxRecDepth 524288 in
private def p2368967 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2abe29f86c291a30dfc46847d18fa210ea555c4eb01662aaa556c2d306012aae095893f05dd2aa6162836705dd2a9e1618312954b159c2584aa3866a2182550c55b09fa12ba4c9c31f063a0a944c94901906624043484a9f92261a4254eca9114121b0a54dc37313392a6633984b30cca0c0254bc36d12092a5633284b2896f0cd4059812a895f12bc32b84b695270334060800c952314dc2524a8f884e1762546c64909492a2e1618a3c951303b40758714948f0db45234a8785860bc2492c37312492a1629b88e095070cc417a4a818f0e1f5c1788a7f8c9e129253ec6c514f728242524a7981e21a0418843bb8776053c1ad4a77857a29d615d8064932b06fc2d84761932a1d823afc8230ebd1d8e414812b0e531ca43b14a738f5e0fba39dc73b00b929c606b82fc94df037417e4a6d834e057a535c225060129a61b58a6494cf19ec45d47cd8f9a10ea532c1bd07dd24f649e87d694c713ac0e5812494a7026c5294a61820e0c7252fc40b09552976029818a94b702cc2534a598822173a181c3030d21295e15b89109397272c30789cb082219542e749cd8a0627323e7c41b0bad1c6621d87190f9d29560298280881f198432a840f09e612b2529c1a302bd29460928827149f20143b04a4d88321752525c24d04fd24ce0ee893294930adc3018a46860723fc17742f985f219641814a478d360e543608a45923a0fb2518c5511461290e05982f4948321043ef4a3f85b20edc1af4a3d87120bb251dc4650be6110a51cc2d305f528de02e83b5146b1cfc40587a88e8f001405e870d10561d1a519c227043e0032518c48f096928be21085d4945b04142694a2b8cf61a42514c6770d21289e0818064944b08541764a2387420fb249dc93b0f31288624784ac943f035425947c9881a1f2441587b88e1f1c3c3e4843a943b0b141b382ec943720b43884a198d2a1b0250bc2c506e60bcc50ac9270d81284e41188368dd71bac31441f98be218a415482a306b907d60fa805f03f1284624184c08dcf07840ea80648dcb1b9c32086e4941f1a841a64a0d8c8e192c3714a0b8cb2195402689fe919b078c0f288cc941320dc503c8230fb11b6633f83a906211b5636a86550db1275628189d4940b12042694a038c961b0a500c58d00c927fe4f7806513fb053c1e5835e93df091c4f749df848e277a4fdc527096927e620a85ce93ef109c26c49f584920d6a3e5c7cb087527ce1658395069d27c621386890bbd27be1e4835c93db163c37a472387e624443d786450e461f5c25349eb8cf60cb4488c9110d2127a619588b493cf0f3c1e8806493cb1abc35a870493c71bf44f0c58b0d0a1bd24a7c2db129d277e0a7806493bb13a434849db8e121b4a4ecc24906c5275e06885670cd6123425849d583ca04ea4e9c6af0d6a238a190c3b9064127462bd86e293670d7c1b181a11365273e1e6831c939b11dc2e449cb8d561ab422149658cd625924e4c4e30d21271e1bd8367112127161e283c700c9270e29b85b093830edc18e49bf9272129a4dec24904f526ee1bd837f113526e649c82f2936f0b844dac2df001926ce15080649363087418049af844a26b630885d0935719e42138884935319b410e82fa8ed720d43b549a787e6260417a49a58cda0bea4d1c6a90d9d268634186f48f8b1d5440587c4933f109c34484d4922324441f9499d8d361b0a4cdc66f082a17524ccc2c306560bc24cbc3c30d0e1bca190c3bb00c90c6618c83bf0cbe0c824cac8051075264e0d0806486330efc18c476f8e521dba4c8c3bd06bd263e16a82fa8eaf123c258471d8e3a1d5a392c7251001263626f8483094d1d964168764931719b417e498985ae261e06182fc930b19a430886d0930714e427484aa930323f43d7497f921a207a4bec4df0d2125ee28181f1028125e6440897783e2221a4bac33f110125ce336867311ad1d3e415874e92e320fc370496f92b21ff24b6c1a702b525ae1d486e292d304943c788410eb5259e02e843b0e7620b43e549658ace1b4a4b1c91d07e5200e402880292c316b44afc833106a1ffa4aec48d09a9251e4a3883e8f2f1ca43cb495b8a7207142d64959908220fa4abc6af0ccd2556411882092a715ec2d649518aea1b7a4a7c2dd001925362b386d6929721143c9c8230f25252642288230fc5251e42087ac928b157c2a7844292871ca43c64941891a133a49fc787127b20d43ae493b908220c249cc7270f1524de0628491096124d62a286c2926707bc0324931902a1942395c05d006e1ce4415872a925f03741804743809a0a02390c05d0e421d0a496c53f0b5924ae0ef81f300c924a620584a6924f241c41b47278e4e1f6a492c2c505dd248e140827d0416094a48fc1cb123d248648e83ee923f0fbc361891d8f5e246e41a88329233245440e4917892e199a48ac8410f1d244e1f789119042208c3d84715800a0174388882d0e751c4e00287150e25243e16182ee8f6b1ca43da490d906a1f5a485c00508761c4c40d87cc921311042b849078e4a1e22482c69b0d81240e4198901906a207a47fc81f11fb20d43c348fb816e0bba47cc35504f923de35886b3088523d60f481d900c923ce0f5840491e3082c00648ef8d0203c427284c291db03d42be839f0982193c18848eb89c613bc42d48e989b6138c46988e7882a12b2472c2b707d9) (q (ReplayFast.packedGroup 6 0x12c28985c707ee25ec0a1809301cd09ae23f88810a4e27d458e826b111e213c33d87bf0166208440f8ac9104620d441b87d7165518b6300843b8f9210ea135cb390d76126c2b7862d15f609ac0eb8a750c5a2bec3168b2c84d718b457d852716122c743488821104620dc54d86bb093615bc1728b3105760d0c201887f13ca01940a7836106be099c13582690cb226dc0c1802f0bad2cc631682e5165d2bee35d849b0ade0b9415e8b308c5b2c2458e8691103e20d44108823100220dc40e8841107e1e3c293892306420e4c54d87d710aa22bc46189c501660b0c1878311118e2a0425586950dc2007c0fe86bf0c5a18744e181c91511248e35d849b0ade01840f382bd009a06040c185190ad610fc23288f9124527d64fa847f10f12bd611689f093eb1aec24d888103e22bd457d89f505762cdc59cc67b10f92cde44384e90a4e2bc43488821104620dc54d86bb093615bc032887f1667053c1b0824904d22a4c0c149f590fa19ec4fa4a35946a017239fc80b0e7d27d659986bb0936220457a8afb03e227d41ff8325166b149c591869095eb2bec57886bb0936149c19089c514ce2c8c3488af5163d2bee35d849b0ade07c415e803f009a020c22d856b0a2a14642898183166a19d458a84fb15f52cd657886bb093615bc0c08b3389d2221a0c0c1810d212cc60f38b2f86860ffa596c6bb093615bc58e8b090a4e1a44410881f104620d441b87d71536060458c8855115e02cc5648b2b894a12ac10a864908161afc594c5fb0ba52c662b78b1902ea075c032824706c30d84331835a8303207c41a87d71042208c41b85270142060454084a5042a19241408b278bf61afa533c67714cd2c7627484ed10b927d62b78b19018205e4066800d136e27d258cc56f16322c74592c4650ad52c8e4108823106e2c8654d887e963f13a426f88da9427284c54d4b1d8ade2c642b5846703062c6e4ef827c9633146458b8183009e26da58bc5170a320d7a58ac6790cf622d2589c04d03052c4656a84ed10c2214c34a82c315b52c3e190886a961b0e4c5628321118d2c2e0418467009a15c2584c32b066a214a583c0b310952c161c58ab296070ef42024b01928a21aa573c4f715cd2bfe037872a95fb271403282bb08092bee21384ce923324643484abb8906137c55d869095f31adc2214af787260d72569c48309491f6e34a8ad283e3078c0f8856e893b0e4c30c86e088ff149c1c486030d8e20cc41a87ff1062210441f847f093a1f6c33c84df110e222c34a857b0dbe18c42d547db8fb6127435d849b109a221457ac4fb0d12109c571856b0a2a144c267449d8fb6213424e888095c7117c22d842e92a31a2421385d909ae1f7e30c8950893b149c1c486030d8e20dc41187d9106221043ef81f10a06127444286790906137c57184a5064a028409e814301d200fc2618af10846040c34580650bb20a9c2ef4af3819a050a24ec47f0a0607c424e832515e21a34083813d0282008c01f894f063a2bb61e083bf00c9127628181f10a4e0e2430186c7107a1edc3c6849d10fa1a3419e8107028204f401e80a1129e249418e8979876e21fa24ec5270712180c363883d0f6e1e344188841102a19ec1618a8b15c60bbc10c82171116127405b80a9000a1a54577871f0ca2178c3d588070b9511fe3ed83890a4e11fc2ce8aed11022bc443e867b109a25e457184db09be2214573c7010d0a162c2e3845b08fa23dc5734af1865621f2577c94510c52bb623f8aed11021c040f8833d0786100a576c7db10992bae1e983d500c92ba6083814095cf271437a4ae594822072571c60315c324043634adf89b6171c2c780648df31a444818a9a8def1be432d86f6921310fc4844787877a0f0c43f887d153619ec195890088ff22043ed884d0d76126c12a87870a4e221c274838908fe08542e9840b15be180c363883710461f6425184ab0c8a0ba43484adf9042207c4118835106e1f5c568c6c3157b192425147bf8cf60cac34847898906130a23fc5270712221c2748573065621f42938389110e13a42b9832507861a1c3c486bb093609543c3852709d20e24568831d063603a408380ff041200340128031110a180c33c84830d8e20c44198837108220d441187df0ffe1f6450884c3152215f42118433084a11b422d87bf0b6211fc41580670ee22af2568c6590b9e00c44a747898a4e0e24274857306560c9435d849b04aa1e1c2e985d10cb2194c43e83c3063a0c6c07f8235083200323c3c4650c2e11042b5457395a20bb43c38789106a208c40f88370d221904361456f8ae610f42b74add8c8e191455a4adb95a60bba56cc6950cee2b5e48086c2958f03a426947db8a4e0e2427680b3066a1f6c177864b0c9e180c53e47db8a4e0e2427680b3066a1e243c58823100a20dc3ed84a50c8a2b1a56acad106060bbc3208ad38f12284c3614ad18c8e24045014acf8bee0942566c15103092b2e162837305e52b26195899911fe1a42563ca03060512262448577097d2b1634a86e2958701345614a0b8caa19644ff8a0b158707840c54ac190561c340024abf865622c255ec0b3016e073a396c81b0e592aee4bf84a28fc71a0c33347258b5a1c943f14ab9830a060c28a84670ad52ade26a84d70926166255ac2ef127324e42524ab38d22207c41a87d7016e29fc1814ab18d36) (ReplayFast.packedGroup 6 0x20d43c687d714fe0bba233c46508ce09f22dfc7bf0a4e251449586950f7e284c35d849b0ade149c16c85bf162e0c942b8846508ce0a0410a81ad10960e2c05b86c31477249c17a41ad89da06b2495c7bf0a4e24ac4a24a178ee229d44358855016e13b456a492b8f7e284c35d849b0ade149c16c85bf162e0c942b8846508ce09f4123892b080a1c04430c86110ee13b4059838b15a916fe1ff85bf0801284e29383b7128b25e447d47bf8d76126c0f8833d0f7e0ffa47dca7510fd1efe172849b0d7615bc3df8aec82fb29ec361417982f605f4440894505760af457688fb0a4e05e45098979866a21320bcc1eb067a100c2dd85b702f2019247dc94511f621fa0bcc103035e05e409e494583d6149c4a283ff064a0cf44bc8a13953620f43db878d13eb24944f6c0b3109925e643f81610ae62bba4a2c1eb0a4e0e4c4bc82c50d360dcc54d883110821e641a7834d028a08ec4a2869b030609f413c80a10bf6085450b4945809a2bb22b9c2d907771adc126835c82fb05ec24d86bb110205f415d82bd07760c9419a884d00ca2bb40f8857287770af415d86bb0a4e019457681d70776251458e833d0ae715cc3828402928b075c35d89e508061c144bd85738d0e040c18e894f019a00f409c43bb85760af435d849b00ca2bb416c89ff07762c5c32a8a3b04ce15ac22f85d682fb05f419a832511021aec24d817b128a0ffc0f8884c82fb220435d849b02f6149c0be88cd0ae627941ff81f112f5279619e897b909a02cc56a837310fd251635d832507862bb40f387050811233626d84e9163e2c7408388cd067a0ffc0a0803f15d916d646385b510c1248e0598ad48ae7149c1e18aed03ce248c0268677118e0dcc56a8573014208540c1828104f2146451d41ad816624e20bec6bb09360edc16c8b170ad611942938a55042a05f41ff833d163a06b40508938835b05f42b5846708ca06b249cca81106a207c34886470c8a24e417847c984920032316c6b70be217cc31686f284230844333477187160dcc435462d8cbe0d722dac0b306e62b52215c3bd0e0210ac57e417d83ce05f458c426b84d60172146c6190bc1073e02e81cf04d71ce44158770835b060c140818182a228ca0bdc47f0a4e2204135817b161206b40c0884f09da02cc348828d1042207c4a28823106a178c41b87d7150212942558649090a007c31686be835b149c32386410cf606b441f81eb10d106065848527030229d414684ed10a60b0c42a8b0909be13b442d884b071602dc41f8b110d261c041de89e0851b1a445828821103e212c4118835016620dc3eb8b2b1501060658485270302214c4a284ed01661a4456a8821103e0dcc4118835115e20dc3eb8a8111f61f220c0cb0905ca06041a18527057a0b0c0f588fb051a100c38085bb166a137c276885509ae2a6a146c2c3072616d426d84f70d222074146882091f70af415d80650642053c1b0824d12891f2612684a5042a09ec3248b26830307ac584852705ca0d0c20483ff0e0216ec0c085b500c2017c1ee418183d60c8402681810f1f13b442641818a4e1a440c08821103e060c411883506aa23e441b82790bf6085435f8a810d2a02cc43045b5872627142da84df09da218442d88550d2a279454d45b585861a4440e8821103e210441188350f1e20dc3eb8311153603a442a80b314f212944608481133d0a3642088230f1e20dc54d885514f223020bdc8790d76126c0f881ad15e205ea0d6cb1515ce299a0bdc6bb093607c429381ad121229d40bd88fb10fa137c50987c882f705ec15e81ad13ea1aec24d852703e20aec14685b512f621f22dac7010d6a2b7c2da89a092f70b0c445869510c620fe1c580b715b50a360d68527160a218a0d6c6bb093607c40bd82bd057605840d6828d10fa2cd441f870115be16d437b862115dd0a360bd82bb057a06b435d849b03e20a32082c1050b1a1342215c7010d6a1a0c4f6428d966601920d6c5030d76126c0f883f907ea0c8403281ad0352171c4bd842b051a134434888f389be2212146c527164505ee146817b11e529d654d883d0f6e1e3443180b71249284e57388c08f930b0c26f850309ae1f2247dc691160a2084509886a91e71aec24d81f1080a1c0443e82c3111623cc41e87b70f1a218c1c588fa91e71a5429386c30716218a0bdc17b051a23cc380887d166a20fe26f85030a4e0b0c59084d7906221043c7883f110a21fc445869b0db203a44a8417b851a23cc2de817a89a3134432e84d682f7140c4a2824d0d6e0d841ae817b136e09e40128031087127d635d849b1212271419087c9107a1edc3c68863071602dc1778925058622ba3e4c52715362c04463838b07ef1a54361428d87ee137c17286bb09361efc1c985270f920a3445a88af138a1a6c54d88bb13cb20c4420883f0dc21de630c87778d122a3a146c3930a4e0b0c5908831107a21043db878f0f321e34187887f0d360dcc1a6892505da07fc14680b90462086c3bc882d0eed2756344842709ad1f2617286bb0f7e0c821fbc2e50d76126c3df85270d222084411883715362c1458785270d222084411883715362074420883f0f1e0b9435d849b0f7e0e4c28181f1030227141908b0d115e231c2ba82c3061e0c4434a86e1045a03a430c89d5027a0fdc2e3842b0bb91efe28181f108fa00fc0418b0b009a))) (q (ReplayFast.packedGroup 6 0x1ce639c805c8e371cf402e40058e36001238bc71700091c7e38f80048faf0b644ff479b8d0223b23ccc38314911e3627488e884a7138412944b789da12da3b8c67912f91cfe3068a4a8e230ccc50e46f985b227ba375c2d513611b6616586d883030f340c045cb8cd628c209ac2d5135104ce1518ace81fb220407e8133026a1a3c09a88630a8a02dc4bc8af10dd60f0c2e546eb8ee22bc444586950d8620dc41187d9094a120424188850bcf041c4ef45cb95e21a1c192887f153620f441b87b710461e343ec8acb094a12ac10a848308161754442865914c1135e54686c2826b218c2a288fa8267220409a81330f1e135c2dac38b0a8a02dc56a44d781fa218a129c48301e21302099c88102660cf41db83fe826703f4129813310fa1a5416181f110c5128639f805c8767001450d875084a7191c320867b10d207c62a2883e8267220407e813309d2222c58181798e02221a099c8630a8a2c1207ec88102ba126c17280fd02f20c9458483ff026607c20c0c6870d6a1bea0bcc0fd0f1e05e444082e50936057407e818103e2094c202870107660efe33b888a876703f40c0869110521edc3c689f510fd0d6e51a83b283e30efc1e08aed009a061c0c5809501ca057c004802d088207c2129c18102f203f444088cd04a619dc1ad83c307fe135c1b984a101662b7429b88868943128442e44d79186128629b89e486b72a142da425384a6230c29b897a84a71a4441487b70f1a1be44928537016621720c0c17901fa22040ae849b05ca0edc1ad417981fa22040ae825302f2060442988af09da02cc162869b06e6284c49288bb0f0a1c0442084050f320e4c4e2834f009a05140c3418182f203f43c7818087af1c440024271908218ac4b8417981fa22040ae817884a703f4440815d163a05e4129867b0d22207c41a87d704e2215446180b30a6e24e454884ab042a19242058b290e0909c633d85e70df1094e58e8853116e22bc059853706e62b7437c41f184a609e20bcc49b05ca2cbc099c179064103f6440815d01fa0c941ff8409026a04cc57841df8f3620d44214135864a0ffc1db8af081fb22040ae80fd067a10241ff83b702670efc1e08aed009a2b0c0c380c1019a057c220800d0dd628cc13c820f0d16176a07ec88102ba04d420283ff03e21c0407e887d02660b0c0c0887f03be0ea444541df8d3612840ef413394ce21f42fd818109b6137c138813310fd09c616188c70d360dcc26b86c08303172c43f4133875220ca07ec0fd026609c44848181030d04ce23e813283e307c4443887d07ae21fa4efc4fb133d2086125827a826701345618133010507c609a815d03e203f435a89df04e2062a382c53709d220820f8c881026a1c142024135910205741c98135138a299c53a81f1058a1a6c1b98a7f03bf0dcc34d82c5124a1e144208799069e0d340a2823b030a077c13d41f183e221fa53fc0a10942061434881450f3f1e7c4144a75826a271453381f1072617ec43f8833858a1a6c1b986c1106620f441a87b7103e1e34348892509430dcc05084a1030a2a6c0a2883d0f3f0d3c3c3c7b70f3d1c1635d870487bb1674382413583e20e4c030805f009a2b0c1ee8187014203040a2815f0a3e1e1c53a8701081204d42e14a75916e230c161869b06e624941a78785142f21043cc47878a6e13a43c341f183e20c8249cc53709d224e2509c3730cee179c56c49318d2a19dc410c9010d7d16fe085831c86b70b642b985bf1042014c136844302aa0d6a2dfc93104e216fa0bcc04d02f220860c58187005a05440724815803e1c36002821b0e1a20ac3ba45e78a8214bc1b982c5060602e4054849f06e61a6c1628691103a2084414884110461edc40a88370f1a194436082ed0402179c4854a018a6e12ac20585d284e3014c13845bf8b7e062c0c3827902aa05442f980e50886008c22e8082926309ec52a828104920934027800d088626dc0a886b906bd201e42089308b970dcc34d82c3065619ec34886f9060620744108829017202a424f884110461edc40a88370f1a194436082ed040217f400285cb0e3e1eac40349df81820334430c00d136e1f26124835c81fb03f43e489df00a6013c136886093bf2c6c0c347c9809a2b0c13e80c1019a1f22484c5bf00a603f42df8271809e09c4430c9b706c20d740aa8af88b7f061c4ef82788adf014c22140fd8502013407e447f8d6e0d7207ec28104f629540278247049209344db8065001a110c0a780c101fa125c04f442b8816128a1ecc24b04250f5e195867b0a6e13a437c43558c26182c22141f1809a2b0c0bc81df818228ca0d7c3d900c60f5a0bdc959103905e60c3835504f1057623f887902f6149c0bc888102ba25e450b85bf02ba25e429386bb093615bc15d82bd15da0b640ef81f10e020fec2158065035e04342b841df83be01922b8c4df09da216a086c68d021a0c72215caa310c107c635d849b0ade16fc15d82bd02ba149c57682d9162e15c422d81f108060c940d7842b10c106be2938677160a06ba0f8c4db09be13b42e38a0110b506be35d849b12122bbc2b7415d8b7e0af415d86bb093615bc0f8833d15da01940818a1314ea16ec2db813d035e146404a815c94eb126c35d85bf03e20af4576833d0805284e081833d128b0b64495c68b0639144e28b85130de91efe414881f0f6e) (q (ReplayFast.packedGroup 6 0x2e5e0578b9702561d7447e890d05e2007c52d4b97802a005c5cb4861973a21823e4c2df0f912e76170815106bd2e6e107825097330b0c1d0831093830b644e04b97937e0bc25cac7c30f992e4e32289fe972302ac1b882ee971f192c3704a27867a2bb418d831d046e289a4aec68d020e25725c6c2cd059e0f5a392c4eb0e4a094a5c5c9630d8d189631286f296ab0dfc1c18385114222444358b55044608745c4c00d16620b5c17e4b878cfa15ec36f4b858d82249c1764a4b8cfa29044ac84bf14961b7a5c1c92715352e0615382388bd30d3c046834d069e17a40a387690fa12dfe17e82f905ae0b545bec22900192dee596886896f3042c24a899e96ef031c1804b7589c22b4a4e1c4eb08e607244e14b7389d62a4248fc537123d2dc624b82d70ccd2dbe32b85ce96db151456c4b6989d22da25b5c37715b12da629b8ad696cf0af43a14b65868a0be25b1c17b0dc52d860c7819b0b592d6e1cc8b5b07dd2d7e3de840c96bb1a6c1bc893496b706341a743a7859603b41d34b5981621c4a59bc53715b12bee3dd8b3715f6259a5abc68b046a176a5aac2fb05f20b5c16a8b2c96a719c411282fa96a30db41b988a2969f0ea43704b4d87520d4230fc61f0dc12d2e0e383f2832b06541a74b43966221ca52fc5410c021afa4efc2d700191af62fd86bd14be175a495c0a112511b26426888912560c9419a8337065e21ec440887d0cda0b4417d89df0cda2ca401682d1150a0884345800d0132199c35686c914b2110a495c87f109a220c444892b15cf19a44d34a698c2221e24efc66d168e1b5454286ad135b183c22149a793961b4a495c4ed1112269c44086ff0e06222c44386770d2220744148669148225644a1892b10f602cc1628b3b05e20dbc10a89ad10f124ae334888b0d422a144ef888513a215ec5088393075203a443e833905a224aa4efc9f1084e1a244ef85d9046e18a24d3c4ed111219a4534887b01660b1458283670f160c0c39386450cee296c445840b0dfa17542e78887042a18440e589a7056e21e2534c8890cd20f7c2768b4b0db619dc350839b14521c2440e8829103e16744ac87b5121a2bf437186e114d218cc43183f116860fb40e383690fd621e40508ae6969713b444589cb0dfa1a0c44381cb0cd22a1436b860f0c22110c43c82b706d227ac488887d0cf20b444428b498926199a5a3c66d0da527de34489f688af071c38d425d84be097422b80448d47192435186a5089e1f425a2c04f00652d0e1cc81b707e12d0635082cb069d0e9e1d38310967f072c1f74b3d8cf2284259dc2c513212ce633d889e966f0ec41d7873a966b0b4419c82fa96670b141b3834e8fdf113c3f74b31818e2cb606c800c965714a42d64b2985a20ce417e4b2386020be41688344963711bc29a85aa889f129422784a68fdf1c643f785488fd72c2c39c84a10fd61fd42c18483131a1294227854896332c2c2c14b118d12277a587c6110cd21b5a586c1b703360492585c4850a0e1292582c0b315512c0e2bd80fa87670ecc07d4aa38d42066c5514b018322064c37141d384d6074a57ec6a107562bee30e86e095cf06140c587ab00a6013c00682d702a60c0422182770d561b5a56fc6190bb519463288844851b08b41464a7586ce29d256dc0a105f92b3e1cd86e2928f251c1f740e580120392565c5af0c6a1b92564c4850a521292551c3ad0dc52a3e27b84ce950b1aac30486d6950308ec1314a7f873629a253acaa90736299e4c083ee9497108c30c85d894930e8c1d2871a946b183c304844294631a841cd89d09437072c0de8872942724344ff475b94821d6a4ffc4eb015a14e425249f58d4227424f7c229149927962ec85df054e18a24efc42713e217641538629047217c410485d093a319f44e849b18e361f0c2124091890e03ac04849a9890e12924a5c94b0dc1264605982ee92fb134437485d892f70b54006497181b2062a4a2c2d7018e0bf2122c46f12cd00162f680050f020912484c6d30daa1aac3568615088523ee47d886506d221aa47dc36b07022242476c67f061d23a634186210bb1239e15988cd8bfa259a463c7210ff522ee31085f890830edc19e83ff14ee040c4a2483f849211fc221483585c20eee1dd8442906719541af482f85861fdc17788fd0f21149635c8524905b19bc333482b8cde239a411c2c705921c4a0abc6b902ae28fa231c4630969206e35c87e506bd206616c83cd102f1ad41ae48138d6a2642408c2bb057a2022405c66f0bad20261908065029e0d823f4c5190d721fa4402c2df06c51fe632c866509691fde16183108fe30b0c18747e98d7200343f282e106c51f960ac800c8fb3093422142538d02094a3d5c66d0dd51c7e3d5871e8f4f1eac3d3477f8f561dfa3b4c7ab0ed11d663d587588e9b1eac3a647378f561cda397c7ab0e5d01763fc805c800b1fe400247cb8ff21fda38bc80b0e2d1dee40d877a8ea7206c3a9474b90361d2a3e1c81b0f851eee41687ca87af20b41eb47b7905a1eea3d0c82d0f411d2641687488e6720b4399473990561ce23c1c82b0fe1081e3db82068ee71edc3c146519046194239ec8350e791d1640287e48e83204c40845ef908217ba048c84101211a9e41786a68ca32064328473d902e19422f7c8090bdd14463f48510840f1dcc10340918e8a024202ec74100b9) (ReplayFast.packedGroup 6 0xbb263dc3830a6e2e2a63cc88118ef0cb443e4c758332049218ac0cf05f10c3618a8647061931ce11a868b0bbd04be3458235178a04bc18d493f927e04924ecc6b70d6a18a241fc0a907ad0aa600489d9049231bc00489d900a60aa441f4c718012276463887c9107e19543e74c718012276412482a918dd2596357896498df087c1aa827e8f9f087c30987ce98db1a544e84805858629e2154c2490012276416f8053009a110c19089e7100a1adc0d287d707b6084c15482770bf131ae10e892e882f105c06d84b298d31b4423286d298cf19043604c65830a062403d805698c70ea44764a0391fa246c50182ee98c30b4c17e4c5f816a208a62ec6110d5a1b5a4ecc1550d7226dc4ec40a5814a26a240bc3bd102d0ee61dc8360934f15844d34c5b85f20bec16a8b7a98b314dc2554c5784420c0262ac6e3052e1b7a402c6b71009314e123827898a31ae4627c15506bd11fe2f9847e989b079c024818a959b030c0f28acc989713bc514426b8a761b1a0e8c26b03a12e6633f8b9895bf08b456f43658d6e17cc1b24c4982aa1492623c66f0b9d3116329865f019e0cfc17e4afb8cfe2bea49ec0ad12792aee33c8aba97230cd45c84b0586622c12048c0a501212f4e29b86950d8620c44ac8b8709ba2904241867d0af612fc41d880313a20a5c50881990b5a16ac03b89b085d30ae45e941218d120ba208cc121023130ae33e8c2a8c6b137431a4969865225a25dac68117692e963348ba495b719b456d463b864e18ea54ec4dd153925f6341897c907f0b7c41f4ab186f22ac2621c67913912f362758bcc97230b145c84c418cd2175a048c2cf01212086305882082b31ae40ac4b7f8ce22dfa5bbc2d716ed2cf626f8b3c985f1a346174a858cd22a1245dc6b11175208610f8820987f062c0c2804f02a2003261ec3ed07e60e5c0e6871a927b151449e4c21849a0d8a417c081008118ee1b3863a90371054259463b872a20ba2f7c5fb0d8d11ae31d85ee84df13ac29b837f1245099e025800700620094133826f06be020c235817502b505660ac82e10016001c220881b18420d8a61dc07700ea18fa61cc0db186f03240064c35866a21ea619c6090da124a632689290ba930c633284ce985f125408584d8985b05440c44c2b8af6274432484be9853217c428837f10ad309e34a86de984b01240c14ad1921a246c5684c239236307e29386c697ff17dc1b2411b89ca046a504c2170e25068e3018a188137026c0d147df983e2292174c4270eee1f7c26742e78a6e0b9c17486c714122a425d6c1c50a722eb208dc67d0af6046a5d5c3a913e9048e30c863e823f1abc5ff411b8906046c091811f17562a4208dc4e50a6e16b43fe87ff14822434508811b16e92eae5d58a1098430a841284c1f8662232260ec57f0dc52eb65d685ac8c6b19f42bd8a4112b2284418389d082130b74576806502120c722f7c2450c6a17ba60dc1cd07d20d340ff82850e29068e0d181109833034428084ae982f162435986f4982b0b6c11a831e982704f40118140982314dc3614c0f91020c9c43e4b1f963e220a606c54516e9302e16d800c93030d9c4c04c09816e02ac42c4c078a7e2582602c38b06fa233a601c695155d300619883ee97ff0b4c1af4b638cee0cb451483a116c50a96348881f1236243429b8a9117fa192435e8b6884270a84152821296931acc3428b48931f19c4110898e930f0b5c19f898697fb2a3435f492f8ce624ba296c52d0af216b25fdc53f07160cd405584ef15a92f7e27786908a6714cc5ef4bf98c961b02513c68b144d2fde4818a1897eb0df419984e90a722aca5f9c7af0f6223f44aa82ef0c8e1a425f8c071146d2fbe14485b10b5a01e40ce871a97db19a42e74beb83ce2faa533c55514cd2fae0eb806497d327c45c0877694cf15a4221495d884e25724fcc66f13f10476039806f0b5d046608c811d14ce0bba5f3c21717ad2f9634b85ff0d81239e0e583f283530ae430088e6821f162c26784d10cc2125408781a90de9277e16a89de92fb109c4be4be3839613ac29b85ac8987193c261496f8dc625bc2d64be1814a02c41eb494b8cfe177c2ec822d0c32252c3f84bdf8d321b0a5eec6c30d82115429587cc97b70fb41f98ba3073a07344b34bd995060bb4057882297af1cec38d83d71046028c17749bf8ba2173c10a840b137e0bd25eac3a3074a259a5e8c5fd17a12f4e15988e712ce2f4634b86c0979f187430d8966953b120c29b8a9c979b120c0598a9092c32584361492d837e24b25d6cbad0ffd2f2e04380f692bf1afc4af85aa9793088c0064bc787060fb25e2c2db0d1608d4191496992d21fda5d9c4d5099e06ac049810e908b18d4122869d0dc11e563ca87930e8a21145d94bc38e721cc40224bbb8d3a2eea5e0c483097d2efe1d182b307e12ef604780f697771a7c4b34bb9819e0bf25dbc5510961287e20b8a1e848b11cc1224bb581e2139453c864f09812ece260864913a12ec621184c4975f103438f87bc92131ab42a886d2912324244484bad921a12925d5c90d0fc124f60de84a5127a04925d4c0cb01be00323adc4c10eb604925d3c1bf02492e9625a85cd0dad2e8e1cf8ba183720fba5cfc75501f12d561bf836d11412cee1b68b549557072c1988aaa94f702b42a28a7b16b9260619883ef13022cea5cdc29f1735)))) (q (q (ReplayFast.packedGroup 6 0x27442f583a5177a201a09bc50109f6136c09b8cef10ee2fd446c41379a06136c34888271006207c486881d12b2290428084fb060a04545a8813711161a4441487b51796220c348881d148233e43e288dc826f1a2c26d8305022a234456e8aab13760dfc16c82a911ba2a4c2bd8d0915722cf4212800d01d21f1c3e1804f026e1d640c58d070b252d466818b511116140444184db0d2220a43da8bcb103a290427d8305022a22143e2c57b1a122cf421287c5011d2f2e1d28ba0811f2f2c07b808f060534262bd8bc096a3340c445837b06ce136c34888271006207c486881d12b2290428084fb060a0454441887f110a21e42bd8483167a12fc21287c10f8e1f0c3ac8d0716a216b422483930a521eec34e89d096a30b64357835f02aa15cc5a884429857209c401881d12b229042bd89d118562aec2d5869d0d3e10942238b949a0f120c0dc83e517962744564844f0d3a1f3262fcc5f05d933b6295853b0bca33b2682c04f0019259638489649a070ccc43d4c158d1630524ddc9bb11560e0c4464d0190f633fe1bf8888938f271c4508369111933f62b48051031533ee0dc85ac99f31a545b44ce599ca21ea67bc6af0da133be442888310c615ec6774cf5910a2f4c4414ab985b203fc0a8809f026e2ae2677c48319dd33ce05b869503e2193c0be45e98d1608dc1e48322826f04dc0f08992832b06542f44cf1804a00c421943bf82a2027a08cc67b10fa2e5c08c803b077d33be05b8bac807713ec01d4b978cf22212044c089172d046608c884c99db33044b345938a4e16b2215c527085500ee08384270bce2de44f889d511d2124c11b82350b260034032803b088533ae066803903c204ea674c66f143d0c6619e81db046e0c62673c6b51739117e22f856a99bb1084113880a83b707b40ed80649383041c4e04b45819a2d1266cc39d05660fb245dc24d117530463208c1099a71acc20d4b6f8d6a2dba60dc03902852e5e0dc8c1a970b00fc0324b178aba2c5a5b7cac30fad2d4630a856919a5046619a8118821f13dc0874add85ca2b745a8837f11792b7656e88ce951f2a3c1be836710d52d7e46e837311812b761b388c4955723241bf88d6951f22f41b8886c932f18242eb49818d6220b249cc4b1085212d2417c3cd05b20c8a380c41513f2172c51a467588361752323c4950ccd046633b8119111619e433d888510fa0f0c32387010b16278433089808c8f191c41788828c8f221c33a8bfb10c613bc33b888b023219ec43e86450c82191c05989390a6e2dcc10a8ab5140e0dcc1c4883710fe21e435f86b5147e053c37c85fb16ce0192417c679110a221c33a8bfb10c604544174675823219dc445867b10fa222437f89970cf2221433a83c30d521bd42c884430cd231a24cbc6b1132d289620585ce821f109c08749fb903e246c41489430cc219544928a9b014227ea20dc41b0885273e33785630c1e268a4cbc621132d107651285d687d7159420e41198c8a191c1df81190cf22204442858b170a220c27683eb06fe26443c589070e4e20dc52d8c67081617ec5b789818cf2221433a89ab151d0fae5c2888309da02cc08c83bf0cf2221433d887d1102045444486a90dfa27841c983cd10fe0d9c56e89810a4e0faa137c2d9139d04664438881170a0efc441826f1112191c32281cb09de2e5c059867b10fa33644c88add15562fcc3c5853507e6293c393807119ba296c08c8b5e99b31aa41be837b06ce218c43c887f161e0f342b485550ae6110a08cc64702320fcc14481990e412e1666c888911020dfc5c2482f891a19bc20a84f3084e10d42178417105d2e163208647133627e410a85fb170933961b3887e99b30efc33a86791356221424684f3099e1644213848d19b2158c671c8e9088533860cc812899bf0a245eb4c05841208e25f3c2b711cd2abe10c8be6912719045574479891a33620afc183031614640af446780a609e4233802d0315107e4dd88cf0712224a209c613083d00ee01d841308f210e220ec0db083a12ba20fc227083e174a471cc0510ea0dfc43648d191a2238a58bcb1708853376059833114c5008e01184ae99b712b401784b0936b025c4da451d8a3a199a3edc7db05d93366279882a99af153c66ac49318910c5e4f8831713a9334e38486d499a3105425744498b5a11242d74ccf91ae21d4666c5650aa6110a665c5510ac6110a664c39b06ce0fba3cac57b0f29331e15b8369198b0cb41ca83ec998702dc55448e586f62392660c1cd197f0ae41f94cbd865e29e265dc387121d32e638f87c6996f18e41f6426b8c0209aa65ac6010d8d32ce02781888a8f18042a386c694d719c45354cb18c061b020b3c33f14e105960b381650b5932be2fd826098bf317c17a4cad97c21faa655c66d1953033c64a4ca7809e03340c54ca5844208a4651c49100193286241857b1759327e1698a6e993b034c17c4c9b841e08e21f5c1b10d910f861f583e112dd29be3398a6e993314fc1c68ad8992f0b4419d82fe863f03fc18f4c9585a20cec17e4a618d1a2982649c5610da9324633882251559323e0e68720991b0e2c29f8ad898c70b2c6314c8b81ba19cc594410f8d0a043a644c9550d21321e1bf8a18990b0ad44b34c83866a312a476c32705860e844764c81866e0fb2511c32d1446247450c4c7f8aaa110a63ec2c3064e) (q (ReplayFast.packedGroup 6 0x1c245a34b9991da027c615848d10f6035c40d4b5180c20f6a4ebc88509c62d42476c9d7011e303c43e8885074215ec2718c4316c6207432489151482256447684bf0dca08b421186190bb9275e0478c0f05ca027c615848d13ae21f468088891732206a5dcc695074220a468f87b515b234545b14b99814203444878863120e20dc60149d7813e12340478c0f1856275c43e8863074207141be83ef0f5a24545cc80e9133d2d065e78bbb0dc12c7e37286e30d3e2f3a57ac483090e03e24d4c0a913512b1e0d2815a922f0b8448b49f585a62ee20d0c6af01820b840a88b9d06c6093412381a1030606140298c7e937b0b840a88c210885264e3578b0f0aaa15a402782270e7e110a04fc881011e027c0e2887d11060e8429c84e9065a1a4440e8829104e24544ac87b510060fc44ad852d0b6215fc422828705161d665c7830e8d270b4c3088a6b16fa08744de409f90c633bc1d0809f1106221458f832d1325027e57a80cf19de220c196809f111233e41b6838310fe04066488878813f19b419684e90d22209c401881f121a20744ac8a17122a033c1d08c2b0d2615d404f8ab90602197c563409f819e0e8416b849502020efc04f875910fe05145a0469387421b8c50686e50d26192434e869f061e27d414a85270b5616b42518447191e1f42563c2c10cca2b1c1884d1384460c0257accef07420cb457a8883110a2c7c4c94af599de0cb41d0888310f62adc40e891515ea1fc2685c669162132ce0668cb28bd300f42f44cef811e21f2618c65f18610efe06083be985714046154ced86fa2a7a4d7c66d135d32861c28ca0997302dc4874c8f8372323a650c92107ed2d4643e8885111215ec5a84c2b910e023c63c808f110221f41d0888309b613ec4c9888496db1abc4fa43bf85c20efa4c5c2d313150efe08083be96a31a545b14b4599721092552c2e1077d06860d083da951f111c2514a7382aa2d42505c5df0bb208245c0495785a6255a234c0751a49015e0c586d708d2015a4e3c619045a17724c9cab7103a29044ac8d0913a2109434e869f18561f0429a87ba88bf013c0c581830066146422f496582a22e74330809e8f8b22cc67c88b88eb319c4535830110f208a41108369001a21fc1dfc495077d1d562428586811f023c44545e98832089c5a2459381a22a921f0c9c70d5e05ee36986d10aaa28d209bc481097d023e047888682630e145b6408f811e2202097c5210931023e04780a1025e0cec06180cf01a6035c09888631106221458f8ca0825f023c0508d0310f604dc4448d011a16220c06880d5018a218c00681c50a7e0b6c0978a03072629ca09bc87b1a061a2c04780a1026e220c06880d5018a218c00681c506fa0b6c0978a75072621fc1f78d2717e612342718884826f21ec681808f014213a455b8bf5103a20a440f808910c625643da890d10fe033406082d90d5e00341548d23025d04c60838c150019023e098808f05a20cec03e888509c605ec09b888907c219cc17e43e18d2a22142bd888319ea14dc1f0417b910a138c19d82d1026e2224348881d103e209c4ac891b1006344c4418a0b0ce6300c5dc8862811f340c43d87c5110a15ec621881d1052207c4ac87b51236023c4448d010d2a321c1fb8ced184d023e681887b0f8a22146218827100620a43da881d1482138c0bd857b02620c1408a85930cd6259443181c506fa16bc2d68bcb07de0fcc03c85270746128425887550902023a2c9c7c5110a138c0bd86af1a0621ec62188271006207452082d90af604c41828115110633bc6848483142203a44fe85e9084a2e143e087c702761d640d885928f8b340c09887c5156e257444147c590f6340c098881f1236022443f87c51112340468583f71106149c246866f09611f1643d81311326218c5fa8a8f1105022641489430111164e2c987c481132aa40448a1c956f13a45144a8f8d160b642468d2683ab053c0ea499385b21abc4fe868d020e109c55b413f86d62a3a03ec68d020e04fc09e807d1325349e357866b0ccd349603c85ae903719bc40d4a05940a1292691c8791a460e4c1bd86e31a2a1efa691c649094a348629389f49a3f207441489590f6a1b8c2d1c5a307dd2cae2bc8b2a9a3b19a42ea4d138af6344a68dc36b06ce219a68cc8a706fa21c2676cbcb18aa33b2044c01b06ce0b141cd86a1103a20a450b87b5069e332404483ec811f023c2604d178666342a687cb3d15cb2b943484a7186662fcc1f64a0b86760b445058a318ce629c2505c81d12b228c441388030af6235c45f8d0f070a0e0c293886f112a033c5058ca89a2b16841f74cf38a8a33ca689cbd30a6e343a688c86f191a235a687cac51a1b0f942d64d0b86fe33e20eac1d5030527d633489da82f7340c442887f073627d40bd8a28962705445898064841f0c8c107835c951f2a3c4504c078e1226125dec37d10c92d462aa818482bf057c0d28182826f19b464a41319102221c44584fb16a204dc26d81311112221443186950af607141c28c06826319b45de813119292ef619d8c151779341e43f8ab110c52ef63368c9516fb030c069800c96a304dc19d82d10ce22ee2569c36d0d362da255cc22116f9236629c80b715a504de4408137110d23460da81c10e35029e16480a7060504de09b887a8f8b16b422485290f75164e4ac869d170e) (ReplayFast.packedGroup 6 0x21fc2bcc2d3016a0c021f0c4eb064a2cda1edc16f064a1aec36d83df011e0f6c4278b1d02622b4c425885505a60aa45988a6a82df010c0b783e1042a19c427585370af22b621f0c16f0d76010c10a83df0db6023c1ed884f163a04c4569884b07c221520b7c33700860f7c36d808f065a2c74429867105a214dc10a816f05fe0fdc0508837140e12ac20585d48af328e459d40438db60f7c24d8042843b08740064471929228320b7c38510960e0c59d816f014a213a237c4950216134a021c043066e248a1f0c0a505f10f6e476885e8087023c02183db109a222429b89fc87b7023c021884d039613ac44486950a6e0c8e34880a792de207441488270af225643da8803014d099627581cb0d2a14dc19b869119f22074414882712b21ed440189d713fa029e3f480a6847f15a446a41f78fde2a32021c043110d02d64318879014b0aa4598404392460cdc1ed892307c2023c23780a50a6a14e429383a3074a0e6c1c981cb09d6277441487290ee6010c1f182b50e721cc40fb812b002202d20fbc39b072602c402280b590fe19b435782d306ba1b5c11d85fb04c9010e4ee88290ee61ca429c852707360e4c0e584eb08e2010c050812b00d208fa021c39b07420e4c0e5887f00ce209c40188290ee61ca412a866d0d5e0b4c05a835d0dae0c04021806d00d211fc10585af02522e6c128857b01d2018c0fb818b10d221c4346832288e313ac0e589dd10521dcc39485350a72149c1d183a507360e4c238812b047e00460088bc288e30e941d187390e62149c1cd83930162011411fc87f016b19b435782d306ba1b5c11d8cae814b11bc49183db07c2072c1d2839b074213ac4ee8829103e209c3948773121a200c0528b2b0b5a16c42bd8a8f08e20ad4039806d025604a407d87510f762f8411f82610bf619b405a887e951f072c27589dd104e200c1d283a3103e24344148729014a16b42bd83a114921d4c07d889194c602c4395812888df0f8433683db073611bc29387090da61abc448446f924627f41edc923039613ac19b89dd103a20a441389590f6a200c1ed8b2b15050f6e0e584eb066e27744138803165620744ac88290f6a16c423783da950714d41ed47a78c922a3c350869d0d3e0e443d387d087c3011c4548923039613ac19b8c4b104e200c59588290f6a20744ac83e107b60e6c4508a558d5e34844fec3a50742072c19b8c4b10521ed45df88271006207c486872909d616b42d880a50af611cc524875301f604a409280130e550f6e1f882b907b5276e2aa8cd49247023c4264047808e220246ac60f0dad217635786d28fbf2f9464247c5823a04a23bac485090e051a39fc6af0552110c4de8d050e7d0f8629a846f0b610f6e5df83f1168215fc565428b8ad2096e30a86d6808f0b9404780470516216446a87df1556235c0e584ef19060f6c4888d111052207c41380890f8a0ab43da89430e52246c40188bf05b22f2c59f8c8713b617ec12d8215112a09ec52a8743048e1f6403286b913f90a2e023808f05160f8442e88df066202cc58e852d8606086e49186910c9e0b1c164852f0a8220a440f8943121a246c17a8a5b003e208c56087cd0eea2f9410d43e187c20cc405984eb0d2214b429a87be87c3345c42f428b808e33fa053c28b0dc1011e0478333008e217446a80b3163a1a444148943160a230c0538a990f7d029e047885d06662c74348882912862c14461837b11321abc60340478666023c4a3869107c2011c29380a701122db445f49ed80e200545eb49db8742072c19982ed15062f6416382c9015e29241eb807108d21d445818128814f14d4053852d86661a4440f890d10521ca44a181cb096e2adc4c840a78a4e0ccc348808f01122db442a40478666023c4a3869110521ed41f08bcb104e200c3b789430112276c4f6885910de072c59f80a7122214b41d1804693db0ccc5fa8b070f7d276e199808f128e1a444148827100602243da83e11796250c4f68859117e072c59f86af122216c41c983a107460ab45f7807908da22cc16c835f02aa276c44a8aaf17b127b6199808f128e1a441f089ed0f7d0f861be83e110c52a2600a81fd15112ade32782c70592296c00b8bae9533149c5b643e186ce0f8443f49db85b21abc4fe86f900ca0aa42b98b9d06ba110c006861504ce1d0a1f0c6af180e19a417283e093af1a7c2bc8d0d0dc5251e2778b1d10b1244e1968ba317ca32145ed4767882a2a6465284b28b47168c3c445a7842e0f5c39d81cd056a27aa047c08f1115168e3e084248b3f2b7c370444d8a4e276a12cc66b091e2eda0b7cc61167502d63848cf6808f16c45f7807918be128439c87670e62052c0b6816f016a113412c804687b70cb434a83a1177228a41ed86c30b3e169c4a38ac487b720c441e89590f6a168c56242138f920d8c10981a507b523b61c18cf8908b07f411843e18e120f823f4c57f19f50a2e1f885b1051621123cdc913156d023e047888684db060c0c2805304da1fa42b5408f811e22021f5cc710cca19842478491001a0d741f587d88b270d745638362813f2a14221408f811e2e6404f89d6852b07141c283ee813f2e64476809f185633bc442887b0b26218c0e284e30af60cb41d08c4316c62074413864b0d3a1a7c48a8a4112b2200c187879b0dca16bc14a82448b2719ac2c985670cc2))) (q (q (ReplayFast.packedGroup 6 0xa9627482a495df04645774ab382322aca2cfc66d0b3d1d9e3378766802301a40084b05871633ca107c2db041d25a608c8968860704641814b038cee33e257cc67d1a11259617089648c77046431d4a1f8a02287a09fc161027d255e336895692bb13cc4ae4af38d5e0d7a449c3851125270619e89c095a7155462e49bf82322fd23fbc1190fed1fc608c87f0928f16744a340478ce2011a4cbc669132d20be343882e84df1a1c1374315867e0c52308c2d518d50a7e14f8c9a88df0414237837d07022134569887a88df056c08282d90d5e0c7c021884d0d1619a4281866709022bcc43d80b715f221e45878611130a2fb42e889bf0b6e106410f84df001a11bc4424af98086140c18f82b711ca29c43d687af09be256447e888505de041c325895095e70cec3f44ad38cda0cec46a826482b70e8443e839b10fe056c1c981050086292616c851091e3027c11fc669047d219658788648e2b28d436b45118d5e218c2b083db86be19a411f8a8507b512a6054825785920bba0adc15b074221f20adc39b10fe095c426837d02c20e4c082831f02b620a440f87b5121a2be41be80b712860bbc16482c70c9e0bd435783a50746292438a8ad3043212a4138caf310f1056e16c81050d5e0c7c02186db0ee21a4444284db0d1629842f38317084e2de43bb84930b1a27940ad8bfe84af0e6c12b887e826b04d44d289891791095e1c98105109a21ec16c86af0cda0cec64a835d04ae099406988f082e312843fa827116321b7c2888bcf0a8605c42554511890a14c42884af9857207060e083f295e7149c5874ad398be275c177417188a605c2138c64915a507de0fb86e3161a09c2577c1bd19d92a0e05984ed0d2220a439489430f6a06f41be84b70606290c00a8a8295bf0c7c52280430b3a06f40568acb177e03c407684a10fea2c643718b1f0a862a32569c44f17752b2e0de80ad02492a0e1638aca94ab18ac50c4a45838e0ae41f849f581d21e224e6c691103e246c5e8896705d2071c488461d87060adc52281a2820b041444441f78d3a1a7c0fb42718dc21b8c30e87ea83ef19240fb410593ea1b6c1ef870706fe0c7c021859d020a2954138883715061e9e4aa852d89da1a42138c37f0d2a0c7c6438cb704e21eb2082c37f063e0414059813189da14b2082c39b10fe0e8443e82d90726010c4268105056e21e4098886303ca15cc6288aef139a110a082c84d074221f41d283a306fe1a5418f80430b3a140c56f81b10262074403387a709be2214213877713e2041415380648f4f0dfc34a869115b2207440f852712b2246c2e18c870aea18ac36f41318086140c34a831f02621e9c26f8ad310612b7e0218503063e0fcc48887ad09be2b4e4ac888514bf041c4a849f593ea222252ec55f14b927d634a831f07be27d408a887b09da04c4348881d1052207c4ac87b5121a246c0d18a5f10f219c4112857915be21fc050839b06da1b8c5858ad295bf19c459149f58d2a0c7c02186db10f6213433889f500fa04c43488863103a20a440f89590f6a246c37086e3034615d45478ca910fe21f41b68cc50c5f18bc50c407d8ce2137c4428b11067601f24fac39b074221fc43e833b00fa27d4442886309be04c2569c3ef0dc206dc0e38bce82df06dc0b7499185862642565c82317ae08c465f4ac78d5e33dc55b860d15561b4a557c6af155d2ade2ae86150da92abe36886d318d21824555c54d08852a662b0885c951f218c2bc89bd043a153c24b8c48937b218c43c8579016a26f410e494990d2223c154894904460bdc00689bd937a1d86616805312dd115e0de80ad0ec21e9a0c9c19303a108c60db845684070d34101823095071a54418883d12b21ed43708ac507da0fbc30e81930572074252ac37f0d2a02dc2a281f10f4e3284501864f058e0b2441e8837038206d43d78943140e0fb417a84a90566007c38a49fd855230fa23ac4750c7d275e00f8822937b153c2af896f95f226f24a4c86916ee2dec5564935818e2dea3b0c7610249247648e87a69267157c0c54923807a2bca18fc337063d23b648d87a6863f0c7c63b48d5931208723f7cc0f10f50c7e681884d064a010c18f80d30186263c006431f8d1619c416887ef05fe08dc18f8ab88fdf140c499813d0286040c5c2407d85a213e4083807d182a2df23f4c67104ca262455c41a38706068a3d3c38512691e6e29786c28b3f255c132898b0132143e016800c87c3222400686af04160d72191c48309be12920a5c50f090e052a10ec8790446087212bc2d101fe2624329831c8087010c443416f838e1cea053c91512b2167c631408f82c20aa45a1404784421742021c6db07be126c023808f008605bc12b88510646029c12b86db07be126c023816f11560e6c450808f14aa2142191c33710a1095e36d83df0936011c021816f07c20c8c19b80a7839613ac348879b103a20a441389590f6a200c1f88b2b04ae1fa40568a83104e200c40f890d014e1e9c2d847e9839613ac4138803165620a43da881d12b22a0c40f890d151a029a191c6db0645113600f84aa87c30e6c43f86db02de0c8c444866d0d5e1b6c1ef844d13f90f6e0aa844286470f7c491426585a626920b7c3df0db6023c24d804702de0994428416f8a6e1a540b7832507b6072c275832307b605bc021821507c20e0c1c286710736) (ReplayFast.packedGroup 6 0x1de61a4839300861dec1da87a9016a1de4250477b89da19ec3bd89ea8f3717fc3c382e88f2b246c2ff86c30d8e2b4434b84510e311c7605081008adf0b4c431871d110e07a42b7477b8d22207c48d85ff0ef61e1e2a08cb48ef71a4440f891b05d11de61ef811500ce1c76431888b10f21ad467387d7043a2d92349c2b9122117fe34c879a8b73275c521456f90c621f443c8c510ae615bc0c542ab8d6e0aaa2a1c6b7184114c60638964885f0e14217405787be217c6148057070a0e0c1b6884b109e029442a451188e2130e05c84ad84320bd2238c7131046085c51e446f884e229a217c37d11550f86253864f06050f2e2728952879302b45d6431f81e213942bd831e8103106c2564041911e0aa44b7800c804b105421a842f01020104012899a86a3028c0468124863f1e5453c847117690aae2f9836284ef14ac30385ff0fa109ce297848502f9084e35c866684071ae420d41f9866206f40558a74834303c40d040a78cfe029a0d0c915148206820fbc53712c1056e0ad84b0835f036c0c541a1898629e20adccdb186d04be0788915025e271c186414d8d5e1b5a09fc031001904d606a8c1a81df15942a9896e80af0db41c188551922213a021c057008603bc05984ed15de04fa077c0ef10f5010e021839b10fd010e077813500ae010c09f80b310f5010e33b83a1008604d4082887d0726292209ac05701de04d42768aef10f504d602b80ef026a0e941d18677150621ea09ac33110f503be09a80ef0cee015c19b84ed0d2220a43da881d12b2010c08286bb022a126c431887f0ac20e6c35086c90dc206c431983f0826b03bc33b8057066e13b434888290f6a29fc43f40ef80ae0cdc33b84ed0d2220a43da813501de041435782d3008619b408a86db07be218c2b086d703f204fc0508adb1646053415b83f10362062c0c2802902a200345ab8344829b19b44318a99151e26f42dc8a72827f015c19b867709da1a4441487b5148a20744ac881f121a1ca4021859d020a1aec0fb413581de041433b80430726056a077c1050cee015c19b84ed0d22207c48688290e521ed440e8959008619b40de80ad15962efc074814d148a0fc456f82b701de1abc43e88790d162b1c4428135161d03be05680ef027e2dd20a6c1050726047c0a286af05a60e8402b83370cee13b43488829037a1ed4021887d0d16068425c814d07e60e0443c8573162e2c3a0d0c49b02e3042c4ab415b85a614420a6c3a50cee015c19b84ed0d22207c48680ad105206f43da8bbf0ede20744ac80430b3a255415c83e302e104d629385b70b762812097c67f122a25645c78a788217027409741058cee0412061c10b1549015e33b86db063e041409a80570f6225540d04057863e04140ad80430b3a04d4061805710c621340f285610db60f7c0d7887d029a20740d0c7711a1622120a6c87f0d420b2c0d08879122a285c4ac8c6315fa1b8c370822d00ea1864672866d019e062c0c287ab1586013c0a2800d06a22ddc0a6823b0405068615b83ed00fb0da443f4057818604d40ad810500860c7c36d83df0426213402b87ad0f5e1ec448a88fd12aa218c34881e50ac2136c03e887b0fee03a4139837b034109ce16183df05de02841a0813c80af213436d831f008604140ad813507be09cc0f2856103420f7c4728056834321e40d082a9194e003202bc56103ca1aec43d82d30cda033c02b8acd03160c0401483e084e7030c431420384e60aac03240578d5e0b4c33680cf0dae062c1808185005209dc0a78b5100ad030e0ad831f0186084c1e482030f5a1ec448a8a1712b225543b8887f05961a8436c8afd03be2a8c3be871d069e023407c43c986d621fa101c2130186056c18f83ed07de336443f81b50426056c18f82cb0d42080c40e87710c661b8442487970f0e1b641a781df011a1df438e80f88407245450b88d10ef6077a069c0d313bd077e16586a10406318a061c043063e1b6c06187af0f6223f44aa8691042601f443d80b703bd01f603e884c842704d443e41df86fa243a0c9c5fb150104fe29885431681030e09a815b063e030c05b837d07da0fbc0da813f1092250c487887c827f0acc15c837d016e010c2ce815b063e18cc37286e10c961a7c18184df118e160a061c84d027e0e0409a81050db60f7c43d86af0cda21e411280c2827f056c18f83ed109a041415b82ad10f61a4c43c40c385a62ab406180d3001a0924109413582b60c7c09f81350f5a1ec44ac895510fe1dc435086e10ef2221209ac13f026a010c2ce815b063e064c1728ce507da0fbc15c82b310fe074403a86a1058a1b8c0ef8b5a832704d4426810510f632ac431413f826a2134082804305b21abc288886307960f240f285610d1619a42818065150a08fc333847d0886146c2e04135820a2134237813502b60c7c09f83ed0f5a1ec44ac89550d221dc443f84db110a1a8452f413f820a0c7c0c9887f0f0a1a844ac86330dc104d60b088fb027e0cec168866d0269064e15b887f0326330c43d419386760b4433688d5134901d61f783ed00ea064a2d3c2190b4d10f615787de84cf10f4133483f817220fa577c33115dd2abe3348aae835b0cd40d648d989ba236257cc4dd15f104fe1ef813e93831a344e04ad38cd22b4a3e7c66f0f9d169e1bd85a68fbf0e0c3ef49138706244a133c05f04cd)) (q (ReplayFast.packedGroup 6 0x138433c86930d22207c48688290e521ed41cb82d1110e072c5f388e710f20a243f580a114d51fae270812b131a005c39543c987921bf4430816110fa138433c86930d22207452088290e52245440f83970032010c1ce80f104a61cec39087fb101e03c4486867909c2120c3f585850162142c12f48618cf21384348881f121a20a4394848310c222dc4ff886890c313840788acb10c5203e0e5889082e305c408f480d8516110a1e4c80d0d06272c270848307261bd4379857507921f7e078856e8793272c45b87df079221a2406c6830cda272c1c986f3182e090e63482428fbf19b45a386d10be2299a39bc66d134d1a4e0e386928e472ae418046c981b2218202ec4ed00ba22120fac6fd134d01763ad805d10f60e4c4e589e3072a0d243ef81f48ad3121425241f5872621f4168866d1396278c342801909360f7c08a88870ad207d439b88630d92256c05685390aea16c437a863d0d9a28943914569901a15a42aa8443101e21de4d78878901f0adc48889ab11d1203633689cb0dae1e0611f86091692110a39bc7ff100224344aa8863110e11ae5c9869084871b442f8844280bb017443d416d8b22276a02ec16d10fd000602e87810e361cb4095846b0486000401b416d910a1cdc0b687df8396221a0b6c0190e661d6c1c9811f028a221c3ef80ad02d91f7e169886318a21de6213823f19c51db61a2898a82db05b43b68a0712aa27fc32289dc88d712843fa8ac90256161c2d7872b002e129c324864d08d51d6e00c88888e6f006439983930be6278437e88888be70b4c46e86fd0cda31a436886d306ba17cc555416d8a7205b2399c6a90d6a2312321c0b3066204c62768302803300641bf80b306620464098407f833a01fa309c19118e909be1a3826e872f06640ce856e8033006443d431789ee0c5a131c5ff1215097e5f08241971a190c39e407f832206643ad40478166264427080f1127d0066021888b008e195435986b100fe0e5c1cc8443003229640fbc61310f1011e021888b0d760e4c1ef82410d0e01fc1b6869b072e0e64023870b0dea15d444384ed039607da023c36d008e071c12f8263066e09ce3b8888484bf011c0de858b04bd098e40f891b0bfe1de212fc2d110c6006433884f7084e0c5c43c80d9128a31cc00640478d360db4168833709da097c1f989110f5e191448d8a7b0d82218c2fd860310f229ac0238b3084bf1a6c1b6833709da097c5cb8691103e246c2ff86c30d82150415c88cc84bf162c16882b710f213dc18b8b52848301fc1ca887c847b0cdc414881f0f6a246c2ff8bd10f0e259c1748b4a80331a6c1b6833709da0adc30186c1107a20dc3da895507e61a440de8645003101fe03f887e80331a6c1b686c1106e281c41e8773038e05bc399823d04c6097c00c423d8d36090411e8be104e5117e1c182b70c0618fc406880f08af246c4aa8c670d21114e33c8ae51781088e28f896c80ff0b4c021807f070a0e0c11186550d6a227443b82a901b200340638a6a81b30364689422380fe088c1f3c38510c5088e1c9822305a61f245ce845e844701fc1c1887880ff0b4c1c9804308ae06c40de81cb0e6e23541ae845305a60e4c0218457036206f40e5873711aa0d7c0e381b7069204541f38a37050601fc25c809b10c60b4c46a8b9d04461f2422fcb2d14d5088e169835f029e2e741ae889912a6223a03fc1b1037a072c021849b10c60b4c46a835d06be1aec6288b9d0fbe1f2412688ed0fae013447d8b43001a062c1118b2508be01fc3a148fb91aa0b4c6288b9d0f920d7412688ed0fae0134006844301b224ca476c8b708862dec52e47df829e226444b86850b1623ec37d43e788ae0f9c1ce867b036e13b4348881f123617fc3c389cc8e6f010c31c84ed08ae0f9c1f481cb038e06dc1a4804311da19e4348881d103e290448d85ff17ca23843ef8a37051e13b433c8691103e246c4708be50bfe20a43b981c7037a1cda4a9c687041e255a476c043111623b422b81cb038e06dc0de81b10086218c169839306ba0d7c12a8349022a2e740a78953116a236c04d8687146e083c14189578266003403281810de6036402485b70315254e1c9893d110d1cde3e887370c06006249ec68505a60d7c0a78c5106ba162c37d82a311f717dc22180650abe11ec27b85c091db13b422b83e7038e06dc1ce867b0d22207c48d85ff17ca259c470c5410ef5235635a86b70d72238444e887708860aa42af805313fa061c04a8b2c88a7238444e88770f9209346288b9d088600342af805312e1097e2a0845309450066131825f0032011222bc33708ad11d62fb8b9a80b7016c14b84749093180c5c547df80860e7c12987ab8b0a1eec3f9477b8c0e1b1a321c643040a0c4a22bc4ed08ae1dec1f989110f5e190448d8cb08ef70adc22b46398d6a222a2b7c6791a1d115e1a4856f09da0cdc22b828907e624443d7864111d9115e276833708ae06642a280430c720ed43bd87a907e61e543d7445788ae192449e477b8a8a02b41da87a90f2a1d740958071094118e619b839f0ef515be19b83930c720a241ce83f30f5e246c021811509da24443208c1118ce1b0c2fd85270ade0284391840b0ce2173a2b7c3df0add09ce139844f12cd1de65e8878712cd18e638e84ed0ef20664092875d0ebe293c48d87b1104e0fcc348863918cd) (ReplayFast.packedGroup 6 0x72c656816e80ff016c02ec4e1002219e4156869080b7016c03f805b00220f7c08a84ed00ba21a422b888f044a2ddc1a28c5a80ff22e402ec2cb0cf613b40088a2b103a20a440f8915142e1ed44868311061e0e9c1f783ed01d6045c14381c702de1c843b286a3069e051c3ba85090949016e008805b0d6a1ccc47b88af088a13b4515882900fe207a02dc011047a016c02e85fb07c61bb410e887511722374276826c843b00441cb84ed068e08721cbc6ed05a600441cb88b510d213b422f439789da0e5a1f1c3cf00220f8c43a88b911ba13b433d83e911be12e60e58a9e87d31a1447a858b0de2335c2f8844308ba11942e243e38bf60f8c276821d00220d1e33d8a2b103a20a440f89150f6a246c4f383ef07da17fc36386c100ce06dc1a343e3879e004427683e90bf60e5e008867b14562074414881f122a1ed448d83ef07da17fc36386c1036e071c1a3c5410c961a5c187828712cd08f600888c5115e13b411e42ad9052207c3da891b07de0fb40db879a80bb016c276801107c61bb402e887511722374136ca2b10521ed41f783ed03960e5c46f405d868e087402e8862843b004425c405d85a6004424d821d1456279c414881f0f6a246c1f783ed036206dc156805d04d90876008804304390d1e43186ed05a600441a388b508bf335c22f8457856e180c1f687af08ae1ec211ec23d14550f8e1e7801107c622e41f484b9848622da1f4c8b50d0a21a416988f50b161bc466b861907d2117e4478949055203645c443e9856e180c22f83ed08da1ebc61185c487c700445158829103e1ed448d83ef07da06dc1f1879b10e90f8e0088a2b10521ed41f683ef03960d1c46e88df0b160e5e66b82b713790d1e1a38a2a84db226415480d9009a1d0c5a188f904d90d1e008823d90521ed41f781b719b208f210ec1cb0a6e247c1f7864b0c821a643d687af0f6624543ca880306221fd45f180ed0b0d016e43184ed0022016c45c88b5043a090e0e5891f07de190464487b0843b1a14169835d116e162c37d82a311ea24f202dc24300b501fe3da891b07de0fb42ff81b705d1016e008805b07de0fb40db8a2b103e246c15b879b1135017647085ff0879016e3d889551455011e2ce87088023004400cc0431115004600880b306620464172801907260f7c08a805d0906138402381bd03960f9402d868706061a441608829103e1efc4a1890d07c2113c2dc87ed0a92141c2b780e9068d016e02383e907ca072c0e381bd002202cc198805d09c20464241807f0eb6010c181869105860b14414881f104a21a445b8943121a1d0451b86fd19260f8422785fb0b721f4c02d4047802202cc198805d09c2046417283df008e0d9c34888290e52049407480f1043a21fc08a826e843b0044059811909c20cc4348881f121a2dd4293837b0eb6272c587888e808f01740088331008e138410e405d8eb6010c276805d07d20f940e581c7036e0044059833102321a441818829103e209432782c3058a250c486874114b6113c51b8a43081616e410a87d300b617ec620405d8eb6272c00882e5072e01741bd83671a32225c4608393173a144a1cbc01101660cc408c83df072e01741b383e313ba20a4394887f022a0b9409280e904de21f21f1c39700220cc408c805d06ce0dec1be875b139602cc1ce839f13ba20a441389430e52200c4cc84b7002a12e443f816d07c512e639584730b62149c43243e38e5611cc2d8852711e1017602e83e2872f0e4c3ad89cb13c600441cb84b906fa0dec1b388731132230c67385138552264c00644b9860a0f8e008821d81660cc408c80430d220c0c5f9821d07e50e5e1c9875b1396278c00880b30662046445b83e300ba0df41bd869110e62264414894313320e5c10a8659051605b439f439786ba0d7c126815506d708fc221405d80220b0c02e4347868e0c7210ec829058a0a24394861317e212da02ec0b306620c0a008c337072601743ad80110906138410e836b1a36219c45084b90cbe0b6444f80f1072e2b2c4548a130eb90dae10e805d06d608743ad84b90cb207d4454801109c2197c33c8691103a290448a82c109060b6444f80f111de0c4c211822d0bbd12e610e805d09720dae1b588a089730e4c3ad80110cd2126c25c89cb06be042c3f143e391860e5445b421d8d0601743ad8011043a126c1c984b902e221fa1e4c4730b610dae1a48ce4802321ec02e875b00220da6431838110ed004602e875b002208761b48876802321fc008868707261d6c24d817100221d6c1c989cb05a2339c0fdc66d0f02047e55c85d080231a0c43f8393003201743ad836b10fa1d6c1c989cb00ba0f941f183df073a0e7c169835d18a2047c0a784ed028a19ec348881d012220a4394881f121a07ec37d8575104e200c3b9823b19ce05843368887089216b429386d70bf60f2417e82650142085410e812b002209821e4c115068907ee33685f70546110c145813303f6082c3f180650602120403380a107921cea1b5c9cb0dfa278c39b85f310e20dac46043c987ae04ac00b84a684870b4c364405d80ba1d6c121887a872f03c44e584e10dfa305c37a857504a61f9c3948acb10ce28d4649424389060e4c1e483970ee2207c4868243110e27fc43142438d0e19b44e586fd0de61b4c2898242872f0f2433681f5072d1fae1128878872f))))) (q (q (q (ReplayFast.packedGroup 6 0x184c149801515fd0e5e29f834683830c4c187819901f10016137801b07521b646318a0f0dc2021c0fe8004836b33642a381c1073e06d20e0cbd10a66151c4b382e903810e4612182ec86db1ac4312436991560de44334349823219e4453431f8d422d3a12fc8010795094e29b867f0d2a15ec241831f01e21c9412983b1075e07243f387e10e761e5c4868b730162097a101c6b704050d1e301838d0d8d0c5e486891b09ad0c36154884e859f1a5433b881d1052207c4ac87b512361b8431783ec859b1d9c4cd822117510b262bd84c485730b543334197875a0d3c0cb86e283a30ae415981d0855b2f94363853b0f9906d629983ed07de06d41744291864211fa143cbeb048e0ee2137c3ab069a0a4437041f1812a025c2a1416f91fe0bd2094c4df09062cf425f80f3168903d626084bf01ea26c205fc2c303e1004e4138803039613bc2d6819d066e20a439484a10f521fd438d874b0f8616c440f891b103a290403c80010b0e05bc1bf836d076a03c40928129002602fc245842511dd05be36386c308961a5c4b34079839613bc19b83850a7e08f4473828902de207c413891b100614cc36386c3125a16c42258697033a01e44b3416f866e0e14277823d11ce14fc0e58691112620ec401816e847b1ebc3d8891b12aa224c3484223847a0b4411186a9125e037411f8a85021e2e9211ec2230d0e322c16880dd0ce609bc11082870cc2123424782ad082a2a8411e42ad8ce60374168868704460a1c2478674850f12d44c08cd30ccd09be11180dd0ce609bc20a84b484df19cc248800d045228ba136c84d09ce221211ec687101617c438586f3055a1bc2111c2230d623332111c2d1125e1a1c652882c843b2ae44cd421b91020cdc42642098d62199a0fdc209041a0c6a0cdc19b0fed07d61688339063506460c88ce082e31614260416d873a0abc5e3410f891e110a06cc60b0ba1029616e85be81372a6c4938924811f119430b407d8f9a1a645ee405983fa1c32000c019066e000402c8ce5014a0164000807d10ed00461658cbc800302944e5805900021a1c16c83cd06be004404d808f1436036410e408f8136072c008800105b20f3405289cb00b20f7c08a8c51011e278c454837b113215cc334880c81b31bf455b8c170dea20d4111409b8022000427683df022a09bc074887b023202cc528852c811f0b641e6835f013609ba008c059014a272c000849b06d20f3416c8b9d03f6043a000c0a5011e00040b88a1a8003023c1a484ed00b200440b681f50436071c41487b507e20364056837d113e000445440d9802213b40e388290f6a0fc41598a450e52250c40e891501b221a210ec1f5177a22320fac38106f6219a0b6c4ed002205b413683f082db04541ef80a50692023c3b680a100b205b40fa887d00030ae415984ed008628ac40e8829103e209c394890d1006049407680f1000107d610d888682db0e04431408f814a272c27680590022023c0e581f5038e207441489151286086c45b88a901660dec4028a871132236c10a816d047e1cfa10dc171014907d633681f5110d023e04784ed0022071c40e8829122a1ed44a1872907e2291415980d910f905c637e8aae81b313b4008887b016625a425b87f115122a1a047c0a500b219b40fa82e502c20d2435d84ed00220f7c08a817104aa0aa41c887a50eda028406c808f145620a43da8729148a0fc453182b301da12820b8c0a50cda07d417281610692272c35d801102e20fc43d889550a5a2c540b6877882e313b402c8011056e0acc15c88990722223c3d187a50cf628ac250881d105203b448a87290622298c16782cd16b1029644480a50d6a086a052c0a511120f9c02c40a5911201640528170843701640b8c36d10fd029602c80a51a0105be31e85b081b3058449a40a58ce2016468082d302e2036415483df022a029417e8345079a05ba052c0a502e3016443c8383111101ee0c4807b0309043e34383cd02e10166021888b066e016207dc28707d9016602c80fb021e08f433488aa82d319a445c410f81f613b443d81190166086a07dc67100b1016e0568c0c80b3016c0de801100b213b419b82c9043a0fbc33c87b101f61d7c56580e9110e1bf446e84f712f9016619b805b037a004402c84ed07de221c07dc7b112aa1ebc486846a80b3016c05681bd0022043c18284ed07de08743d787b10c8a19e43b5890d0ebe129c2278acb0256005c20687b90f7a1d3c397803700b201a407d808d02d10b260de8011043a1904164410f80b606f40878b150439043e08a810e843b004410e83ee859324741f7405b866e08f402d42ad87aa165a121c2c3058a22ba02dc87b10c6090c02d89cb00220ab434382d1110e072c1f787b112aa310c442864703f50ab62768011110e072c1f7826d8f622554515887c83431a040d0424380b61bf439b8862847b02cc08c80110479016e02d801110f60464059823d89da190c538852d058e0b24414881f1286243452183e1056e205210dc21b0c8508763d387b0838f1a445158119113d01fe0cd858480bb2484360405b9112016c02e807e82df2e74006407f82de01fc443416f89da0044121407f910a162c00884ed08ae0b4443c8225062e0bea02dc05b00fe22e407884e1002228ac2b7881d1052207c48a87b5121a32f418683ef07da0b3414381b7038e) (q (ReplayFast.packedGroup 6 0x1b5c0c9835c80df049403781268f2b13b43ca464785ae191a025c2bd00960a023cbc119154d1436480850c8f2b0cbc51545118cda2cd222cc4a90a2110de33584fd0d9d0a161ce83ec846310dc22c843483ff0ccc1b382c5103a20a450b87b512860d341f683ef0e222aa4051828503fe08c400d871283d307a4032477d86420d722aec55d088514361bb8904869f157436741df85961a840ef834f0efa14343e58582844b19c411285d087330e645d0478b865e312a3c1c38514c91e0635a89a08ab304e40a1855909f2100c1db81128ef307ac202472d8d0a162c37a470b8d6a1f5a384c38b0a7e1f6a309c4e711a501ee35c815500f51346281810713e2109c26882370c251c0e28f85988dfb123c2a5882a88c70b44345866686533194231818883a71a24246832880df01bc0e946ed8cfe2202003c007001608aa33fc0431105148e35586ad083626b45f640e182c2038228ec2c506de0c0a218c47d08610f062018409078229da28dc51b0a39148629085230ccd19f623e81f30b8d184e27d858d00ca2e1423e8436827b25dc09e42cd83960b32194c4270e11094e28189770b79001633f8004802f06fc00b41298d0204a20efc3a903bd03d634080f48237046c129429386520a4a137c6a104dd065e35081968be70e2c2f943e387160f8a164c67d05910c7e33f831e896f19fc25b459d86522642040c1cb010115b62ce856c8ad716742b545c98b3a1c2a2ccc59d0b31165e2ce85968b2b16742ca45c78b8e221a2e0c5c1110d17162e288868b87170c44345bd8b92221a0f7c1ef110d07ce0f9888683b3076444341dd83ba221a2a7c54f110d15362a688868a97152c44344f189e2221a27cc4f9110d13de27b88868a07140c44345bb8b7a221a23dc47b110d11f623e88868b1b1634443458f8b1e221a2c4c589110d162e2c588868b6f16dc44345578aae221a2afc55f110d15762ae888688ef11dc443455b8ab6221a0f2c1e5110d07a60f488868ac3158444345b38b66221a2acc5bb110d13fe27f888689fb156444343eb8dfa221a0f5c1eb110d0ba63818886839713f4443419180c6017c40440af8cd2183c52c40818cc21aac356808080fb0e2450a403786fe0cc408c84ef0d2220a43da8cc10a5614ec0e58729103e246c488846b00e201f417480af0e5a00dc0c843b38c1a22ea1adc5d913ca17c42e7411d85520fac0ad40a78752029a00acc4b1052250c051882710061ca440e895909de04643768b91015606fc181812b05ea243c32582c7002a184c1d9857b13a2047462a835a8c27184c60e443d8d222b64414881f0a5614ec3da891b179610f23bac3350666215a3b6c4210ff2202c2938b2683e307c451980d88ed7075c5f58a7718a5117e34484271765057e00380cd009e057a03dc07b1366061202ec69b148e117c02e818d03a11d9e168833905fd1d7e28087668ebb19ec348881f1236207450b89150d2a0b2c1bb83a900e61b6450c85ff11c206523adc1ed144d1d3e10a899a8b0b0e2408c858488af204453b8269029e115a3a5c37312091d0e279899e810319ac66580808e7f18244fc47398d160b6c33347378142172a397c6690c12268a395c6691865131e2638cea86e30dc4179449d846a2d5c24e831a8e4f0e2c60145938016092415485928e4b03c41d783b1039313140e489b08e1b19ac0b344678a6e13a457043e3816e151426f848315690d6629f83e3139105d622d8465009e053c0ba8a7708ce0a0447c824706b20d5c13380648aff15fc58085ac8e1313cc26746ed81562e9a364c81d0d211b161bf83028d530e2c48746a38a8a02dc1c586a305e61e2c4838727106e2a3436246a38c96193c53e46758a7e257a321c2d3102519061a184028ad314bc2b4463d8ca6177a317c17506c107260e487c48c4b021c2604131816604c21d2c37d0749187e2ba8ac4812b02541d545858d220c0c414881f017202a44a1891b0b0917ce2a284df1565122e34d848a800b1a8400245ef8d5e210437c81da8b7f089c2eb45b9876e0b641ae45b18a6e26721f0c0b907c2007c17a458588e20eb22a4c4fb15d1151e2048403057a0c82299c4ef066a04640e5837b14ad0536335814c8a270b141b982ec850f053c579427d89de0c0a0b9cbeb050e091c0b9827c8a0f123427a84b0895b02bc25644d78cde028417a89070b9e20dc2f741998cd62532038c33305de0b1c17a81190396049409583ef12220664038801519bd12e640f891b10521ed41c281b4896f1a844b5448b86ee32c20d9c2d3102d03b607681b3024901ce2a2837915b1005e29c832f09da19ec056852d103a20a440f882712b21ca44868803025604944c18ac9151a16b414a807301da005c223840d0f721e0c39c870f0b0e0ebc30f42958a72265212fca0704bd08f62a2832280f313bc03c823d052911ae27784b888bf0d3c49d86c0835f013c0d74457850e061a225c4150ace3062222ca8508420fc62e5844287d326c426243e786aa175a13bc6c304ee1b021d2c1bd01560cc408c8a2915de0c0c4888829074a0e8c16389430e520bd44f6812a87c7240c3634257803a1032051c0a304ad098e25482628797137c22943b995ba107c1dac2a9152627f21d6cbe511c217fc3e643ab8a3e29b2149c0f101660b0c08c87d50fba24544a18729100a0c4c1788127024a) (ReplayFast.packedGroup 6 0x21441b9885e811719ec271857b03260e841d883af00d60cac348881d104e2564401806d022a049c646811b0a7614ac04581b102ce16ba045c67b09c615ec035832b0586003c348881d00da0454079849b024e25646138c8d03260e841d883af104e200c08d853b0a56022c29380bd077221b205ec4e30af6064c1d083b1075e19ec035832b0d22209c40182c3103a01b408a8127191a046c00780f309362564613853b0a56022c1c4852707520e4c36d83dd080a21fc431845710f1022e348882912860bb4348881f1236207452083031432006c2f287d10e9a02f4045862482cf15ec23984c117762e1a093c00f1111046e03b81cf0b5903ce035832b058619ec2718691103a209c4018a41001e064c1d7857b01e6235c06984e30d222074241857b08a614d42948959023610945c387c10d3a1eea08dc6dd04c2201a079c06d022a01ac195867b09c61a4440e88271006207c48d895903260ea41d0857b184e323408d8207119221bc45f807703c6149c1da889507122952036c06b065619ec2718691103a209c40188290e52064c03680f302ce2162079c11b01e501b633d84e30af601ac1958691103a290409381c9104e200c0c9881f060a25640798c27191a081c03b85270742215c1d488551096019c33781370a560e4c03680e912ca1a5448d83af0762091209bc423026e24e2122c61905ca177412285af036206140a7806505322cba122c46d048a17943608389109e0aa40068cf1035e013c3b5420794820ebc1d883a10af60c2c0e7848908922f3a036c67b09c601ac1958691103a25642bd80f3184e186452089150f2e01b4262412780d60cac27180f3191a19ec348881d104e200c41487291286064c1d480a1121e0e240b3885510960c3461c40f380d60cac33d84e30d222074413880310521ca4007819302ce217a035c87b001e049c23484e30af6049c0b28193075221ec1d080f3001e0e4c229856f00d603a446788c510ea217c2988ab90629059619787de824f03cc43d800f03260ea42718889024e0594103832f01e21e2c035881d14820b220b2c16510d621bc1698a3082cb059445f867314de1404332841713bd081e42c8855193e212a093c193074221ec271867b064a1a4440e8829104e1ca44018167038501ae33d857b09c61a4440e8959184e064c5208309104e200c40f891b10521dcc48a869501e60ebc1d483a1061601dc03581270a7614ac10384bd0e7a09862f58b950849081e18984250f821f1c3d087bb0efe17b42f286c1071e21141304167948215ec39240f3801e03cc29f888881e721ec10383070cf6138c3488827100620744ac800f03260ea41d0857b0b5a06fc0798c27119e231442f88d712e60b4c0b340f383260ec4271857b0cf6081c348881d14820ebc413880300ee16b40df83a101e60c2e1d783b113610c1e33d84e30af6064c348881d1482209c40183af0a72034a103c193060e003c1d783b10cf622242bd86950a7e081c3fe87ff12b2246c613862b0d7d081e29f857b09c601dc2d5820714820fa2103c695106218dc35f4165993e220a08dc69503260ebc1d883a10af6138c33d848302362f4c29b81650c6a081a0b2c5370faa1ff454880770b5a05940e7420789c61a4422988271362200c03b40f581be1112069c077090603d2007c193075221fc0c983a903920e840078215040e19ec27180d30d22207c4868393042a21ec33480af0baa17444cd84190c12220c22188d9136e09966288862840f21fc13281c392ea2132069c00f042a07240c983a9064a081c33682f904ca0bec0698854801f07240c983a9001e0c940e18207865621ea0e1c79b1099003e0c983af076215ec271867b0d2220744138825148225644018741001e2e1c324869f0d3a12fc4d88077084a1f043dd844908aa30ea007c67b09c615ec0c98691103a2904413880303920ebc1d883a1001e26c4079c4890981003e0c983a90cd221fc33d84e30d22209c401857b0326207452083090dba245430c830b062618c42d781c300d616ac293862b0c6603cc414894307261abc007823b06ba197c33282d30bb2292c241887b150e028449c8882801f1abc33d84e30af6064c40e8a4106160c244148773128607241c9826110ca2e741ed865f05a60b7c525800d0c9a120c00782070e8e266443d43db8d5e0f6a03bc0770b590c2e116830b17621772260c61b179e091422485ab0a7a073a0e4c193075e0ec42bd84e30cf60cbc078878b103a20a44138a410e52200c0e443098c9e0c242604469865e0cb4192884d1102222434a86710c6a20c44c386e48327064c195887b08d2120c0c9832d065e0c942bd84e30db62204426870d13a218d442387d50ffa1d1457c8423084a1f043e187b70d9214a429a85390f9a218c2f18c4513c91c3642686a10e1a1e6e3f4887e8e1b1a5444446c9894a128c2d5844704ad11a6234867108d2064c195866f114911a60c9832b10f6064c197832508d22624426446983260cb4197832508d2210c48d86c9109a222444086e5957228e418a8d068d93213444188810e1a199416a8a1f001911a65d58c6d111211a444180d7109911a64c5887e8327138c33d86c90af6138c33d8915148225644e886e5141a192430c830f097e01b611684230bb901ae035806d0b5d01de03b85aa824f15ec23441258d5e))) (q (ReplayFast.packedGroup 6 0x1836375887881df03bc43c40d981b221e22a1c54310f111d612a847485170a2c43c45e98bd221e2305c2551375181e65988788bd7264c43c441f84aa107a2f2cb6f10f10aa615488788bbb29ac43c4413882621e21aac35510f1173630888788b8f208443c45c18f9221e2133c26710f116fe3e788788b5f31bc43c415984aa05622d4c2551735168e5a988788b232d9c43c45738fb221e22b7ca7710f114f6420887881fb03f443c413384aa04ca29dc57310f114c637c8878809b013443c426984d221e215dc2bb10f1093612688788497092c43c451384aa185a13ac27510f113d63068878894f182c43c404f809e21e2124c24910f108ae12a822a857f095415f425184aa094213fc27f10f1014e0298878889f185443c427b84f621e2140c28110f1089e1138878857b0af443c43db8c0e11c41ed44458d361112048c38904c1007e05986490d3a129c227801f012101d603a819d0f550cb61968a2a86d30da443c44c789ea131a123c24710f1131e246893719b600320cdc19d033509e613c8878898b22144e0887e823b047443c41f183e22142185c30b03ca23240ae85c2823b156c08e43e787ce21e223dc8dd08f2235a22bc2d518ad08b621386890bbe1ddc11686190eb10a3648a895918c60a34370439999820e6461e82b30e3511465768400887b11ec2de443b82321a44412874110521ed415b8a5711ca06c41c985c50dee048e2368122862719ac18942cf99221f245d4427794520b3c40f891b10521ed434a8677087a09dc64783f2859f0e8c1674163839620aa044c16306ce022218bcb0f10f108c627e86d68077140c33e401d923617fc56b86c715a20c5c34b8451003a10ea011c23108ae19ec1a48023113e2294000803b10a108c66818a291159008e6818a29115a115c33c867b0692227c0e9846f09e616444748c7316f2110c20d800d15c6008c11844579a061a420b9c15d0e0a115c2fd817301f912ce19784b30a762daa259c37707520b2c33b869b0f160cbc40e850d097e245450b84c485c703c45f085a2812f025c171442f85861c2203ec60300fa28f2207cad310f108961128878843f087c43c43bb90363344247846508850e865c1851286d3272c4c2416d870619ec2718c43097e20a440f87b5123605b4489853b0ef50c8e62783ba81770c8c55d801d017507c627784e709da229c45281f109fa11e20f8c4ed114a139c45384ef0742228c0f888ad02f2131c35886b30886155c20741f1915613b445284e7114e123426d86770d2a07c4415852707ee20c44ac812083e313b445284e7114e13bc0f888a1085e0da20f8c8ab09da229427388a7091a13bc26d866f082a122441584b30ab6155c4338443071a07c443c43a189de139c45384ed114a0e84433842f8ab611e21d0c4ed114a139c4538479085e14c445688ab066e13b445284e7114e123427785270a96155c1fb8443107a1ed43c18a7f0742228444f82d90d6e1a34416453189da229427388a709de136c342858b08de2502294c6b513ce1bea278cc5500ee1cea26ec5bf10f1124635a83bd0de5112e29f844a890f0f3c1ae444b838a2e2a1f8c4dd0945005619a8014862b06e40e6873a855b0cb45d142198a52128a0f4c4a3090e121448541d993961584587418d855a1b04238864b04320bb208fc1d903d1043e248811e81eb0b14350867706560ea43cf86908103220c07a80810ace122447840f5815e220c07a8415031a036c2b38a8510fa272c345894f021e0c5207ac88301ea02bc2b383050cf610542258479031a23ac1a5887b01421a4441489430e9e266207ac0f511050d46036885a86972c2443d40f391a603cc4594153913e01ac45340f5939606642b38a85047e037407a818d18ca106c2e6815312f624ba0c6c567150a0fc2053c6a1014d052634484271295024648587d101221da41a58351031a0522265c29f06b9131e27b858b0e5a19f44e244c5832a1b62260c67b065e2f7a0d3c51f034e165a25fc6990a562b5a25ec48d09e212c2244c1cb0df911ce66c8cc117a209ac4b344698a9a2b9a226c9a907ae20fc2268998873f2d841cf8310879307341e440d38d561caa043caf50b52169406984a5010e03e222cca73019a26da22ac6210df5114e195867b0272050c07484db12321fda0bdc66902f511260d38702888b14fc56b443187d6273a20bc2df0ccd0016002851287d300ac01485d487b71a5c34c87cc877315d42e043b593960c521d8c0e913ed0eb65c285488283120c2818061007e05044958142833f067c032438f8cd20fac2b089a286e31adc304819884fb0cd413e43158cd2199a149c4eb05262f320bdc9cb02f50c4e2a88a20861b120c26e857b149504f627f813c8617079427f855b0b850c2646c80b713710c1e2a685c4828301945c281ef0862050421189f481130b141cd86a1066619dc40e8829142e25643da80890dc609bc03a41639052250c3da881d142e0ccc664830702c62aa2183c6a107362cca17ac2c506e10b262ba8c2e856b1a6c54e42af8e6e0bd20eec1ef03ba0192130c829103e250c122c91b08b20eb2103c4cb098d073e1bd83330e220e6410b8713032630f20e4c1ef08fa171a0c9c2b5055e1c6a0b3c6b501822e744f383cf07a20784589412793e2275411680e90f2d046e161832b0cf6139c48c8cbc817b) (q (ReplayFast.packedGroup 6 0x116467e844300c62a141ef8561008e05ea031c0cd00f6116467e84430cc605d40c486e900c6062c0c186cd06ae17e2031c0cd00f6116467e8443005200ac4cb402180f603340318113031a06140c5814f02aa0084015859b09f204ec2668434831b033403d888102b2044c16f806305b2197c2a785b30b6e06342cd81d5099a1de40f08065053a0a642f041e180c208e42ef415982b20c820eac65f19d60c840328779053a19f20c6c0cd03560754010813a8227018c440807b019a0b8416c865f02ea162c2c7817902261de4248829d00ca33ac2d98c4c80c7033403d8659031a078403181e504470fa40c541e582ba2222031c2d9019a01ec44082df0cbe116467e8443036611242cc85950306018c0c881ab004208e42fb813b099217820f0c2d310f506ce0ba86ff031106360a388828313198c32c862d0da105fe281892282eb279c0acc3531849051e3328659143d04062e486f48197089c027807b019a060c1ab827f0316146423284a7088501ee065807b019a198c32c823f088615540aa83e90311032e0f1888103ca0b4c0f182d90fde01ec37381b1019a04044458105028e032c0278247044e181c13f815501dd051e0d881610a4e05fc6678147048e089c14d862e828f182c15b8848820307940f081e30dce198c32f89e7020218bc15185c90de504060f282d303c60b643f7807b0dce06c406681010197182c43d81470842032c3018888828f0adc1f987af11fa196416087f9019617ec20e4101809e091c113862b04fe03be0fb844281bb046459c40cb856e222463d888280f70b4c0f182d90fde032c373824f0cc601ec2fc81e103ca06c4332865f0b92129c06e888b0cee220430582b7020a244426d8ce9110503764f3836c81971b9c127866300f602d630485f880f7188c37340799162010c459406d8596160c3f987650f76051c2f68b4c802f222405a8017111501ae077807a802f2134277832500da005c17b87eb157208a40658881067221f4338807910fe13bc64c886305ca01ac442849502b2054434a86770c8e1adc22180dd1106037e301870481bb159419440cb870609da03cc4ef193212cc1bb887d04ee2ca4440401780da19c4192884d09de28a440e8959122a19dc00b886301ba0c04556866510fe175403c8b230ece21f203cc2e500d6221436c84b701d215d4269842909b1005e33884ef1452209c401881f123601e44968ab1193214fc440857b10fe2cd4498810110fa17ec00b88830196037c0c6800c80db19c4192884d09de28a440f891b0cee197c0368301014203741528863110601e45588c990a7e032c06f888110fe24c400685fb031901b632d8671064a21342778a29103a256417b87eb15723264431806d0d122212036c6950cee15ec636806d072621f45ce8b2910fe2b3c44040b58d0602d206ec3250142037417b824c816b2224426822311020ce443e84c1103e246c33d8325072e02d443f8ab110c605d43f586710366028406e824d854a220a0d9c67116ee177422b8663001a013c0c183fd04f22faa0bac84d0446220419c887d0982207c48d80b510fe2ac44318175110621fc34d833910fa19ec19287050bf61fac3388b77075606cc05082a4836716444e2867116ee18342ee800d0cc6013c37a83fb050105d6426822311020ce443e84c1103e246c05a887f1562218c34d80dd0b9a1fac1ed85dd0eda003205ac84d10fa1ad41de80b510c605d4167888282eb130440f890d00b6005a05ac1b3048e09241268643077a1ad41698161189e339c5f580b5088600340ba8470872f19c4444887d0982207c48d839710c62434277848b110614dc2d8887f077a339c3018bfd01422ae455645b186ee16c2245c88910fa130440f891b01ba122c43f83bd155a339c55c4223909a0c941ef800100f20d14441822310c51a5e24684f310350f9e20a848907cd19f614c85da836b14dc363415b83ca218a018cadd0062238a08fc5270a7e12bc068c0d110c504763d88837036900c62ad82a9023a056c65180db009e06bc257811f00620a6a33cc4f5088519b64e583168c9f046419586911052250c3da82c306f60bb45d18cd90b4d02061c3808110c519362ad88628b5f02ac4314567858a1a6c03e44ad9396159c18b41d986d2011c0ec44578ce2115a13dc1bd10c507ae0f5886284970f7c4ba887a8407092c2d7418d8cde175c12482df04061df415e827a8147028c256818c886f0fac21b408981120e6e350839b03fd192e33b8afc8c6f12343a1451193961444594846301322ae221dc5890875050602f814084c30ccc13086908c6b13b4197875c8c671964419453d8a7a0b643ad447180a6062a1f3c21f07cd0f6e16b80cb0bb906360c68be508e20f6c5ee462b82aa059c15486070019189642f800111ad0a4e442884d0526222230dc24b0bf118562a6844284bf097c5ba42a1916222cc000885284f30a6c379829d054609e214dc2a1053609e203dc07b0c290c8e1aa85d0859f0b3c43c417382e621e212ac32310f1020612a808083b3076443c432984aa0ca20b3c16710f1096e12d88788c2f337443c404b809621e230ac76110f11846385887887670ecc43c45938b2621e20afc15f10f10f061e08878800f095400345ef8bde21e20d7c1af10f1151e2a38878811f0954047417582ea21e21ecc3d910f1) (ReplayFast.packedGroup 6 0x15d412a800310be231408285c91116274c01c837b11ca12a41c9864f0dea1a1c45c4039801e0aa40b38781048a2a4c006839313ce0f34373803911720d04229409d98fa169c12682848007220c43d801900061a1c18286db1396340c00e82550aea04644ee88250e8220a43da84e9013a0dec4728a57056e33041c9819d146e0a5c2d286fb050618fc2fd862110fe206433485d10416094204ec88310f626fc43180010032000c42689cb0aea0c5c04e862114cd02762aa868703021bc437d8a67146a1b2c1e98aeb0c361b9c026815f001a030416e8183013a082205dc9cb04e1000e441887b00321b6c681801d04aa000c05d88830032272c4df886310fe0ecc13040418082218a05dc11913ba20943a0881f121a20a44a187b509d20dec4728a5709860adc2548cc1033a16942d0864f146e1c5c38f82970fea1ef431f80bb0c0a1032001c2c71106272c12a811913ba209c40188291286207448a89bf10c613a436d800306f608040fe820505e221f40cd822f04ee201c133826e84ef1214241849f0b0e0f24463426f8a161a9c25087190a6a0f22100c00310fa0dec44189cb0aea04644ee881d137e218c34189150fe20e4c22a826080070b1c44189cb04aa04644ee8829128626fc43182ed042e0104441811913ba207448a82c71052250c17681fd0f2e066c10082170006272c12a87b5137e218c0008cc119b212845cf86db0232120c2bb88070d4e099e2f18261881e0daa020c8af081e08fc2f5804084ab220c44484e9023227744148943103e24341b383e109521ed412787130731093e4e5811913ba20a44a18a1d042a26fc43182170cd2081e207823f01b2110a061c395061d02ee55d87550945021603289e7050d00ce34286fb040e199a011c46f0865007644184e9000214dc00e8645023219dc06e8349109a008c445881f121a246c54884a31822224c050840b16aa0e0c43180c310320b6430883cd0d6a0aa42f2800d009a00e412a803308b6099a00ecd031106000400e8b55070a0e0c1bf88630552021405d800c810b214443184e90d22209c401881f121a20744ac8537077e059c04288a711161d2434a857f0af613c205dc01d06fe220c1c28863000221441c185e8810b21444318085077e02ec453401d910613a429b8d030d22007440f424d9412064a125c85917f62292122c247090d08b61e6853a8447162c44541d1823213bc25f41a98d361eb441883ef07da1b0c3a581d10a5606a20b9c11913ba207c48d83df0d2a1c9c0b98862825f0cbc3ca812f1039084e24784ff0a9612c20f7c50303dd062e0c5886283df00fc0f7814283cb180c1c48a3b14310786110899a83bf15ec2728a4a83ab0a7c2fc41b3816e15141c58a02833f13b4582419794520e245fb419191ba022c45c418d8ce2175417f840b014231620c4c655045a27c41c984ca82ff1554431417b8ce6123c356846282eb0b6410941358aa6218a06ac65d0d420a32013c0d5067a04d40a18a27004e196454a415987521b640cb826f096e12ec0ef400585860dcc0028924828f08dc2ed4113866a044c177413b88321372089c0a10156193425e41118d12109c474835a8203139c2778337000222fc460866f0912105423c852709fa156c2ab88c510c6110c1c281bd0b9e17ec25382b71715032e31288ce813f002c0888bc4811313b4309407b815a02ac45240118752004203cc87f011221ea028c31b063a08dc0cf404989f2195c329858d145900ae44080011105008647e8244801f0b8416f800d05b2033403d80210056116467e8443009201440d9888b10fa003c44284fb084e30c2031c0d308850146024802b00f611640668cfd0886008406986630cbe04040234049813e00ae0a3802a80772214045887c80570b4c43d80cd00f60084015803b00c622240ae888280771994624818b00a2110a015c07b009205fc01585fb019a01ec06580210276222c44482c1064a00ec1c48a19107a250c17682150cb2293201dc2d300c601e2015c03b019a01ec33186590bf20d5c0c180290056175a03cc24b1145012602480cd00f6008409d83dc8093033403d8441087e1964024856b044501264448883019a01ec065802100c604ec44582d905820b4c03c81590806140c2e1815d049500ee066807b01960084031813b11160b4c16c82c1009200ec03cc8b11146107c46788c906562c0c18584db0b0900ee02480cb019a01ec0108441087e0564202829d057e31342b5803a80930b7c0658133019a01ec010813b05c21c1c0c88079088210fc0668039009231342b585bb0ab20fec04140798c462022031c0630226153c2af844305b20b4c065817510f61964332802100f60334331865f00f205ea089c2d905a6032c0ba887b0cb21994010807b019a197c624818b00a200a401580490886175c2f88529022505ee080888a82eb018c04fc07b019a116467e8561013d018e03d806308b2033467e844307be05d402380d282eb01ec0318459019a33f422180210277198c32f810182ea1152031c3df004201ec06686630cbe051c33f888b02ea0402010c6650cb2287c065806305a6008443d813b11060f7c20f88890666046430184670b1623cc130413b80c60b641698021019621ec33286590227222c03cc3df083e287c15b810507be01e446b86031445018e01080cd00f6)))) (q (q (ReplayFast.packedGroup 6 0x136c27684e71106232c21380248473061c1348360846313fc068864d096108be0db81710471036e06480db001908b609a875683d305c40e441d381a2193425741d1924e1aa2052c249014a05541b141a7834e07420d5c48d0c6e074c22f81ab04b207a210cc4d5035607a2107c1510a85081e10386668413120c1f8420782160d7a0a1c03d019a050a0b0c1610ad9038e0b080e281cf0584073405582c201520c1c18310c5061e0c38862830b061443142058ac2218a101c55f10c508062a7886283af075c431404d809a218a027c04f10c50336066886281b7036c43141e783ce218a0f1c1e310c5030606088628193032443140c7818e218a067c0cf10c5014e029886283ff1594431415582aa218a0bbc17710c5053e0a7886282a3054443141f98db60f720f4c6db0b31076636d862883a31bec44541cf8de2222a0e6c6f511150726379888a837b163c445417982f2222a0dcc621111506de1e7888a83630f4444541af878e222a0d4c3c5111506761e9888a83370f5444541998c4e222a0c9c3bd1115063e1e1888a83031bbc4454171879a222a0b4c6ff1115059e341888a82cb1acc445415f8d62222a0a6c685111504a6343888a824b1a04171411785b61272010c3890041043e32b810e82270e14225401580260052018c41f006104461bc8444820313840b240518d16014207dc21f064503e6242821881ef199439140c389d60a5205dc6b9122d02d633783e6815719c415c40a98882080a052c2df0b25023628181c8810f010463e40798d5602d200cc54d003101de34680a480e320dc4aa879480b3157436740378586004c0208119072a1a6c01b87ad03520fbc5ad818f0f3a1e4c18840378d360e5416180410232245450b8037062202344f94045808231f448388370f0a285c48a82c302320e5434d83a113e62a5c18885090c02065201bc0c30f32016200ecba30bfe11ca009c071006e0cc403b81190d2220a44a187b5103a2904020869300260004441866f15de23946408c0110c6011415981b1036e156c39087fb003a23141628aa9073607fc08981170c921a940b888dc803b0aa461c81af003a0032038c33100ee0464348800105ca0e4c04381b1037a218c03880a9015602ec03c888a817700dc00088830ab601dc198804107d610c41c7872f088617ec21d40ab9106148c4318371047e110c5398c5101b626d2054c013111101c60098070810f004c03b83310082046452b8071911201160008883022a148c0224037866201dc08c869110521ca44a187b5008201c429980130002220c0558863095a2222009c0770662010408c86911052207c3da89431236021c23581d111ce0a243498bd104d62f5401b8012813b1624445408780820cc4000888300ee021c08c8691103e246c0e58cd1014227e436285fb17f1021e293855b0b5e2b5203bc00111060cc402084ef09ce011c15b808500ee180c04385270ab609ec5c54087910611e44424085891228d44fc407789de000444184e709121054337847b11ba155c088844280d7068c15b8962808f12241aa89f8808b01142a8884d14d206640a6806a808b0114023873f0886113c426806b90c601ac21b888b03f204041d2406b85ca340c0208119015613bc3488bf31052250c3948070808f19ac035844309ea08c467b83df0766011a035c66b0ac6096a022c66b03320a2c33c404391060004426404199fe0df4431837b07be076467f836706fa218c172837b0082299c1bf8733062d010635584f50332220c001856100861b54019c3eb11150076170806a80330ba43568b46801f118428940039a06007443d8003007200640198041110604644ee882912860dec2548217098608544e588271006207c48687730f6a26fc43184e907be073c04e8ac1054205a44578731001e08fc58d88e5056e3304022839318a2049422185270bc6265c20581e8808300cc10a8019110621ec01c89cb0006340c4df8863003a010403b8169040d01de274811913ba209c40185ad0372207c48689a90b5601dc4148943103a245400082c3010a0f8404387f1073a0c5438d87b70ea6070455d84470819021e274811913ba207448a88291286207c48681b9010a1ed40fe844d062a0e7407d408580020bac1f284a50fe21fdc57a81fd089a1d42020c0bb007100ce00c888310f600e44e580031a0604644ee8829128626fc3888033008231f45438883015202e4161811913ba209c401881f121a20a44a1881d148224542748001017616b403b85ab073e0f943f887f7010a11343a8812901f10216117871b0ea6021a019c11913ba20a43b989430f6a26fc274837b098612a4042815e803300e443d8d03000600cc4e583171a0621ec0018039110626fc43180330032149c533822d09d2340c08c89dd103e24344d4882912861ed443f8ce50732093c1f087128067220c08c84e906f600cc042c1b914ad00ce08c89dd1052250c1bd84a90986000400c8687109a0c144e587730f6a207452089bf10c613a40e7815f042e09341eb891107da1d4418a839301ee0a0c59e888510fe0efc0838669001e02144178819041e11d4019800c82bf0dec08c82ed058e208c1eb8735032624441f681cd062a0a3c12e409d86f60ab404e4039803a2222001cd03110621ec08c89dd1052250c3da89bf10c60074274800107be) (q (ReplayFast.packedGroup 6 0x6e40d38364805b213414d80131102032414d80db05ca01f4042814b031e05e402280ef1336072c0038443011e334422e802d01c207ac2de40ef80fa02140a5818f02f2011420d8c4681b7032414d888909de0cd405140c98536004c440829b010a01f40c780c9029605e402280ef13f1032603e8335010a13bc08c868b0cde2224348881f1236022c30b894f0192199c0af81650c72106c4fd887e8193123c65185bf046a087c1ec8442811717ec0fb84a70e96110c154887e810b022c42680f5019225e404281ab1905032603e808b012f025c304860f10f605ec221409780fa21ec4e5810f04cd022e426829b0116222419a89f90bf6065c273828f1109022e444829b066a022c4fc899b054602d40fb84a70531022e14d884d011627e42fd833509de065c444408b990620a44a1881d148213bc4cd89f9023201f4345866f054607dc253821f044e328c04588dd088600342bd817505ba23143338b9103b2145c06d81368117266c113821f13f2129c0fb82a3066a032203ec08b012e01f20d5c8291286126c0408415133602bc39f8215055e110a04bc1670cde025c4f781e119460ed416b821c812f266c4fc8415146a123c2e583b5005a08344db809682df05a41b4407d80fa2222045c1e5010a07944cd808b04422ea4380408b835606ec4fc8609015e105410a80f50696110c39b849b0116227c641808102dd06ee1a888528117126c0458701114e028404081ba81eb29a44fc407d8d760a6c02980f500fa266c43e8b090232085454588fd103e1e1448a818304da1a4207ac07d00a612240a2407d80fa21f2051c1190d22207c48d882912860e2425f80a280fb0a6c1618b090232266c10a807d0d2220a44a18a8b13320bb4050838b01e9051633783550b9e106c0af81b9026b075414a40f5844e087c651866f082a27e425a81f7094e04d4221407d89b623ac246845f0d2d014e44481e50536014c337822d09fe00c443e82e504d20b0c03e82c30cde03d411881450ba2084c2fd80a103a22862118c66f01a2084c0a2422d90fa079414d82e500a609a4161822d00fb266c10a807c845b0a6c161899b042a087c113888119460104146405391120a6c578887d03ca0a6c16180531336085403e80f5842a13fc337821f044e328c118838b0fb6149c49b800c80a70a6c16181e51336085403e8215085e078c068808b0586087c1138053194603d414683730546110c4608271001905563018196828b19bc2ea80d9083503d60f180d10cde04d411681550a0e061426d88c116be051407a428d8cde0bb43ed88fd0a4e207c263878d145107960f2888882ab123c0aa828d0a490796156829b1612266c10a81e480fb1a5403e41e58572214c30181e5032e0284273869711690ae634a82c300f90ab6156888885671ae420b42ad85362c244fc899b054607dc253821f0533089c064cca3082a19bc221800d091223ac64680c90531076634585df0bb208dc2fa81d8829705e40b2814a855319bc2478174854f029c462429b853621ec42680d70ebd0a8e14789f885370a6c08a887b002e2dfc4c78ba885370b3443d4299826a12d214bc4c51099017602e856e84330e4c1908ac508fa0ee2075c151001901b633b8011074e1b6425b831f01d601b209ec0c501fe04f203bc077185e0e4c30f41a18432133a097c4ed065e0684211812e851f1ddc0ff823f93e20a9c0ec40d5884e256448a83a9096e1b6406a823e851b04d428f818483cf0a3415e828f0add066e0f3819a852b059c0dc85da84ff063c13f428f835e075c201428d880210240f381ae81cb002c072427f82d2100a0dac389036909c6170820e833b2d842be8a10821b041c609894f14c204340ce83ac83170664138414d829a09fa04ac04d030e02540c5428b83d61012022c16702be0112129c47d04a50a260bc8977067a063c20142478ade06f42e14239867a0a120d8c09d0b89066e0d8824700c904360cd810c8253033c4ba82f8811b04a40e781cd011a06640cd806483d318e40f441dd8c7202920e4c19903b90656081856e8173064c1ae405d829e08e2022c1b9039100de1ca801306e61a6c1628327008a017401b860101722aa431d809b0f0a14bc50b8194850f073420281bd0add095e27485391565088e21386890cb218f43bb894b08ea2bda0ffc5f10eed029616f80a483770b0c13e418389ee049e111812682d706bc0e6414b813a0982095c1e3031604e40c1817f14a503b631c81670399014e0ff8053031501a65ae8695065e19ec2768545015a14b4498881d1052207c2fe860112b21ca43b7890d01da15a42528afb0fa206ec3b4812b029601a40b540f99386259c07c82570ad10a161e081d703ce15bc22841b18c7206c414242478c7206dc1234285829e0d7a141c67113de277a140c0cf05f109fe11181cc83db07242038199057d01460f6805084f7063c0bc8406809f013c066818a848f091c1ae4279915e022c460427782a206120f4c12903d109c60b381c884df213400084ed1262233a135c671085a17520d7c1af03520192134cd03157d099e338846284c304a40c781cc84bb21f4197884c84b72bc443d41ab89e606aa12cc94f144d09562d481330bb5093e4268c3500f606fc3b18c4a849b19ac484424982fe0612122c2230b85061e0268186847f15d41d8402590ae) (ReplayFast.packedGroup 6 0x16041d7842500de1f040588241024900c627b8120805b14540b04027884e124c013401d82ce19c431c86670026033c054400f8ce22fa43bb8031044206e400785d4802f059c0098639032602e4103829f13e100265f4877713e2029411989d8800300740518017000221f443b8013110613a444081c507020adc4f5400190fa004c00b8009003a028c0b38877110613a402b8001065a20a440f87b5121a331c05580cf139619c44f789df076a120407b8b71146a00b42158bec81570d1442a898f0b3d015e00b8880803b005c63c887d003a004c441867b016a19ec00980171106007405184e91456015c25c888880af1fac33884e9119e0444152871d1179007643e8057002e220405180090026220c274832d103e246c41487b50ce2059c4f78cc713be21fc00e8639019e199c054c45701ee12540a8820706c606dc117829504a1015e00b80a90145007644180010196015c00e40a98fd619c44f780a9019e277c2ee40a98026220c27482a1019619ec348897f0151028e00b80918026014200bc00902ce004c0488671002e272c0b48b4718d2028c0b08b710a2a02ac4f7800c816b22241c6860308cd005e048800910fa01ac00b40a98baa174420585fb0151005e33d867102ce27bc00f84e913ba207440f8a41121a02d400b80bb0442282c5f4800d084623743c4898701e2217a05dc2830ce217442ea8301081611840508513131a07fc46e40178cf6277440f891b121a13a433885370c062ff44ef80a105fa0cfc00b40b593ba207c48686710fd608942ea85fb08162224054c4e90a6e2af4382409190fa0024048816902de21ec00980a30656023c44140a3939619a46348097939619a406986d302fe110a048c87d1112002443d825b01ba007c4ee881f036614dc48d8a9b058613a42c283df02ba21fc0c981dd17d20a4c0f1805d01f9022e4d885d908660ac409140858c0606d2028c0031101011e19f805080770a3c018400980120a3c01d4009807600243348030801300240098883020a220201cc01300722202004c009008e01ae192825d00a319c44c78987001a2ae464e40478076222402385fb0cee004c34a87051105011e00486710061007e00988828013004c0048091051e0144023801e80ab2fa401882df0311007e3448009002619dc4a3834b0d22207400f806b0109007e33b8013128e0d2c348881f121a20a43948943103a002402a88d710be22e4455808f016616745438ac9042a085c2e8801f0caa088a02ac6770026251c348869501be014c452400980a2004c1aa808b00120144023c68909f6109c0188657034100260098051008e2fa421f800901ca02a42e3856b03f215bc15e805503ae19040d281848123054c079819107122f4c4f48b02811f0e1c12b408b82a603cc0c8825b16060dcc0b98278810b228400988a509d2227c34481c7014e2072035c053054e22e2029c9470122028c42c405180761104023c23f0eed00c6344842714161742016c9cb0e29009e2ef821100d5004e0138013082a1404057873f0626110a013c02d0062009c023829b05ca2204681816700a20b640b8863913f2266c1ae847f04160952028c88910fe1d3c2b34047808e22240138031010a004a013c02d0062014c14d818f02ce0b94009833d0a02266c00381fb0a1e003440d80270cca0142029c031005a063c009833d0a0227e44cd821f044e09d465183ff103604b418c4031802619bc04784ff053600c4016808f01160a6c029888915e20e244fc899b0bf608541c88907106e307c009897702f213fc0b182530b8619840d781bd03160192045c29b011e00b400984ff0cde022c018c03111022224578801309fe21f420a899b03a6085408e8907010d022e009816709fe022c31c817912ee064c02281cd031606f422180650aae10f2047c053011e222414d82e504d2004c301888110fa0adc0b68113110a034434b408f9112014c047829b07122bc400984150a0227e44cd811f0bf6085436389270721023e029802d03260a6c1c48af102ce004c20a850113f2266c08f82151416135c213881b07761994047408b8cde123c05d82b319d20032029c02d00a501f60bc863903260a1a035c5df17021762029c0130a02266c0a2821f044e123c00680c5103500b6029802d01160a6c17288811a06222414d841f1102004c03e84ff034601ac30e883d0746250c20a899b03a6085462f88d080fb01f414d408b9112011c016801300a60216042829b00261054280899b023e220410a821f044e340c0208ca309ae206a042c66f01ae1fac64b402d9112014c14d867700260cf43458695005a0e2404589f90bf628644188959012e13fc09e8977004e021204bc95900262574442869505ca1a2c3478b870af618645ab8a4b090214044cd8ce90455022e1c486950cee004c19e868b00fa13fc09e8977004e27e42fd8a1910622564042407d8026257444284e302a900b634a8053053619dc009895d067a1a2c4fc85fb03ee129c016808b110a110c418848f12b201f427f813d19d2021608b800c80fb1a540fc868f170e15ec11c86310ce900b64fc85fb00a6004c4ae829b067a00b427f813d12ee009c05a800c805b19dc0fc823907160d644424013909a025c0098881005a27e43078085005a05a403e818f008a0934221409780fa025c016408f8c72))) (q (q (ReplayFast.packedGroup 6 0x140058883119e228c4268775033d002e0028001003a2224005801f033e2132005c6950cee004c45281f110a215140398a291262228440e881f0bf62564486805b005500160028013002d0016002801d0016007c43d8889109a21fc27680b3058a0dcc181400b803e22240f58013008621ec024805c800b00e400989470cee0004345801d000a1a4440e89590022002c444869500e6323464c830d11420d5401540118cee004c4a38001003a1a4440f891b103a2564002868b004e220c44485370d2a1c14008830d0bf600dc59088a708de1ddc6398619001a0b2436f40378832089c2e940278cee004c4a38691103a00e41db80271112256433b868b0d2a2da4382830d0bf600ac1c481728057229c237877713e231cc30c86df0aea30bc00684190ba6173c113865508ea16e2013c01311ae2294029853b088610440fb84130ba6173c10f80eb0c6500160008039003a004c4a38005001622240398027191a2282013c6950d720edc33b8c990e0a17042fd8531147e055c3f28065044e012a005c24b11ad001600989470002001444188890016004400ecc3512f22142008c6950a6e19dc5b48b6b07122282005c0130a0a00040028883128e19dc34a81f9050a0c945b489dd0e0a207440f88270bf617f43008959121a200c38787b9001602f442a400b8a6e002c29b86770d2a15fc450864b01f1002e0d680b3042a2802002c2d9076e0992000c001000a002c019801d0022110c0198468804300cc0b389cb0a9a02742e181c9039d00460dc8295053e01e2005c001000a002c008801980261bb2008c2e900320074031400b8002001400580130022009c019801d139619a401082050d9e1824440844300860274281815b0b85009e01989cb0cd229a403a86cf0a9a0162010c7ef0026220c43d887d016e0e1c161802106061e1426f8915012900764e586690c1e0d3a008c001000a002c0198669015e00440d781a903e611f400e8c050ba228d42a681b0803b00440198167052a176c2218181060d0046019816713960734022809d0885002e00986ed00020014008884d12ee096c0058669015e00ec281887d001e0ba40098883003609cc40e8829128600744508021870e32e200ec959142e0b2c1d486a106ea0c7c25b834d0c3215d411d85c300f21852008c25b00160374334803b10fa004c0448691103a20a44a189150026003c03d8cbb00362284008806e80370ba43348cf710ba153451a400f85d2272c33482050da5002e00986ed00130ba41b440059112004c00280090016011c441801d0a8a31e400d8347106e25543b8800f1109006e00287eb003a004c004888302ce19c400d85d501f6102c0b2802700420c944c740218a8a2aec442401d800a002400580210ce227bc067811508ae003416b8989003a21f419281c30f3221fa010c0cf0ce2183400d400b8026001400080090016005e015884c801709740098883002e15140058347106e25540078b150ae21a42005c671002627bc00d800b01c6183200bc0131106097433889ef0042180c0078b150ae214344ef801710fd00860f5817902ce19c400d82d501f614840b2809d0402061c0b5401b844a07dc33887eb01b227bc0b3800d088605945b840099112004c33f888110fa0014004801f008e21340388068801321f4002800100261bb4035801f0012180c0f5867100362ae44c380c7109a13b431a893110fe149c13b401b8012180c0f583df0cee19c42e885d502521184426851309da1e5431a8931103a21fc293895905a628e4148847f05560c0423e821907ea05dc1358082801319c43f580d90ba217542fd846100121fac34a86710af2110c426887f0a0a13b43ca8931103a150448a8a1712b201b2004c7eb067e0a02002c001000a21ec004825b111221f41c5801f19721e1448a82c307c616d444284db024d002643d800504b622240098695110602fc43e40058002096c002887b00ae008444480131106096c06e802b110221f46808037003621fc3b880091109015e43d800504b6000402b80219112004c441887d0586161401084df0f2202560c1888480af00040f5817902ce01f40f3834300ea021c2818056810f0804101844280eb06e40af84a70269015e0f581790b8601560f58179037a02542b781af0515001600986ed04b60374000800510f6222400983891106180c0aa8a1910fa137c41882c3110a245450b8959051e01540ac887e80931e3c0aa400584b6000402b887b111207ac1ef801300ea220c07e856f009221f4009888304e620744148915142e25644a1800510fd0126024803a80eb07ac1ef801f00bb057407e82bd0642017202bc00107be096c1a18057111201d41218087109a21fc1b98130810f004c05188b280eb07ac1ef80130a8e002403a80fd02ba0fe402e407583d622cc42c88d302360e4c1ff856f00ba053c10082030ae60d8202bc25b01ba004c452889f11562144053869500ae0024453401b85862074414881f122a1ed44a1891b19b2021c254890f0f0e17fc5e8807500361f3413187c30ea607f421283cb0381029e00988a5113e07c442888a114520ea440e812f014e1a2445340a582ba161426d82450ae1028e195801311ae22fc42c86950752046c0a488d280df035445340578ee220a4394881d1482245440f84df090603c4080812f0f12) (ReplayFast.packedGroup 5 0x3405984190a3a2fb443f860904aa16e2008c0af001e19a4345801314d205bc3368bed0ba204ec625852702fe102c10f813f129e207440f8443076a24341078481092a128c46988bf0d42077a002c001000a0b440088019867619c44c48ab905f5004600080050022004c00b801905a21a2c19c818f03ea0c7411a8671004a08a459a40258ce200340498b28803319c400980430032220c065884d043600942a280ad04de28a456c881f071a24343f586bc8033222419c82d10b460e340098019110615141fb8837140e20c44ac867706721a5434581170ce227bc426800d1652016c04c80311109006619c82d10b460e340098947180620c441b8959140e220c0c68677002633d455c842700ed004600080050ce200440678c94802300140008013002e0b44338833905fa0bec0638ab8800b0064000800500260044441887b00a22204681888900820464268888509be1dc440e881f1482246c5e885ff0f0e1c643e687f50f8610941e5807f0f11006600c8011800a00040088027111221ec19e8013006e0a24441808f0d1e002c0ed860300561a8c442848305cd00de1c58013110602dc1ef815d0a7a0cf400581db005600dc0bc827b0a06091a01bc885056a21fa013c01100020014009803709a221ec0138889070e220c05b854507ee20dc503823d1109009e281897711120cf41ef80131106009c07e8195182500de0088005000221ec44480130d2a0e2c29f888309d202dc0be84810bce33d2008c00500020044444800b031e078c19e803702f209ec11c8045057e021c1294037867a078c015887b003e14dc27483490016063c3458885090600dc0428603106220dc41c883b1482281c3a08803033a2a4410480a1081600e401e813901d2040c3c480650846019c04540398072196416d822b0ba900e619e868b06360c7411a80ff001900de1ef815d03c6013c013402b89f60432008c889000a078c000833d10f600442818143003e134434a8677067a1a2c44284df004e0e243018a19106220dc5208959140e045c0a0800d05ba289a013c33d07be1a2c07e82bb057a289c0848c0a802321ec34a8677000a0004009801f0a6e07e411c838907ee33d4418810709f625644a840058026005c002888880171a2c0cc8146800b000400e800510f6007c2a2801318120e2c56a809b0be613b414b4005800200140c783df0d16007400f800b029605e4022887b02ba00441ef81eb02f20294162887f02f2063c31c81e901da16e40a681bd013e04ca008c1eb02f201f402a85c508ee110a005c013128e14dc43d81190d22207c48d8a9b00a621fc1ef82d903360172002c0130086)) (q (ReplayFast.packedGroup 4 0x12ac10a840b1a39005619e868b061a007444281070631003e00280010022003c19e81e304fe006c4e586690d16004c00a8007110613a443d811910fe0b14350836f003a1e143ea801f01420334179800d042a1ce408b89290902194200fc01b067a007c16d800d083200f468e80290255007e0f1833d0d16004c1da8a2700c2017c1d684990216092200ec68b12b20c3408b8885001a00f42a4401b939619a4345801305b227041db8206802b0cf43348a690bde2fb42e8813b04b2087c09f804d007e030409540118026005c0028001015e00540c78169008a00440a58442802300144e58001002a05a4130818f008a004400480af00261a2c426807b003a006c047887a803719a400988a50102110c13e82c10a350056000800500220024009884d00f6007400a888309da006c43d851d10fd0056000800500220024009884d00f600744a381bf1896093c40f8827006a24344018015011e260c061853904be102c2368022802b22940408014801302bc334868b002629a4004866d027600b44a783b480230014057801102d2025a008c001000a004c426801d001e251c008800718962074520801f004a08d463989f108462be444240078cd21a2c16e8007076a174424b8a34804b0004002801d0026003c4a3884d0022007c4e5868b10f6) (ReplayFast.packedGroup 3 0x3000a00041688019002619a428880168007003c0048001002200144e586690026001c44080030cfe140c2688033001600840468499037a1ce45c28065001a11f420c8438801f002400280130122220433f803306d100260008011000a003c19e80130012001c00a89770a060ba400d803f08fa07bc21c802f01cd006e3458aed080e0afc11b829d0bb500560048007067a272c334868b002621ec1c38015031e05a4005826103b600ac0f6805f0b2e146c16082db001a106468e821511060c2444240158232006c009888309d214e405b887f0d4200543c287d505ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2368967 : (runProg 6 (evenMask 217) (s2368967,get4 s2368967 0) p2368967).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h52 h56 h58 h60 h64 h84 h94
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u56 (R u52 Z2652 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2658 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2664 52) 56) 60)
  have u20 := (R u60 (R u56 (R u52 Z2665 52) 56) 60)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3899 u20 20) u84 84)
  have u67 := (R (R Z3900 u20 20) u84 84)
  have u33 := (R (R Z3985 u20 20) u84 84)
  have u97 := (R (R Z3986 u20 20) u84 84)
  have u100 := (R (R (R Z3987 u20 20) u36 36) u84 84)
  have u39 := (R (R Z3988 u20 20) u84 84)
  have u103 := (R (R Z3989 u20 20) u84 84)
  have u114 := (R (R (R Z3993 u20 20) u50 50) u84 84)
  have u115 := (R (R (R Z3994 u20 20) u51 51) u84 84)
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have good : Claims4 f s2368967 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3760,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z821 1),(R Z1654 u94 94),(R u56 Z2767 56)⟩,⟨⟨(R u71 Z367 71),(R (R Z3984 u20 20) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1128 u94 94),Z2064,(R u57 Z3015 57)⟩,⟨Z523,(R Z1339 u94 94),(R u100 Z2264 100),Z3300⟩,⟨Z696,Z1514,Z2401,Z3524⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u114 Z899 114),(R u114 Z1758 114),(R u115 Z2843 115)⟩,⟨⟨Z440,Z4018,Z440,Z440⟩,(R u71 Z1169 71),Z2130,(R u57 Z3118 57)⟩,⟨Z554,Z1392,(R u101 Z2320 101),Z3328⟩,⟨(R u71 Z739 71),Z1560,Z2439,Z3599⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z3881,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,Z1032,(R u101 Z1901 101),(R u57 Z2919 57)⟩,⟨⟨Z467,Z4057,Z467,Z467⟩,Z1235,Z2193,(R (R Z3180 u58 58) u64 64)⟩,⟨Z597,(R (R Z1442 u84 84) u124 124),Z2346,Z3388⟩,⟨Z772,Z1585,Z2483,Z3644⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3959,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1099,(R u101 Z1937 101),(R u121 Z2940 121)⟩,⟨⟨Z487,Z4152,Z487,Z487⟩,(R u121 Z1280 121),Z2227,(R Z3233 u64 64)⟩,⟨Z652,(R Z1497 u94 94),Z2371,Z3437⟩,⟨Z795,Z1607,(R u115 (R Z2646 u113 113) 115),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3801,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z840 65),(R Z1658 u94 94),(R u114 Z2784 114)⟩,⟨⟨(R u1 Z392 1),(R (R Z3997 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1137 7),(R u57 Z2076 57),(R u121 (R u115 Z3039 115) 121)⟩,⟨Z531,Z1353,(R u37 Z2285 37),(R (R Z3315 u120 120) u124 124)⟩,⟨(R Z703 u94 94),Z1518,Z2411,Z3566⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3864,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u114 Z910 114),(R u100 Z1846 100),(R (R Z2856 u103 103) u120 120)⟩,⟨⟨Z450,Z4027,Z450,Z450⟩,(R u71 Z1175 71),(R Z2142 u58 58),(R u121 Z3132 121)⟩,⟨Z571,Z1397,Z2330,Z3339⟩,⟨(R u71 Z748 71),Z1566,Z2450,Z3610⟩⟩,⟨⟨⟨Z284,Z3886,Z284,Z284⟩,Z1054,(R u37 Z1907 37),(R u57 Z2924 57)⟩,⟨⟨Z473,Z4070,Z473,Z473⟩,(R u57 Z1245 57),Z2201,Z3186⟩,⟨(R Z623 u5 5),Z1447,Z2353,Z3413⟩,⟨Z776,Z1590,Z2487,Z3661⟩⟩,⟨⟨⟨(R u7 Z335 7),Z3963,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1105,(R u101 Z1941 101),(R u121 (R u114 Z2977 114) 121)⟩,⟨Z493,Z1302,(R u60 Z2235 60),Z3245⟩,⟨Z673,Z1502,Z2375,Z3449⟩,⟨Z799,Z1614,(R u37 Z2710 37),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u65 Z851 65),(R u114 (R u100 Z1750 100) 114),(R u114 Z2797 114)⟩,⟨⟨Z410,Z4001,Z410,Z410⟩,(R u7 Z1145 7),(R u121 Z2100 121),(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩,⟨(R Z541 u67 67),Z1364,Z2299,Z3319⟩,⟨(R u7 Z713 7),Z1525,Z2420,Z3574⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z940 u3 3) u20 20) u51 51),(R u100 Z1866 100),(R u56 (R u52 Z2865 52) 56)⟩,⟨⟨Z455,Z4035,Z455,Z455⟩,(R u56 Z1186 56),Z2166,(R u121 Z3142 121)⟩,⟨Z576,Z1406,Z2336,Z3372⟩,⟨Z758,Z1572,(R Z2461 u64 64),Z3616⟩⟩,⟨⟨⟨Z291,Z3942,Z291,Z291⟩,(R Z1072 u69 69),(R u37 Z1911 37),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z479,Z4078,Z479,Z479⟩,(R u121 Z1265 121),Z2218,(R Z3206 u94 94)⟩,⟨Z631,Z1473,Z2361,Z3424⟩,⟨Z780,Z1595,(R (R u114 (R Z2589 u113 113) 114) u116 116),Z3670⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3972,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1112,Z2026,(R u121 (R u114 Z2981 114) 121)⟩,⟨Z503,(R Z1312 u58 58),Z2250,Z3258⟩,⟨Z677,Z1506,Z2380,Z3469⟩,⟨Z803,(R Z1631 u64 64),(R u101 Z2729 101),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3837,(R u1 Z41 1),(R u1 Z41 1)⟩,Z881,(R u114 (R u100 Z1754 100) 114),Z2806⟩,⟨⟨(R u65 Z422 65),Z4010,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1161 71),(R Z2112 u97 97),(R u57 Z3111 57)⟩,⟨Z548,Z1388,(R u101 Z2311 101),Z3324⟩,⟨(R u7 Z722 7),Z1556,(R Z2432 u103 103),Z3589⟩⟩,⟨⟨⟨Z178,Z3877,Z178,Z178⟩,(R (R Z964 u67 67) u84 84),(R (R u100 Z1870 100) u116 116),(R u56 (R u52 Z2872 52) 56)⟩,⟨⟨Z460,Z4048,Z460,Z460⟩,(R u56 Z1202 56),Z2170,(R u121 Z3150 121)⟩,⟨Z593,Z1421,Z2342,Z3382⟩,⟨Z768,Z1581,Z2471,Z3632⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3951,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1088,(R u101 Z1932 101),(R u121 Z2934 121)⟩,⟨⟨Z483,Z4139,Z483,Z483⟩,(R u121 Z1274 121),Z2222,(R Z3210 u94 94)⟩,⟨Z644,Z1493,Z2367,Z3430⟩,⟨Z788,Z1602,(R (R u115 (R Z2641 u113 113) 115) u116 116),Z3710⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R Z3980 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1123 u94 94),(R u100 Z2050 100),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R Z515 u3 3),(R Z1335 u94 94),Z2256,Z3262⟩,⟨Z685,Z1510,Z2385,Z3500⟩,⟨Z810,Z1641,(R Z2748 u113 113),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u1 Z823 1),(R Z1655 u94 94),(R u56 Z2768 56)⟩,⟨⟨Z386,(R (R Z3990 u20 20) u84 84),Z386,Z386⟩,Z1129,(R u57 Z2067 57),(R u121 (R u115 Z3036 115) 121)⟩,⟨Z525,(R Z1340 u94 94),(R u100 Z2267 100),Z3306⟩,⟨(R Z699 u94 94),Z1515,(R Z2404 u39 39),Z3534⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R u65 Z63 65),(R u65 Z63 65)⟩,Z907,Z1765,(R u115 Z2845 115)⟩,⟨⟨Z443,Z4019,Z443,Z443⟩,(R u71 Z1171 71),(R Z2138 u58 58),(R u57 Z3123 57)⟩,⟨Z558,Z1393,(R u101 Z2322 101),Z3331⟩,⟨(R u71 Z742 71),Z1562,Z2442,Z3601⟩⟩,⟨⟨⟨Z247,Z3882,Z247,Z247⟩,(R Z1044 u5 5),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2920 57)⟩,⟨⟨Z469,Z4058,Z469,Z469⟩,(R u57 Z1239 57),Z2194,(R (R Z3181 u58 58) u64 64)⟩,⟨Z598,(R (R Z1444 u84 84) u124 124),Z2347,Z3390⟩,⟨Z773,Z1586,Z2484,Z3645⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z3960 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1100,(R u101 Z1938 101),(R u121 Z2941 121)⟩,⟨⟨Z488,Z4167,Z488,Z488⟩,Z1282,(R u60 Z2229 60),(R Z3234 u64 64)⟩,⟨Z653,(R Z1498 u94 94),Z2372,Z3439⟩,⟨Z796,Z1608,Z2700,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z843 65),Z1712,(R u114 Z2786 114)⟩,⟨⟨(R u1 Z396 1),(R (R Z3998 u20 20) u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u7 Z1139 7),(R u57 Z2080 57),(R u121 (R u115 Z3040 115) 121)⟩,⟨Z535,Z1358,(R u37 Z2290 37),(R (R Z3316 u120 120) u124 124)⟩,⟨(R Z704 u94 94),Z1519,Z2414,Z3569⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z911 u84 84),(R u100 Z1851 100),(R u56 (R u52 Z2860 52) 56)⟩,⟨⟨Z452,Z4032,Z452,Z452⟩,Z1177,(R Z2143 u58 58),(R u121 Z3136 121)⟩,⟨Z572,(R u60 Z1398 60),Z2332,Z3351⟩,⟨(R u71 Z749 71),Z1568,(R Z2456 u64 64),Z3613⟩⟩,⟨⟨⟨Z285,Z3939,Z285,Z285⟩,Z1056,(R u37 Z1908 37),(R u57 Z2925 57)⟩,⟨⟨Z476,Z4071,Z476,Z476⟩,(R u57 Z1248 57),Z2209,Z3196⟩,⟨(R Z625 u5 5),Z1457,Z2356,Z3415⟩,⟨Z777,Z1591,(R (R (R Z2511 u33 33) u50 50) u51 51),Z3663⟩⟩,⟨⟨⟨(R u7 Z336 7),Z3964,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1106,Z1957,(R u121 Z2978 121)⟩,⟨Z496,Z1305,Z2236,Z3246⟩,⟨Z674,Z1503,Z2376,Z3452⟩,⟨Z800,Z1618,(R u37 Z2712 37),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z859 u113 113),(R u100 Z1751 100),(R u114 Z2798 114)⟩,⟨⟨(R u65 Z415 65),Z4002,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1146 7),(R u121 Z2102 121),Z3105⟩,⟨(R Z545 u67 67),Z1365,(R u101 Z2304 101),Z3321⟩,⟨(R u7 Z714 7),Z1553,Z2427,Z3575⟩⟩,⟨⟨⟨Z87,Z3874,Z87,Z87⟩,(R u115 Z956 115),(R (R u100 Z1867 100) u116 116),(R u56 (R u52 Z2866 52) 56)⟩,⟨⟨Z456,Z4041,Z456,Z456⟩,(R u56 Z1191 56),Z2167,(R u121 Z3143 121)⟩,⟨Z586,(R u60 Z1407 60),Z2339,Z3373⟩,⟨Z759,Z1574,Z2462,Z3618⟩⟩,⟨⟨⟨Z293,Z3943,Z293,Z293⟩,(R Z1075 u69 69),(R u37 Z1912 37),(R u121 Z2930 121)⟩,⟨⟨Z480,Z4132,Z480,Z480⟩,(R u121 Z1268 121),Z2219,(R Z3207 u94 94)⟩,⟨Z632,Z1485,Z2362,Z3425⟩,⟨Z782,Z1597,(R (R u114 (R Z2590 u113 113) 114) u116 116),Z3691⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3973,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1114,(R u56 Z2031 56),(R u121 Z2982 121)⟩,⟨Z509,(R Z1313 u58 58),(R u100 Z2251 100),Z3259⟩,⟨Z680,Z1507,Z2381,Z3486⟩,⟨Z804,(R Z1632 u64 64),(R u101 Z2736 101),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3854,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z887 u20 20) u50 50),(R u114 Z1755 114),(R u56 Z2808 56)⟩,⟨⟨(R u65 Z424 65),Z4015,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1163 71),Z2117,(R u57 Z3112 57)⟩,⟨Z549,Z1389,(R u101 Z2313 101),Z3325⟩,⟨(R u7 Z723 7),Z1557,(R Z2434 u103 103),Z3591⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3878,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1023,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u56 Z2875 56)⟩,⟨⟨Z461,Z4049,Z461,Z461⟩,Z1210,Z2177,Z3158⟩,⟨Z594,Z1423,Z2343,Z3384⟩,⟨Z769,Z1582,Z2473,Z3633⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3952,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1089,(R u101 Z1933 101),(R u121 Z2935 121)⟩,⟨⟨Z484,Z4140,Z484,Z484⟩,(R u121 Z1276 121),Z2223,Z3211⟩,⟨(R Z647 u69 69),(R Z1494 u94 94),Z2368,Z3432⟩,⟨Z790,Z1604,(R (R u115 (R Z2642 u113 113) 115) u116 116),Z3713⟩⟩,⟨⟨⟨(R u71 Z362 71),(R (R Z3981 u20 20) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1124 u94 94),Z2052,(R u60 (R u57 Z3003 57) 60)⟩,⟨(R Z519 u3 3),(R Z1336 u94 94),(R u100 Z2258 100),Z3263⟩,⟨Z687,Z1511,Z2388,Z3501⟩,⟨Z811,Z1650,Z2753,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3763,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u1 Z827 1),(R Z1656 u94 94),(R u56 Z2769 56)⟩,⟨⟨Z387,(R (R Z3991 u20 20) u84 84),Z387,Z387⟩,(R u7 Z1132 7),(R u57 Z2070 57),(R u121 Z3037 121)⟩,⟨Z526,Z1341,Z2276,(R (R Z3311 u120 120) u124 124)⟩,⟨(R Z701 u94 94),Z1516,(R Z2406 u39 39),Z3563⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3862,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u114 Z908 114),(R (R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39) u51 51),Z2847⟩,⟨⟨Z444,Z4025,Z444,Z444⟩,(R u71 Z1172 71),(R Z2140 u58 58),(R u57 Z3124 57)⟩,⟨Z569,Z1394,Z2325,Z3333⟩,⟨(R u71 Z745 71),Z1563,Z2444,Z3602⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3883,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1046 u5 5),Z1905,(R u57 Z2921 57)⟩,⟨⟨Z470,Z4063,Z470,Z470⟩,(R u57 Z1242 57),Z2195,(R Z3183 u58 58)⟩,⟨Z599,(R (R Z1445 u84 84) u124 124),Z2348,Z3401⟩,⟨Z774,Z1588,Z2485,Z3647⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3961,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1101,(R u101 Z1939 101),(R u121 Z2944 121)⟩,⟨Z490,Z1288,Z2230,(R Z3235 u64 64)⟩,⟨Z664,Z1499,Z2373,Z3443⟩,⟨Z797,Z1609,(R u37 Z2703 37),Z3722⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3827,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u65 Z845 65),(R (R (R Z1735 u33 33) u36 36) u50 50),Z2788⟩,⟨⟨(R u1 Z398 1),Z3999,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1141 7),(R u121 Z2093 121),(R u121 Z3041 121)⟩,⟨Z538,Z1362,(R u37 Z2291 37),Z3317⟩,⟨(R u7 Z707 7),Z1520,Z2415,Z3570⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,Z917,(R u100 Z1859 100),(R u56 Z2862 56)⟩,⟨⟨Z453,Z4033,Z453,Z453⟩,Z1182,Z2164,(R u121 Z3137 121)⟩,⟨Z573,(R u60 Z1401 60),Z2333,Z3353⟩,⟨(R u71 Z751 71),Z1569,(R Z2458 u64 64),Z3614⟩⟩,⟨⟨⟨Z287,(R (R Z3940 u20 20) u84 84),Z287,Z287⟩,Z1058,(R u37 Z1909 37),(R u57 Z2926 57)⟩,⟨⟨Z477,Z4072,Z477,Z477⟩,(R u57 Z1250 57),Z2214,Z3198⟩,⟨Z626,Z1469,Z2358,Z3420⟩,⟨Z778,Z1592,(R u114 Z2586 114),Z3665⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3965,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1108,Z2011,(R u121 Z2979 121)⟩,⟨Z499,(R Z1310 u58 58),(R u60 Z2239 60),Z3247⟩,⟨Z675,Z1504,Z2377,Z3454⟩,⟨Z801,(R Z1628 u64 64),(R u37 Z2716 37),Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3833,(R u1 Z38 1),(R u1 Z38 1)⟩,Z864,(R u114 (R u100 Z1752 100) 114),Z2799⟩,⟨⟨(R u65 Z418 65),Z4008,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1148 7),(R u121 Z2106 121),(R u57 Z3106 57)⟩,⟨Z546,Z1366,(R u101 Z2307 101),Z3322⟩,⟨(R u7 Z716 7),Z1554,(R Z2429 u103 103),Z3578⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,(R u115 Z958 115),(R (R u100 Z1868 100) u116 116),(R u56 Z2869 56)⟩,⟨⟨Z457,Z4042,Z457,Z457⟩,Z1196,Z2168,(R u121 Z3144 121)⟩,⟨Z588,(R u60 Z1410 60),Z2340,Z3375⟩,⟨Z761,Z1579,Z2463,Z3619⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3944,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1076,(R u37 Z1913 37),(R u121 Z2931 121)⟩,⟨⟨Z481,Z4133,Z481,Z481⟩,(R u121 Z1270 121),Z2220,(R Z3208 u94 94)⟩,⟨Z635,Z1487,Z2365,Z3427⟩,⟨Z785,Z1598,(R (R u114 (R Z2591 u113 113) 114) u116 116),Z3707⟩⟩,⟨⟨⟨(R u7 Z342 7),Z3978,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1115,(R (R Z2033 u36 36) u39 39),Z2999⟩,⟨Z512,(R Z1314 u58 58),Z2253,Z3260⟩,⟨Z682,Z1508,Z2382,Z3488⟩,⟨Z807,Z1637,(R u101 Z2740 101),Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3858,(R u1 Z44 1),(R u1 Z44 1)⟩,Z895,Z1756,(R u56 Z2815 56)⟩,⟨⟨(R u65 Z431 65),Z4016,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u71 Z1165 71),Z2121,(R u57 Z3116 57)⟩,⟨Z551,Z1390,(R u101 Z2316 101),Z3326⟩,⟨(R u7 Z725 7),Z1558,Z2435,Z3593⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3879,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1028,(R u101 Z1891 101),(R u56 (R u52 Z2878 52) 56)⟩,⟨⟨Z462,Z4050,Z462,Z462⟩,Z1222,Z2185,Z3178⟩,⟨Z595,Z1426,Z2344,Z3385⟩,⟨Z770,Z1583,Z2475,Z3641⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3953,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1097,(R u101 Z1934 101),(R u121 Z2937 121)⟩,⟨⟨Z485,Z4145,Z485,Z485⟩,(R u121 Z1277 121),Z2224,Z3226⟩,⟨(R Z650 u69 69),(R Z1495 u94 94),Z2369,Z3433⟩,⟨Z791,Z1605,(R (R u115 (R Z2643 u113 113) 115) u116 116),Z3715⟩⟩,⟨⟨⟨(R u71 Z365 71),(R (R Z3982 u20 20) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1126 u94 94),(R u100 Z2055 100),(R u57 Z3011 57)⟩,⟨Z520,(R Z1337 u94 94),(R u100 Z2260 100),Z3293⟩,⟨Z691,Z1512,Z2389,Z3505⟩,⟨(R u1 Z814 1),Z1651,(R u56 Z2755 56),Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3774,(R u65 Z21 65),(R u65 Z21 65)⟩,Z833,Z1657,Z2773⟩,⟨⟨(R u1 Z389 1),(R (R Z3992 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1135 7),(R u57 Z2074 57),(R u121 Z3038 121)⟩,⟨Z529,Z1347,(R u37 Z2278 37),(R (R Z3312 u120 120) u124 124)⟩,⟨(R Z702 u94 94),Z1517,(R Z2408 u39 39),Z3564⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u114 Z909 114),(R u115 (R u100 Z1799 100) 115),(R u115 Z2850 115)⟩,⟨⟨Z446,Z4026,Z446,Z446⟩,(R u71 Z1174 71),(R Z2141 u58 58),Z3129⟩,⟨Z570,Z1395,Z2329,Z3337⟩,⟨(R u71 Z746 71),Z1565,Z2448,Z3604⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3885,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1051,(R u37 Z1906 37),(R u57 Z2922 57)⟩,⟨⟨Z472,Z4064,Z472,Z472⟩,(R u57 Z1244 57),Z2197,(R (R Z3184 u58 58) u64 64)⟩,⟨(R Z621 u5 5),(R (R Z1446 u84 84) u124 124),Z2349,Z3412⟩,⟨Z775,Z1589,Z2486,Z3651⟩⟩,⟨⟨⟨Z334,Z3962,Z334,Z334⟩,Z1103,(R u101 Z1940 101),(R u121 (R Z2945 u113 113) 121)⟩,⟨Z491,Z1299,(R u60 Z2233 60),(R Z3236 u64 64)⟩,⟨Z671,Z1501,Z2374,Z3446⟩,⟨Z798,Z1612,(R u37 Z2706 37),Z3724⟩⟩⟩,⟨⟨⟨⟨Z35,Z3828,Z35,Z35⟩,(R u65 Z849 65),(R u100 Z1749 100),(R u114 Z2796 114)⟩,⟨⟨(R u1 Z401 1),Z4000,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u7 Z1143 7),(R u121 Z2096 121),(R u60 (R u52 Z3072 52) 60)⟩,⟨(R Z540 u67 67),Z1363,(R u37 Z2294 37),Z3318⟩,⟨(R u7 Z710 7),Z1521,Z2418,Z3572⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3870,(R u65 Z70 65),(R u65 Z70 65)⟩,Z928,(R (R u100 Z1865 100) u116 116),(R u56 Z2863 56)⟩,⟨⟨Z454,Z4034,Z454,Z454⟩,Z1184,Z2165,(R u121 Z3138 121)⟩,⟨Z575,(R u60 Z1404 60),Z2335,Z3359⟩,⟨Z754,Z1571,(R Z2460 u64 64),Z3615⟩⟩,⟨⟨⟨Z290,Z3941,Z290,Z290⟩,Z1064,(R u37 Z1910 37),(R u57 Z2928 57)⟩,⟨⟨Z478,Z4077,Z478,Z478⟩,(R u57 Z1251 57),Z2217,Z3205⟩,⟨Z628,Z1470,Z2359,Z3422⟩,⟨Z779,Z1594,(R (R u114 (R Z2588 u113 113) 114) u116 116),Z3666⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3971,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1109,(R u56 Z2025 56),(R u121 (R u114 Z2980 114) 121)⟩,⟨Z500,(R Z1311 u58 58),(R u60 Z2242 60),Z3257⟩,⟨Z676,Z1505,Z2378,Z3458⟩,⟨Z802,(R Z1629 u64 64),Z2722,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3835,(R u1 Z39 1),(R u1 Z39 1)⟩,Z869,(R u100 Z1753 100),(R Z2803 u120 120)⟩,⟨⟨(R u65 Z421 65),Z4009,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1149 7),(R u121 Z2109 121),(R u57 Z3110 57)⟩,⟨Z547,Z1375,(R u101 Z2310 101),Z3323⟩,⟨(R u7 Z720 7),Z1555,(R Z2430 u103 103),Z3579⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),Z3876,(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,(R u115 Z961 115),(R (R u100 Z1869 100) u116 116),(R u56 (R u52 Z2871 52) 56)⟩,⟨⟨Z459,Z4043,Z459,Z459⟩,(R u56 Z1197 56),Z2169,(R u121 Z3149 121)⟩,⟨Z591,(R u60 Z1413 60),Z2341,Z3380⟩,⟨Z764,Z1580,Z2464,Z3620⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3945,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1087,(R u37 Z1915 37),(R u121 Z2933 121)⟩,⟨⟨Z482,Z4138,Z482,Z482⟩,(R u121 Z1271 121),Z2221,(R Z3209 u94 94)⟩,⟨Z641,Z1490,Z2366,Z3428⟩,⟨Z787,Z1601,(R u114 (R Z2592 u113 113) 114),Z3708⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3979,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1121,(R u100 Z2048 100),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R Z514 u3 3),Z1328,(R u100 Z2254 100),Z3261⟩,⟨Z683,Z1509,Z2383,Z3489⟩,⟨Z809,Z1639,(R u101 Z2742 101),Z3755⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3859,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u114 Z897 114),(R u114 Z1757 114),Z2821⟩,⟨⟨Z436,Z4017,Z436,Z436⟩,(R u71 Z1167 71),Z2124,(R u57 Z3117 57)⟩,⟨Z552,Z1391,(R u101 Z2317 101),Z3327⟩,⟨(R u71 Z736 71),Z1559,Z2436,Z3596⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3880,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1030,(R u101 Z1892 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z465,Z4056,Z465,Z465⟩,(R (R Z1231 u84 84) u120 120),Z2191,(R (R Z3179 u58 58) u64 64)⟩,⟨Z596,Z1432,Z2345,Z3386⟩,⟨Z771,Z1584,Z2477,Z3642⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3958,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1098,(R u101 Z1936 101),(R u121 Z2938 121)⟩,⟨⟨Z486,Z4151,Z486,Z486⟩,(R u121 Z1279 121),(R u60 Z2226 60),(R Z3232 u64 64)⟩,⟨(R Z651 u69 69),(R Z1496 u94 94),Z2370,Z3434⟩,⟨Z794,Z1606,(R (R u115 (R Z2644 u113 113) 115) u116 116),Z3716⟩⟩,⟨⟨⟨(R u71 Z366 71),(R (R Z3983 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1127 u94 94),(R (R Z2061 u103 103) u120 120),(R u57 Z3012 57)⟩,⟨Z522,Z1338,Z2262,Z3294⟩,⟨Z693,Z1513,Z2392,Z3506⟩,⟨(R u1 Z817 1),(R Z1653 u94 94),Z2762,Z3759⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2368967 ok2368967)
